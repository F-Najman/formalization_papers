import IgusaProperTameDescent
import IgusaProperStepMarked
import IgusaPrescribedPairing
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Degree
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant

/-! # The degrees and quotient fields on the proper Igusa tower -/

open AlgebraicGeometry CategoryTheory Limits Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open IgusaMarkedTower IgusaFullLevelUniversal IgusaPrincipalMass
open IgusaProperTameDescent IgusaFunctionFieldQuotient IgusaResidualGalois

namespace Paper63
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option quotPrecheck false

private def autCongr {F L F' L' : Type u} [Field F] [Field L] [Field F'] [Field L']
    [Algebra F L] [Algebra F' L'] (b : F ≃+* F') (e : L ≃+* L')
    (h : ∀ x : F, algebraMap F' L' (b x) = e (algebraMap F L x)) :
    (L ≃ₐ[F] L) ≃* (L' ≃ₐ[F'] L') := by
  have hc (x : F') : e.symm (algebraMap F' L' x) = algebraMap F L (b.symm x) := by
    apply e.injective
    rw [RingEquiv.apply_symm_apply, ← h, RingEquiv.apply_symm_apply]
  let forward (a : L ≃ₐ[F] L) : L' ≃ₐ[F'] L' :=
    { __ := e.symm.trans (a.toRingEquiv.trans e)
      commutes' := fun x ↦ by
        change e (a (e.symm (algebraMap F' L' x))) = _
        rw [hc, AlgEquiv.commutes, ← hc, RingEquiv.apply_symm_apply] }
  let backward (a : L' ≃ₐ[F'] L') : L ≃ₐ[F] L :=
    { __ := e.trans (a.toRingEquiv.trans e.symm)
      commutes' := fun x ↦ by
        change e.symm (a (e (algebraMap F L x))) = _
        rw [← h, AlgEquiv.commutes, h, RingEquiv.symm_apply_apply] }
  refine { toFun := forward, invFun := backward, left_inv := ?_, right_inv := ?_, map_mul' := ?_ }
  · intro a
    ext x
    change e.symm (e (a (e.symm (e x)))) = _
    simp
  · intro a
    ext x
    change e (e.symm (a (e (e.symm x)))) = _
    simp
  · intro a c
    ext x
    change e (a (c (e.symm x))) = e (a (e.symm (e (c (e.symm x)))))
    rw [RingEquiv.symm_apply_apply]

private theorem isQuotient_of_compatible_functionFieldEquivs
    {X Y X' Y' : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral X'] [IsIntegral Y']
    (f : X ⟶ Y) [IsDominant f] (g : X' ⟶ Y') [IsDominant g]
    (e : X.functionField ≃+* X'.functionField) (b : Y.functionField ≃+* Y'.functionField)
    (h : ∀ z, e (f.functionFieldMap.hom z) = g.functionFieldMap.hom (b z))
    {G : Type} [Group G] {d : ℕ}
    (H : IsQuotient g inferInstance inferInstance inferInstance G d) :
    IsQuotient f inferInstance inferInstance inferInstance G d := by
  let bf := f.functionFieldMap.hom.rangeRestrictFieldEquiv
  let bg := g.functionFieldMap.hom.rangeRestrictFieldEquiv
  let z := bf.symm.trans (b.trans bg)
  have hc (x : baseField f) :
      algebraMap (baseField g) X'.functionField (z x) = e (algebraMap (baseField f) X.functionField x) := by
    obtain ⟨y, rfl⟩ := bf.surjective x
    change g.functionFieldMap.hom (b (bf.symm (bf y))) = e (f.functionFieldMap.hom y)
    rw [RingEquiv.symm_apply_apply, h]
  obtain ⟨hd, hg, a, ha⟩ := H
  have : IsGalois (baseField g) X'.functionField := hg
  have hback : (algebraMap (baseField f) X.functionField).comp z.symm.toRingHom =
      e.symm.toRingHom.comp (algebraMap (baseField g) X'.functionField) := by
    ext x
    apply e.injective
    change e (algebraMap (baseField f) X.functionField (z.symm x)) =
      e (e.symm (algebraMap (baseField g) X'.functionField x))
    rw [← hc, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  let a' := a.trans (autCongr z e hc).symm
  refine ⟨(Algebra.finrank_eq_of_equiv_equiv z e (RingHom.ext hc)).trans hd,
    IsGalois.of_equiv_equiv (f := z.symm) (g := e.symm) hback, a', ?_⟩
  intro x
  have he (σ : G) : e (a' σ x) = a σ (e x) := by
    change e (e.symm (a σ (e x))) = _
    exact e.apply_symm_apply _
  constructor
  · intro hx
    have hx' (σ : G) : a σ (e x) = e x := (he σ).symm.trans (congrArg e (hx σ))
    obtain ⟨y, hy⟩ := (ha (e x)).mp hx'
    have h' := h (b.symm y)
    rw [RingEquiv.apply_symm_apply, hy] at h'
    exact ⟨b.symm y, e.injective h'⟩
  · rintro ⟨y, rfl⟩ σ
    apply e.injective
    rw [he]
    exact (ha _).mpr ⟨b y, (h y).symm⟩ σ

section Marked

variable {K : Type u} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N]
  [Fact p.Prime] [CharP K p] (T : Mark K p N)

local notation "B" => properBase T
local notation "Z[" n "]" => properCover T n
local notation "q[" n "]" => properProjection T n
local notation "s[" n "]" => properStep T n
local notation "j" => (tameCompactification T).j
local notation "r" => (tameCompactification T).p

local instance : IsDominant j :=
  componentCompactification_dominant K N T.tame T.fine T.point

/-- The proper tame and positive curves are connected on the component fixed by
the tame marking. Here (n) denotes the positive exponent (n+1). -/
theorem lemma71_connected (n : ℕ) :
    ConnectedSpace B ∧ ConnectedSpace Z[n] :=
  ⟨inferInstance, inferInstance⟩

/-- The proper forgetful map to the tame curve has the full unit fixed field. -/
theorem lemma71_absolute_quotient (n : ℕ) :
    IsQuotient q[n] inferInstance inferInstance inferInstance
      (ZMod (p ^ (n + 1)))ˣ (p ^ (n + 1)).totient :=
  isQuotient_of_compatible_functionFieldEquivs q[n] (T.projection n)
    (properToAffine T n).toRingEquiv (j).functionFieldEquiv
    (properToAffine_projection T n) (T.quotient n)

/-- On consecutive positive proper levels the fixed field is that of the
reduction kernel of order (p). -/
theorem lemma71_step_quotient (n : ℕ) :
    IsQuotient s[n] inferInstance inferInstance inferInstance
      (IgusaOrdinaryCongruence.transitionKernel p n) p :=
  isQuotient_of_compatible_functionFieldEquivs s[n] (T.forget n)
    (properToAffine T (n + 1)).toRingEquiv (properToAffine T n).toRingEquiv
    (properToAffine_step T n) (T.stepQuotient n)

/-- The absolute forgetful map on proper curves is finite flat of constant
degree (φ(p^{n+1})). -/
theorem lemma71_absolute_degree (n : ℕ) :
    IsFinite q[n] ∧ Flat q[n] ∧ ∀ y : B, (q[n]).finrank y = (p ^ (n + 1)).totient := by
  have : IsFinite q[n] := properPrimitiveCover_finite K N T.tame T.fine p
    T.model.equation T.model.supersingular T.marking n
  have : SmoothOfRelativeDimension 1 r := componentCompactification_smooth K N T.tame T.fine T.point
  have : Smooth r := SmoothOfRelativeDimension.smooth 1 _
  have : Flat q[n] := (q[n]).flat_of_isDominant_of_smooth r
  exact ⟨inferInstance, inferInstance, fun y ↦
    ((q[n]).finrank_eq_finrank_fieldRange_functionFieldMap y).trans
      (lemma71_absolute_quotient T n).1⟩

/-- The map to the previous positive proper level is finite flat of degree (p). -/
theorem lemma71_step_degree (n : ℕ) :
    IsFinite s[n] ∧ Flat s[n] ∧ ∀ y : Z[n], (s[n]).finrank y = p := by
  have : IsFinite s[n] := by
    have H := properPrimitiveForget_finite K N T.tame T.fine p
      T.model.equation T.model.supersingular T.marking n
    run_tac Lean.Elab.Tactic.withMainContext do
      (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)
  have : SmoothOfRelativeDimension 1 (q[n] ≫ r) := properPrimitiveCover_smooth K N T.tame T.fine p
    T.model.equation T.model.supersingular T.marking n
  have : Smooth (q[n] ≫ r) := SmoothOfRelativeDimension.smooth 1 _
  have : Flat s[n] := (s[n]).flat_of_isDominant_of_smooth (q[n] ≫ r)
  exact ⟨inferInstance, inferInstance, fun y ↦
    ((s[n]).finrank_eq_finrank_fieldRange_functionFieldMap y).trans (lemma71_step_quotient T n).1⟩

end Marked

#print axioms lemma71_connected
#print axioms lemma71_absolute_quotient
#print axioms lemma71_step_quotient
#print axioms lemma71_absolute_degree
#print axioms lemma71_step_degree

end
end Paper63
