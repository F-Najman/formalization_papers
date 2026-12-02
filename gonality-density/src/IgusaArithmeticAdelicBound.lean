import IgusaArithmeticTameReduction
import IgusaArithmeticQuotient

/-! # The bound for the actual adelic image of a nonisotrivial elliptic curve -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaAllTame IgusaAuxiliaryCurve
open scoped Classical WeierstrassCurve

namespace IgusaArithmetic

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {k F L : Type} [Field k] [IsAlgClosed k] [Field F] [Field L] [IsSepClosed L]
    [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [IsGalois F L]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [CharP F p]
variable (E : WeierstrassCurve F) [E.IsElliptic] (hE : Transcendental k E.j)

private local instance (M : IgusaAdelic.Level p) : NeZero (presentationLevel p M.N) :=
  ⟨by unfold presentationLevel; split_ifs <;> omega⟩

omit [Fact p.Prime] in
private theorem level_dvd_presentation (M : IgusaAdelic.Level p) :
    M.N ∣ presentationLevel p M.N := by
  have hn := M.pos
  have ht := M.tame
  unfold presentationLevel
  split_ifs with h h'
  · exact dvd_refl M.N
  · have hh : M.N ≠ 2 := fun hh => ht (by rw [hh, h'])
    have h1 : M.N = 1 := by omega
    rw [h1]
    exact one_dvd _
  · have hh : M.N = 1 ∨ M.N = 2 := by omega
    rcases hh with hh | hh <;> rw [hh] <;> decide

private abbrev mark (M : IgusaAdelic.Level p) := presentationMark k p M.N M.pos M.tame
private abbrev specK := Spec (CommRingCat.of k)
private abbrev specL := Spec (CommRingCat.of L)
private abbrev base := Spec.map (CommRingCat.ofHom (algebraMap k L))
private abbrev ρ := geometricAdelicAction (L := L) E (p := p) hE

/-- Inverting the wild scalar switches to the modular deck convention. -/
def invertWildCoordinate (p : ℕ) [Fact p.Prime] : IgusaAdelic.S p ≃ₜ* IgusaAdelic.S p where
  toFun x := (x.1⁻¹, x.2)
  invFun x := (x.1⁻¹, x.2)
  left_inv x := Prod.ext (inv_inv x.1) rfl
  right_inv x := Prod.ext (inv_inv x.1) rfl
  map_mul' x y := Prod.ext (by simp [mul_comm]) rfl
  continuous_toFun := continuous_fst.inv.prodMk continuous_snd
  continuous_invFun := continuous_fst.inv.prodMk continuous_snd

/-- The arithmetic action in the convention of the actual modular chart
action, which uses the inverse generator scalar. -/
def moduliAdelicAction : (L ≃ₐ[F] L) →* IgusaAdelic.S p :=
  (invertWildCoordinate p).toMulEquiv.toMonoidHom.comp (ρ (L := L) E hE)

private abbrev μ := moduliAdelicAction (L := L) (p := p) E hE

/-- At every level the actual arithmetic action on a fine marked point descends
to a point on the quotient for its sign-enlarged Galois image. -/
def geometricAdelicQuotientField (M : IgusaAdelic.Level p)
    (a : specL ⟶ affineChart (mark (k := k) M) M.e)
    (ha : a ≫ (affineChart (mark (k := k) M) M.e ↘ specK (k := k)) = base (k := k))
    (f : EllObj.mk specL (base (k := k)) (E⁄L).toEllipticCurveGeom ⟶
      IgusaAuxiliaryOrdinary.markedFamily (mark (k := k) M))
    (hf : f.base = a ≫ chartTameProjection M.pos M.tame M.e)
    (horbit : ∀ σ : L ≃ₐ[F] L, ∃ g : IgusaGonality.LevelGroup p M.e (presentationLevel p M.N),
      IgusaGonality.tameReduction p M.e (level_dvd_presentation M) g ∈
        ((IgusaAdelic.reduction M).comp (μ (L := L) E hE)).range ∧
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a = a ≫
          (chartAction (mark (k := k) M) M.e g).asIso.hom) :
    (modularQuotient k p M.N M.pos M.tame M.e
      (IgusaPoonen.signEnlargement ((IgusaAdelic.reduction M).comp (μ (L := L) E hE)).range)).toScheme.functionField
      →ₐ[k] F := by
  have hj : Transcendental k
      ((Scheme.ΓSpecIso (.of L)).hom (a.appTop (chartJSection M.pos M.tame M.e))) := by
    rw [chartJ_eval_of_elliptic_family M.pos M.tame M.e a E f hf]
    exact (transcendental_algebraMap_iff (algebraMap F L).injective).mpr hE
  exact modularQuotientFieldDescendOfNonconstantJ M.pos M.tame (level_dvd_presentation M)
    M.e ((IgusaAdelic.reduction M).comp (μ (L := L) E hE)) a ha hj horbit

/-- Each finite reduction is realized by the Galois orbit of a fine modular point
over the original elliptic curve. -/
def HasAdelicMarkingOrbits : Prop :=
  ∀ M : IgusaAdelic.Level p,
      ∃ (a : specL (L := L) ⟶ affineChart (mark (k := k) M) M.e)
        (f : EllObj.mk specL (base (k := k)) (E⁄L).toEllipticCurveGeom ⟶
          IgusaAuxiliaryOrdinary.markedFamily (mark (k := k) M)),
        (a ≫ (affineChart (mark (k := k) M) M.e ↘ specK (k := k)) = base (k := k)) ∧
        f.base = a ≫ chartTameProjection M.pos M.tame M.e ∧
        ∀ σ : L ≃ₐ[F] L, ∃ g : IgusaGonality.LevelGroup p M.e (presentationLevel p M.N),
          IgusaGonality.tameReduction p M.e (level_dvd_presentation M) g ∈
            ((IgusaAdelic.reduction M).comp (μ (L := L) E hE)).range ∧
          Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a = a ≫
            (chartAction (mark (k := k) M) M.e g).asIso.hom

/-- The arithmetic index bound in S, conditional on realizing the fine marking
orbits at all finite levels and on closedness of the actual image. -/
theorem geometricAdelicAction_index_bound_of_marking_orbits
    (hclosed : IsClosed ((ρ (L := L) E hE).range : Set (IgusaAdelic.S p)))
    (hF : IsFunctionField k F) {d : ℕ} (hd : gonality k F ≤ d)
    (hmark : HasAdelicMarkingOrbits (L := L) (p := p) E hE) :
    (ρ (L := L) E hE).range.FiniteIndex ∧ (ρ (L := L) E hE).range.index ≤ (24 * (p^2 + 1) * d) / (p - 1) := by
  have hcompare (M : IgusaAdelic.Level p) :
      Nonempty ((modularQuotient k p M.N M.pos M.tame M.e
        (IgusaPoonen.signEnlargement ((IgusaAdelic.reduction M).comp (μ (L := L) E hE)).range)).toScheme.functionField
        →ₐ[k] F) := by
    obtain ⟨a, f, ha, hf, horbit⟩ := hmark M
    exact ⟨geometricAdelicQuotientField E hE M a ha f hf horbit⟩
  have hclosed' : IsClosed ((μ (L := L) E hE).range : Set (IgusaAdelic.S p)) := by
    change IsClosed (((invertWildCoordinate p).toMulEquiv.toMonoidHom.comp
      (ρ (L := L) E hE)).range : Set (IgusaAdelic.S p))
    rw [MonoidHom.range_comp, Subgroup.coe_map]
    exact (invertWildCoordinate p).toHomeomorph.isClosed_image.mpr hclosed
  have H := IgusaPoonen.representation_range_index_bound (μ (L := L) E hE)
    IgusaAdelic.Level.e IgusaAdelic.Level.N IgusaAdelic.reduction IgusaAdelic.reduction_surjective
    IgusaAdelic.Level.pos IgusaAdelic.Level.tame
    (IgusaAdelic.reduction_image_comaps_directed (μ (L := L) E hE))
    (IgusaAdelic.range_eq_iInf_reduction (μ (L := L) E hE) hclosed')
    hF hd (fun M ↦ Classical.choice (hcompare M))
  have hi : (μ (L := L) E hE).range.index = (ρ (L := L) E hE).range.index := by
    change ((invertWildCoordinate p).toMulEquiv.toMonoidHom.comp
      (ρ (L := L) E hE)).range.index = (ρ (L := L) E hE).range.index
    rw [MonoidHom.range_comp,
      Subgroup.index_map_of_bijective (invertWildCoordinate p).bijective]
  simpa only [Subgroup.finiteIndex_iff, hi] using H

#print axioms invertWildCoordinate
#print axioms geometricAdelicQuotientField
#print axioms geometricAdelicAction_index_bound_of_marking_orbits

end
end IgusaArithmetic
