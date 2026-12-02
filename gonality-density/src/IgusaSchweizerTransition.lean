import IgusaSchweizer
import TauCeti.FieldTheory.RatFunc.Automorphism

/-! # The finite transition on the smooth proper pure Igusa tower -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaGonality IgusaMarkedTower IgusaAllTame IgusaAuxiliaryCurve IgusaModularDegree
open scoped MatrixGroups IntermediateField

namespace IgusaSchweizer
noncomputable section

section FinePresentation

variable {K : Type} [Field K] [IsAlgClosed K] {p M : ℕ} [Fact p.Prime] [CharP K p] [NeZero M]
    (T : Mark K p M)

abbrev presentedCurve (e : ℕ) := quotientCurve T (one_dvd M) e (signs p e 1)

private def presentedEquiv (n : ℕ) : (presentedCurve T (n+1)).toScheme.functionField ≃ₐ[K] T.pureField n :=
  quotientCurveFunctionField T (one_dvd M) (n+1) (signs p (n+1) 1)

private def presentedJ (n : ℕ) : (presentedCurve T (n+1)).toScheme.functionField :=
  (presentedEquiv T n).symm (T.pureInvariantJ n)

private def presentedForget (n : ℕ) :
    (presentedCurve T (n+1)).toScheme.functionField →ₐ[K]
      (presentedCurve T (n+2)).toScheme.functionField :=
  (presentedEquiv T (n+1)).symm.toAlgHom.comp
    ((T.pureForget n).comp (presentedEquiv T n).toAlgHom)

set_option maxHeartbeats 850000 in
private theorem presentedForget_j (n : ℕ) :
    presentedForget T n (presentedJ T n) = presentedJ T (n+1) := by
  let a := presentedEquiv T n
  let b := presentedEquiv T (n+1)
  let x := T.pureInvariantJ n
  change b.symm (T.pureForget n (a (a.symm x))) = b.symm (T.pureInvariantJ (n+1))
  exact congrArg b.symm
    ((congrArg (T.pureForget n) (a.apply_symm_apply x)).trans (T.pureForget_invariantJ n))

/-- On the regular proper pure Igusa curves, the forgetful map is induced by
the restriction of primitive Verschiebung to the invariant fields. -/
def pureIgusaForget (n : ℕ) :
    (presentedCurve T (n+2)).toScheme ⟶ (presentedCurve T (n+1)).toScheme :=
  Scheme.homOfFunctionFieldAlgHom (k := K)
    (Scheme.IsCurveOver.valuationRing_stalk K _) (presentedForget T n)

instance (n : ℕ) : IsDominant (pureIgusaForget T n) := by
  unfold pureIgusaForget
  infer_instance

instance (n : ℕ) : (pureIgusaForget T n).IsOver (Spec (.of K)) := by
  unfold pureIgusaForget
  infer_instance

set_option maxHeartbeats 850000 in
private theorem pureIgusaForget_pullback (n : ℕ) :
    (pureIgusaForget T n).functionFieldAlgHom K = presentedForget T n :=
  Scheme.functionFieldAlgHom_homOfFunctionFieldAlgHom ..

private theorem pureJ_degree (n : ℕ) :
    Module.finrank K⟮presentedJ T n⟯ (presentedCurve T (n+1)).toScheme.functionField =
      (signs p (n+1) 1).index :=
  quotientJ_degree T (one_dvd M) (n+1) (signs p (n+1) 1) (Subgroup.mem_zpowers _)

private theorem pureJ_transcendental (n : ℕ) : Transcendental K (presentedJ T n) := by
  apply IgusaProjectiveJMap.transcendental_of_finrank_pos (presentedCurve T (n+1))
  rw [pureJ_degree]
  let : NeZero (p^(n+1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact (signs p (n+1) 1).index_pos

abbrev pureIgusaPresentationJMap (n : ℕ) : (presentedCurve T (n+1)).toScheme ⟶ projectiveLine K :=
  IgusaProjectiveJMap.toProjectiveLine _ (presentedJ T n) (pureJ_transcendental T n)

set_option maxHeartbeats 850000 in
theorem pureIgusaForget_jMap (n : ℕ) :
    (pureIgusaForget T n) ≫ pureIgusaPresentationJMap T n = pureIgusaPresentationJMap T (n+1) := by
  let eqv := (projectiveLine.functionFieldEquiv K).symm
  let f := (pureIgusaForget T n ≫ pureIgusaPresentationJMap T n).functionFieldAlgHom K
  let g := (pureIgusaPresentationJMap T (n+1)).functionFieldAlgHom K
  have he : f.comp eqv.toAlgHom = g.comp eqv.toAlgHom := by
    apply RatFunc.algHom_ext
    change (pureIgusaForget T n ≫ pureIgusaPresentationJMap T n).functionFieldMap (eqv RatFunc.X) =
      (pureIgusaPresentationJMap T (n+1)).functionFieldMap (eqv RatFunc.X)
    dsimp only [eqv]
    rw [Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply, IgusaProjectiveJMap.toProjectiveLine_coordinate, IgusaProjectiveJMap.toProjectiveLine_coordinate]
    change (pureIgusaForget T n).functionFieldAlgHom K (presentedJ T n) = _
    rw [pureIgusaForget_pullback T]
    exact presentedForget_j T n
  let h := Scheme.IsCurveOver.valuationRing_stalk K (presentedCurve T (n+2)).toScheme
  rw [← Scheme.homOfFunctionFieldAlgHom_functionFieldAlgHom (k := K) h (pureIgusaPresentationJMap T (n+1))]
  refine (Scheme.eq_homOfFunctionFieldAlgHom_iff h g _).mpr ?_
  intro y
  obtain ⟨x, rfl⟩ := eqv.surjective y
  exact DFunLike.congr_fun he x

instance (n : ℕ) : IsFinite (pureIgusaForget T n) := by
  have : IsFinite (pureIgusaForget T n ≫ pureIgusaPresentationJMap T n) :=
    (pureIgusaForget_jMap T n).symm ▸ inferInstanceAs (IsFinite (pureIgusaPresentationJMap T (n+1)))
  exact IsFinite.of_comp _ (pureIgusaPresentationJMap T n)

set_option maxHeartbeats 850000 in
/-- The projective pure-Igusa transition has degree p when the preceding level
exceeds two, so the two signs are distinct at both levels. -/
theorem pureIgusaForget_degree (n : ℕ) (hn : 2 < p^(n+1)) :
    Module.finrank ((pureIgusaForget T n).functionFieldAlgHom K).fieldRange
      (presentedCurve T (n+2)).toScheme.functionField = p := by
  let f := (pureIgusaForget T n).functionFieldAlgHom K
  let idx (i : ℕ) := (signs p i 1).index
  have hnt : 2 < p^(n+2) := hn.trans_le
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))
  have hi : idx (n+2) = idx (n+1) * p := by
    have h₀ : 2 * idx (n+1) = p^n * (p-1) := by
      exact (twice_pureSigns_index hn).trans (Nat.totient_prime_pow_succ Fact.out n)
    have h₁ : 2 * idx (n+2) = p^(n+1) * (p-1) := by
      exact (twice_pureSigns_index hnt).trans (Nat.totient_prime_pow_succ Fact.out (n+1))
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [h₁, ← mul_assoc, h₀, pow_succ]
    ring
  have he : f (presentedJ T n) = presentedJ T (n+1) := by
    dsimp only [f]
    rw [pureIgusaForget_pullback T, presentedForget_j]
  have h := degree_pullback f (presentedJ T n)
  rw [he, pureJ_degree, pureJ_degree, show (signs p (n+1+1) 1).index = idx (n+2) from rfl, hi] at h
  let : NeZero (p^(n+1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact Nat.eq_of_mul_eq_mul_left (show 0 < idx (n+1) from (signs p (n+1) 1).index_pos) h.symm

end FinePresentation

#print axioms pureIgusaForget_jMap
#print axioms instIsFinitePureIgusaForget
#print axioms pureIgusaForget_degree

end
end IgusaSchweizer
