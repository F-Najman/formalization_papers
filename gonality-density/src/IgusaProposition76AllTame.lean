import IgusaPrimeRatioGonality
import IgusaHurwitzGenusActual
import IgusaProposition76Levels
import IgusaProperTameDescent

/-! # Proposition 7.6 for every tame level -/
open AlgebraicGeometry CategoryTheory TauCeti IgusaGonality IgusaMarkedTower
open IgusaAuxiliaryDescent IgusaProperTameDescent IgusaFullLevelUniversal
open scoped IntermediateField

namespace IgusaAllTame
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [Fact p.Prime] [CharP K p]

/-- At every tame level at least five the full-level gonality is strictly below DΓ(N)/24. -/
theorem tame_strict_upper [NeZero N] (T : Mark K p N) (hN : 5 ≤ N) :
    24 * gonality K T.base.functionField < principalIndex N :=
  tame_strict_of_six_and_primes T hN tame_strict_upper_six
    (fun _ _ hp hℓ U => tame_strict_upper_prime U hp hℓ)

/-- Level four supplies the endpoint of the weak inequality. -/
theorem tame_upper [NeZero N] (T : Mark K p N) (hN : 4 ≤ N) :
    24 * gonality K T.base.functionField ≤ principalIndex N := by
  by_cases h : N = 4
  · exact tame_upper_of_four_dvd T (by rw [h])
  · exact (tame_strict_upper T (by omega)).le

/-- The tame compactification and its dense modular component have the same function field. -/
def properBaseToAffine [NeZero N] (T : Mark K p N) :
    (properBase T).functionField ≃ₐ[K] T.base.functionField := by
  let j := (tameCompactification T).j
  have : IsDominant j := componentCompactification_dominant K N T.tame T.fine T.point
  have : j.IsOver (Spec (.of K)) := ⟨(tameCompactification T).obj.ι_π⟩
  exact { __ := j.functionFieldEquiv, commutes' := j.functionFieldMap_algebraMap K }

/-- Proposition 7.6(a) on the compactified curves, for every positive exponent n+1. -/
theorem proposition_7_6_a_all_tame [NeZero N] (T : Mark K p N) (hN : 4 ≤ N) (n : ℕ) :
    gonality K (properCover T n).functionField =
      (p^(n+1)).totient * gonality K (properBase T).functionField := by
  rw [(properToAffine T n).gonality_eq, (properBaseToAffine T).gonality_eq]
  exact marked_gonality_eq_of_tame_bound T (tame_upper T hN) n

/-- Every minimizing rational function descends along the actual projection of
proper curves as soon as the tame level is at least five. -/
theorem proposition_7_6_a_minimizers_all_tame [NeZero N] (T : Mark K p N) (hN : 5 ≤ N)
    (n : ℕ) (z : (properCover T n).functionField)
    (hz : Module.finrank K⟮z⟯ (properCover T n).functionField =
      gonality K (properCover T n).functionField) :
    z ∈ Set.range (properProjection T n).functionFieldMap.hom := by
  apply (properToAffine_mem_range_projection T n z).mpr
  apply marked_minimizer_descends_of_tame_strict T (tame_strict_upper T hN) n
  exact (properToAffine_degree T n z).trans (hz.trans (properToAffine T n).gonality_eq)

/-- The quotient inequality on the proper quotient formed from any chosen tame
component, using the same component on the two sides. -/
theorem proposition_7_6_b_on_component [NeZero N] (T : Mark K p N) (h4 : 4 ≤ N)
    (e : ℕ) (H : Subgroup (LevelGroup p e N)) (hH : diagonalSign p e N ∈ H) :
    gonality K (properBase T).functionField * H.index ≤
      principalIndex N * gonality K (IgusaAuxiliaryCurve.quotientCurve T (dvd_refl N) e H).toScheme.functionField := by
  rw [(properBaseToAffine T).gonality_eq]
  exact (presentation_quotient_bounds T (dvd_refl N) e H (tame_upper T h4)).2 hH

/-- Proposition 7.6(b) on the canonical smooth projective modular quotient,
including exponent zero. -/
theorem proposition_7_6_b_all_tame (K : Type) [Field K] [IsAlgClosed K] (p : ℕ)
    [Fact p.Prime] [CharP K p] {N : ℕ} (hN : 0 < N) (ht : ¬ p ∣ N) (h4 : 4 ≤ N)
    (e : ℕ) (H : Subgroup (LevelGroup p e N)) (hH : diagonalSign p e N ∈ H) :
    presentationBaseGonality K p hN ht * H.index ≤
      principalIndex N * gonality K (modularQuotient K p N hN ht e H).toScheme.functionField := by
  have hm : presentationLevel p N = N := by simp [presentationLevel, show 3 ≤ N by omega]
  let : NeZero (presentationLevel p N) := ⟨by rw [hm]; exact hN.ne'⟩
  apply proposition_7_6_b K p hN ht h4 e H hH
  rw [← congrArg principalIndex hm]
  exact tame_upper (presentationMark K p N hN ht) (by change 4 ≤ presentationLevel p N; rwa [hm])

#print axioms tame_strict_upper
#print axioms tame_upper
#print axioms proposition_7_6_a_all_tame
#print axioms proposition_7_6_a_minimizers_all_tame
#print axioms proposition_7_6_b_on_component
#print axioms proposition_7_6_b_all_tame
end
end IgusaAllTame
