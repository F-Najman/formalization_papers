import IgusaComponentMassBound

/-! # The numerical statements of Section 7 on the actual marked tower -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaDifferentPlace IgusaFullLevelUniversal IgusaPrincipalMass IgusaCountedCenters
open scoped IntermediateField
namespace IgusaMarkedTower.Mark
noncomputable section
universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {p N : ℕ} [Fact p.Prime] [CharP K p] [NeZero N]
    (T : Mark K p N)

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
theorem base_oneVariable : IsFunctionField K T.base.functionField := by
  let m := T.baseMap
  have hm : SmoothOfRelativeDimension 1 m := component_smooth K N T.tame T.fine T.point
  let _ : LocallyOfFiniteType (T.base ↘ Spec (.of K)) := (component_finiteType_quasiSeparated K N T.tame T.fine T.point).1
  apply (isFunctionField_functionField_iff K).mpr
  exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension m

/-- The full structural map realizes the expected degree over the tame base, so pullback
always gives the upper bound in Proposition 7.6. -/
theorem gonality_upper (n : ℕ) :
    gonality K (T.positive n).functionField ≤ (p^(n+1)).totient * gonality K T.base.functionField := by
  let f := T.projection n
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := functionField_isScalarTower_of_isOver f K
  have H := gonality_le_finrank_mul_gonality (F' := (T.positive n).functionField) T.base_oneVariable
  rw [(T.quotient n).fieldExtension.1] at H
  exact H

/-- The exact equality in Proposition 7.6(a) follows on the marked component as soon
as its supersingular points outnumber twice its tame gonality times p−1. -/
theorem gonality_eq_of_mass (h : 2*((p-1)*gonality K T.base.functionField) ≤ T.supersingularCount) (n : ℕ) :
    gonality K (T.positive n).functionField = (p^(n+1)).totient * gonality K T.base.functionField := by
  apply gonality_of_descent (T.projection n) (T.quotient n) (T.oneVariable n) T.base_oneVariable (T.projection_degree n)
  rw [Nat.totient_prime_pow (Fact.out : p.Prime) (Nat.succ_pos n)]
  simpa only [Nat.succ_sub_one] using (show 2*(p^n*(p-1)*gonality K T.base.functionField) ≤ _ from by
    calc
      _ = (2*((p-1)*gonality K T.base.functionField))*p^n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h)

theorem minimizer_descends_of_mass (h : 2*((p-1)*gonality K T.base.functionField) < T.supersingularCount)
    (n : ℕ) {z : (T.positive n).functionField} (hz : Module.finrank K⟮z⟯ (T.positive n).functionField =
    gonality K (T.positive n).functionField) : z ∈ Set.range (T.projection n).functionFieldMap.hom := by
  apply minimizer_descends (T.projection n) (T.quotient n) T.base_oneVariable (T.projection_degree n) _ hz
  rw [Nat.totient_prime_pow (Fact.out : p.Prime) (Nat.succ_pos n), Nat.succ_sub_one]
  calc
    _ = (2*((p-1)*gonality K T.base.functionField))*p^n := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right h (pow_pos (Fact.out : p.Prime).pos n)

variable (hmass : (p-1)*IgusaGonality.principalIndex N ≤ 12*T.supersingularCount)

include hmass in
/-- Lemma 7.3 at the first positive level, using the numerical supersingular mass. -/
theorem first_of_count {z : (T.positive 0).functionField}
    (hz : z ∉ Set.range (T.projection 0).functionFieldMap.hom) :
    (p-1)*IgusaGonality.principalIndex N ≤ 24*Module.finrank K⟮z⟯ (T.positive 0).functionField := by
  have h := hmass.trans (Nat.mul_le_mul_left 12 (T.first_degree z hz))
  simpa only [← mul_assoc, Nat.reduceMul] using h

include hmass in
/-- Lemma 7.3 at every wild step. The hypothesis supplies the numerical supersingular mass. -/
theorem wild_of_count (n : ℕ) {z : (T.positive (n+1)).functionField}
    (hz : z ∉ Set.range (T.forget n).functionFieldMap.hom) :
    (p-1)*IgusaGonality.principalIndex N*p^(2*(n+1)) ≤ 24*Module.finrank K⟮z⟯ (T.positive (n+1)).functionField := by
  have h := Nat.mul_le_mul_right (p^(2*(n+1))) hmass
  exact h.trans (by simpa only [mul_assoc, ← Nat.mul_assoc 12 2, Nat.reduceMul]
    using Nat.mul_le_mul_left 12 (T.wild_degree n z hz))

include hmass in
/-- Corollary 7.4 for the full structural morphism to the tame component. -/
theorem descent_of_count (n : ℕ) {z : (T.positive n).functionField}
    (hsmall : 24*Module.finrank K⟮z⟯ (T.positive n).functionField <
      (p^(n+1)).totient*IgusaGonality.principalIndex N) :
    z ∈ Set.range (T.projection n).functionFieldMap.hom := by
  by_contra hz
  have h := Nat.mul_le_mul_right (p^n) hmass
  have he := Nat.mul_le_mul_left 12 (T.projection_degree n z hz)
  rw [Nat.totient_prime_pow (Fact.out : p.Prime) (Nat.succ_pos n), Nat.succ_sub_one] at hsmall
  rw [mul_assoc 12, mul_comm ((p-1)*IgusaGonality.principalIndex N), ← mul_assoc] at h
  exact hsmall.not_ge (h.trans (by simpa only [← Nat.mul_assoc 12 2, Nat.reduceMul] using he))

variable [DecidableEq K] (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N)
  (hcomp : T.ContainsPairingPoints ζ)

include hζ hcomp in
/-- Lemma 7.3 at the first positive level, assuming containment of the fixed-pairing points. -/
theorem lemma_7_3_first {z : (T.positive 0).functionField}
    (hz : z ∉ Set.range (T.projection 0).functionFieldMap.hom) :
    (p-1)*IgusaGonality.principalIndex N ≤ 24*Module.finrank K⟮z⟯ (T.positive 0).functionField :=
  T.first_of_count (T.count_ge_of_containment ζ hζ hcomp) hz

include hζ hcomp in
/-- Lemma 7.3 at every wild step. The only geometric premise is the common component. -/
theorem lemma_7_3_wild (n : ℕ) {z : (T.positive (n+1)).functionField}
    (hz : z ∉ Set.range (T.forget n).functionFieldMap.hom) :
    (p-1)*IgusaGonality.principalIndex N*p^(2*(n+1)) ≤ 24*Module.finrank K⟮z⟯ (T.positive (n+1)).functionField :=
  T.wild_of_count (T.count_ge_of_containment ζ hζ hcomp) n hz

include hζ hcomp in
/-- Corollary 7.4 for the full structural morphism to the tame component. -/
theorem corollary_7_4 (n : ℕ) {z : (T.positive n).functionField}
    (hsmall : 24*Module.finrank K⟮z⟯ (T.positive n).functionField <
      (p^(n+1)).totient*IgusaGonality.principalIndex N) :
    z ∈ Set.range (T.projection n).functionFieldMap.hom :=
  T.descent_of_count (T.count_ge_of_containment ζ hζ hcomp) n hsmall

end
end IgusaMarkedTower.Mark
