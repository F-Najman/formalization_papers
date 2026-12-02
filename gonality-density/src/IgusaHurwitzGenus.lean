import IgusaTameCuspRefinement
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

/-! # The genus formula for tame principal modular curves from refinement ramification -/

open TauCeti IgusaMarkedTower IgusaGonality IgusaAuxiliaryDescent IgusaAuxiliaryModuli
open IgusaModularDegree
open scoped IntermediateField

namespace IgusaAllTame

noncomputable section

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

/-- Genus is transported by an equivalence of function fields over their common constants. -/
theorem genus_eq_of_algEquiv {K F L : Type*} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] (e : F ≃ₐ[K] L) : genus K F = genus K L :=
  (genus_eq_of_ringEquiv (.refl K) e.toRingEquiv e.commutes).symm

theorem principalIndex_div_eq_cuspCount {N : ℕ} [NeZero N] :
    principalIndex N / N = principalCuspCount N := by
  rw [principalIndex_eq_level_mul_cuspCount, Nat.mul_div_cancel_left _ (NeZero.pos N)]

section Refinement

variable {K : Type} [Field K] [IsAlgClosed K] {N M p : ℕ} [NeZero N] [NeZero M]
    [Fact p.Prime] [CharP K p] (T : Mark K p M) (hNM : N ∣ M) (hN : (N : K) ≠ 0) (h3 : 3 ≤ N)

local notation "U" => reduceMark T hNM hN h3
local notation "f" => tamePullback T hNM hN h3
local notation "A" => AlgHom.fieldRange f
local notation "F" => T.base.functionField

private local instance finiteRelative : FiniteDimensional A F := by
  rw [tamePullback_fieldRange]
  let ρ := T.tameFieldAction (Theorem12.tameComponent_stable T)
  let H := (tameReduction p 0 hNM).ker.map ρ
  let : Finite H := Finite.of_surjective _ (ρ.subgroupMap_surjective _)
  exact inferInstanceAs (FiniteDimensional (FixedPoints.subfield H F) F)

private local instance separableRelative : Algebra.IsSeparable A F := by
  rw [tamePullback_fieldRange]
  let ρ := T.tameFieldAction (Theorem12.tameComponent_stable T)
  let H := (tameReduction p 0 hNM).ker.map ρ
  let : Finite H := Finite.of_surjective _ (ρ.subgroupMap_surjective _)
  exact (inferInstance : IsGalois (FixedPoints.subfield H F) F).to_isSeparable

private theorem baseFunctionField : IsFunctionField K A :=
  T.base_oneVariable.of_isAlgebraic_top

/-- The extension degree at a tame level refinement is the ratio of principal indices. -/
theorem tamePullback_degree_mul_index :
    Module.finrank A F * principalIndex N = principalIndex M := by
  have H := degree_pullback f (tameJ U)
  rw [tamePullback_j T hNM hN h3, tameJ_degree T, tameJ_degree U, mul_comm] at H
  exact H.symm

private theorem cuspCount_mul_refinement :
    principalCuspCount M * (M / N) = Module.finrank A F * principalCuspCount N := by
  apply Nat.eq_of_mul_eq_mul_left (NeZero.pos N)
  calc
    _ = (M / N * N) * principalCuspCount M := by ring
    _ = principalIndex M := by
      rw [Nat.div_mul_cancel hNM, principalIndex_eq_level_mul_cuspCount]
    _ = Module.finrank A F * principalIndex N := (tamePullback_degree_mul_index T hNM hN h3).symm
    _ = _ := by rw [principalIndex_eq_level_mul_cuspCount]; ring

/-- If the finite-j places are unramified, the global different degree comes from the cusps. -/
theorem degree_refinement_different_of_interior_unramified
    (hInterior : ∀ P : Place K F, 0 ≤ P.ord (tameJ T) →
      Place.differentExponent K A P = 0) :
    Divisor.degree (Divisor.different K F (baseFunctionField T hNM hN h3)) =
      (principalCuspCount M : ℤ) * ((M / N - 1 : ℕ) : ℤ) := by
  classical
  let D := Divisor.different K F (baseFunctionField T hNM hN h3)
  let S := (Place.finite_setOf_ord_neg T.base_oneVariable (tameJ T)).toFinset
  have hS (P : Place K F) : P ∈ S ↔ P.ord (tameJ T) < 0 := Set.Finite.mem_toFinset _
  have hsub : D.support ⊆ S := by
    intro P hP
    apply (hS P).mpr
    by_contra! hregular
    have hh := (Divisor.mem_support_different_iff K F (baseFunctionField T hNM hN h3)).mp hP
    exact hh (hInterior P hregular)
  rw [Divisor.degree_eq_sum_support]
  change ∑ P ∈ D.support, D P * (P.degree : ℤ) = _
  rw [Finset.sum_subset hsub (fun P _ hP => by rw [Finsupp.notMem_support_iff.mp hP, zero_mul])]
  have hcoeff (P : Place K F) : D P = (Place.differentExponent K A P : ℤ) :=
    Divisor.coeff_different K F (baseFunctionField T hNM hN h3) P
  simp only [hcoeff]
  have H := congrArg (fun a : ℕ => (a : ℤ)) (sum_cusp_different T hNM hN h3)
  rw [principalIndex_div_eq_cuspCount] at H
  push_cast at H
  exact H

/-- The Euler-characteristic expression for a modular curve with its cusps removed is
multiplicative under changing the full tame level. -/
theorem tame_genus_cusp_expression_pullback
    (hInterior : ∀ P : Place K F, 0 ≤ P.ord (tameJ T) →
      Place.differentExponent K A P = 0) :
    2 * (genus K F : ℤ) - 2 + (principalCuspCount M : ℤ) =
      (Module.finrank A F : ℤ) *
        (2 * (genus K (U).base.functionField : ℤ) - 2 + (principalCuspCount N : ℤ)) := by
  have H := hurwitz_genus_formula (baseFunctionField T hNM hN h3) T.base_oneVariable
    isIntegrallyClosedIn_of_isAlgClosed isIntegrallyClosedIn_of_isAlgClosed
  simp only [Module.finrank_self, Nat.cast_one, one_mul] at H
  have hgen : genus K (U).base.functionField = genus K A :=
    genus_eq_of_algEquiv (AlgEquiv.ofInjectiveField f)
  rw [degree_refinement_different_of_interior_unramified T hNM hN h3 hInterior, ← hgen] at H
  have hpos : 1 ≤ M / N :=
    (Nat.le_div_iff_mul_le (NeZero.pos N)).mpr (by simpa using Nat.le_of_dvd (NeZero.pos M) hNM)
  rw [Nat.cast_sub hpos, Nat.cast_one] at H
  have hc := congrArg (fun n : ℕ => (n : ℤ)) (cuspCount_mul_refinement T hNM hN h3)
  simp only [Nat.cast_mul] at hc
  linear_combination H + hc

/-- The finite-j ramification assertion needed to apply Hurwitz to all refinements
in a fixed characteristic. -/
def FiniteJDifferentZero (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    Prop :=
  ∀ {N M : ℕ} [NeZero N] [NeZero M] (T : Mark K p M) (hNM : N ∣ M) (hN : (N : K) ≠ 0)
    (h3 : 3 ≤ N) (P : Place K T.base.functionField), 0 ≤ P.ord (tameJ T) →
    Place.differentExponent K (tamePullback T hNM hN h3).fieldRange P = 0

end Refinement

#print axioms degree_refinement_different_of_interior_unramified
#print axioms tame_genus_cusp_expression_pullback

end

end IgusaAllTame
