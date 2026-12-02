import Theorem12CongruenceIndex
import Theorem12GammaOneRational
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ArithmeticFunction.DedekindPsi

/-! # The projective index and the gonality bounds for Γ₁ -/

open scoped MatrixGroups BigOperators
open ArithmeticFunction CongruenceSubgroup

namespace TheoremTwelve
noncomputable section

private theorem gammaZero_index_eq_dedekindPsi {N : ℕ} (hN : N ≠ 0) :
    ((Gamma0 N).index : ℚ) = (dedekindPsi N : ℚ) := by
  let s := N.primeFactors
  have hp (p : ℕ) (h : p ∈ s) : (p : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero
  have hprod : (∏ p ∈ s, (p : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  apply (mul_left_inj' hprod).mp
  calc
    ((Gamma0 N).index : ℚ) * ∏ p ∈ s, (p : ℚ) = (N : ℚ) * ∏ p ∈ s, ((p : ℚ) + 1) := by
      have h := congrArg (Nat.cast (R := ℚ)) (Gamma0_index_mul_prod_primeFactors (N := N))
      push_cast at h
      exact h
    _ = (dedekindPsi N : ℚ) * ∏ p ∈ s, (p : ℚ) := by
      rw [dedekindPsi_eq_prod hN, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun p h ↦ ?_
      field_simp [hp p h]

/-- The projective index of Γ₁(N) is half the second Jordan totient. -/
theorem gammaOneJordanIndex_eq_modularIndex (N : ℕ) (hN : 4 ≤ N) :
    gammaOneJordanIndex N = (Theorem12.modularIndex (Gamma1 N) : ℚ) := by
  let : NeZero N := ⟨by omega⟩
  have hneg : (-1 : SL(2, ℤ)) ∉ Gamma1 N := fun h =>
    (by omega : ¬ N ≤ 2) (Nat.le_of_dvd (by decide) (neg_one_mem_Gamma1_iff.mp h))
  have h2 := Matrix.SpecialLinearGroup.index_eq_two_mul_index_withCenter_of_neg_one_notMem hneg
  have hIndex : (Gamma1 N).index = 2 * Theorem12.modularIndex (Gamma1 N) := by
    simpa [Subgroup.withCenter, Theorem12.modularIndex, Theorem12.center_int_eq_signs] using h2
  have hJordan : ((Gamma1 N).index : ℚ) = (jordanTotient 2 N : ℚ) := by
    rw [Gamma1_index, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.cast_mul,
      gammaZero_index_eq_dedekindPsi (NeZero.ne N), ← dedekindPsi_mul_totient]
    push_cast
    ring
  rw [gammaOneJordanIndex, ← hJordan, hIndex]
  push_cast
  ring

open GonalitySpecialization

variable (N : ℕ) [NeZero N]

theorem gammaOne_complex_projectiveIndex_bound
    (p : ℕ) [Fact p.Prime] (hN : 4 ≤ N) (hp : ¬ p ∣ N) :
    letI := gammaOneComplex_geometricallyIntegral N hN
    ((p : ℚ)-1) / (12*((p : ℚ)^2+1)) * Theorem12.modularIndex (Gamma1 N) ≤
      (fieldMorphismGonality (gammaOneComplexStructure N) : ℚ) := by
  simpa only [gammaOneJordanIndex_eq_modularIndex N hN] using
    gammaOne_complex_rational_bound N p hN hp

theorem gammaOne_geometricSpecial_projectiveIndex_bound
    (p : ℕ) [Fact p.Prime] (hN : 4 ≤ N) (hp : ¬ p ∣ N) :
    letI := gammaOneGeometricSpecial_geometricallyIntegral N p hN hp
    ((p : ℚ)-1) / (12*((p : ℚ)^2+1)) * Theorem12.modularIndex (Gamma1 N) ≤
      (fieldMorphismGonality (gammaOneGeometricSpecialStructure N p hp) : ℚ) := by
  simpa only [gammaOneJordanIndex_eq_modularIndex N hN] using
    gammaOne_geometricSpecial_rational_bound N p hN hp

theorem gammaOne_complex_projectiveIndex_div_sixty (hN : 4 ≤ N) (h6 : ¬ 6 ∣ N) :
    letI := gammaOneComplex_geometricallyIntegral N hN
    (Theorem12.modularIndex (Gamma1 N) : ℚ) / 60 ≤
      (fieldMorphismGonality (gammaOneComplexStructure N) : ℚ) := by
  simpa only [gammaOneJordanIndex_eq_modularIndex N hN] using
    gammaOne_complex_index_div_sixty N hN h6

#print axioms gammaOneJordanIndex_eq_modularIndex
#print axioms gammaOne_complex_projectiveIndex_bound
#print axioms gammaOne_geometricSpecial_projectiveIndex_bound
#print axioms gammaOne_complex_projectiveIndex_div_sixty

end
end TheoremTwelve
