import Theorem12GammaOneIndex
import TauCeti.FieldTheory.FunctionField.Gonality.Extension
import TauCeti.FieldTheory.IntermediateField.FieldRange

/-! The rational lower bound and the pullback of a degree-five pencil on X₁(25). -/

open AlgebraicGeometry CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry CongruenceSubgroup
open SectionFive SectionFive.GoodPrime GonalitySpecialization TheoremTwelve
open Theorem12 ArithmeticFunction
open scoped IntermediateField

namespace Remark35RationalTower
noncomputable section

/-- Rational gonality of the compactified modular curve. -/
abbrev rationalGonality (N : ℕ) (hN : 4 ≤ N) : ℕ := gonality ℚ (curve N hN).functionField

private theorem level25_valid : 4 ≤ (25 : ℕ) := by decide

private theorem level25_mul_valid {n : ℕ} (hn : 0 < n) : 4 ≤ 25 * n := by omega

private theorem primitiveCount_25 : primitiveCount 25 = 600 := by
  have hj : (primitiveCount 25 : ℚ) = (jordanTotient 2 25 : ℚ) := by
    exact_mod_cast primitiveCount_eq_jordanTotient (n := 25) (by decide)
  rw [jordanTotient_eq_prod 2 (by decide), show (25 : ℕ).primeFactors = {5} by
    rw [show (25 : ℕ) = 5 ^ 2 by decide, Nat.primeFactors_pow 5 (by decide),
      (show Nat.Prime 5 by decide).primeFactors]] at hj
  norm_num at hj
  exact_mod_cast hj

private theorem modularIndex_eq_half_primitiveCount {N : ℕ} (hN : 4 ≤ N) :
    (modularIndex (Gamma1 N) : ℚ) = (primitiveCount N : ℚ) / 2 := by
  rw [← gammaOneJordanIndex_eq_modularIndex N hN, gammaOneJordanIndex,
    ← primitiveCount_eq_jordanTotient (by omega : 0 < N), Int.cast_natCast]

/-- The projective index of Γ₁(25) equals 300. -/
theorem modularIndex_gammaOne25 : modularIndex (Gamma1 25) = 300 := by
  have h := modularIndex_eq_half_primitiveCount level25_valid
  rw [primitiveCount_25] at h
  norm_num at h
  exact_mod_cast h

private theorem rational_gonality_bound_of_good_prime {N p : ℕ} [NeZero N] [Fact p.Prime]
    (hN : 4 ≤ N) (hp : ¬ p ∣ N) :
    (p - 1) * primitiveCount N ≤ (24 * (p^2 + 1)) * rationalGonality N hN := by
  let : GeometricallyIntegral (modelStructure p N hp) := (gammaOne_model_good N p hN hp).2.2
  let : GeometricallyIntegral (genericStructure N p hp) := inferInstance
  have h := gammaOne_fieldFibre_gonality_bound N p hp hN (algebraMap (DVR p) ℚ)
  obtain ⟨e, _, he⟩ := exists_curveIso N p hp hN
  let : e.hom.IsOver (Spec (.of ℚ)) := ⟨he⟩
  let : IsIntegral (generic N p hp) := GeometricallyIntegral.isIntegral_of_subsingleton
    (genericStructure N p hp)
  let eField := AlgEquiv.ofRingEquiv (f := e.hom.functionFieldEquiv) (e.hom.functionFieldMap_algebraMap ℚ)
  change _ ≤ (24 * (p^2 + 1)) * gonality ℚ (generic N p hp).functionField at h
  rwa [eField.gonality_eq] at h

/-- The lower bound DΓ/60 holds for rational gonality at every level prime to 2 or 3. -/
theorem primitiveCount_le_gonality_mul_120 {N : ℕ} (hN : 4 ≤ N) (h6 : ¬ 6 ∣ N) :
    primitiveCount N ≤ 120 * rationalGonality N hN := by
  let : NeZero N := ⟨by omega⟩
  by_cases h2 : 2 ∣ N
  · have h3 : ¬ 3 ∣ N := fun h ↦ h6 ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h)
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h := rational_gonality_bound_of_good_prime hN h3
    norm_num at h
    omega
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h := rational_gonality_bound_of_good_prime hN h2
    simpa using h

/-- The rational gonality of X₁(25) is at least five. -/
theorem five_le_gonality_25 : 5 ≤ rationalGonality 25 level25_valid := by
  have h := primitiveCount_le_gonality_mul_120 level25_valid (by decide)
  rw [primitiveCount_25] at h
  omega

/-- A degree-five upper bound proves the exact rational gonality of X₁(25). -/
theorem gonality_25_eq_five (h25 : rationalGonality 25 level25_valid ≤ 5) :
    rationalGonality 25 level25_valid = 5 :=
  le_antisymm h25 five_le_gonality_25

/-- The degree of the forgetful map X₁(25n) → X₁(25) times 300 is the upper projective index. -/
theorem forgetLevel25_degree_mul_index {n : ℕ} (hn : 0 < n) :
    Module.finrank (forgetLevel 25 n level25_valid hn).functionFieldMap.hom.fieldRange
      (curve (25*n) (level25_mul_valid hn)).functionField * 300 = modularIndex (Gamma1 (25*n)) := by
  have h := forgetLevel_degree_mul_primitiveCount (a := 25) level25_valid hn
  rw [primitiveCount_25] at h
  have hQ : (Module.finrank (forgetLevel 25 n level25_valid hn).functionFieldMap.hom.fieldRange
      (curve (25*n) (level25_mul_valid hn)).functionField : ℚ) * 600 =
        (primitiveCount (25*n) : ℚ) := by exact_mod_cast h
  have hi := modularIndex_eq_half_primitiveCount (level25_mul_valid hn)
  have he : (Module.finrank (forgetLevel 25 n level25_valid hn).functionFieldMap.hom.fieldRange
      (curve (25*n) (level25_mul_valid hn)).functionField : ℚ) * 300 =
        (modularIndex (Gamma1 (25*n)) : ℚ) := by linarith
  exact_mod_cast he

/-- The pullback of a degree-five pencil on X₁(25) has degree DΓ/60 on X₁(25n)
for every positive n. -/
theorem exists_pencil_25_mul_of_gonality_25_le_five
    (h25 : rationalGonality 25 level25_valid ≤ 5) {n : ℕ} (hn : 0 < n) :
    ∃ t : (curve (25*n) (level25_mul_valid hn)).functionField, Transcendental ℚ t ∧
      Module.finrank ℚ⟮t⟯ (curve (25*n) (level25_mul_valid hn)).functionField * 60 =
        modularIndex (Gamma1 (25*n)) := by
  let f := forgetLevel 25 n level25_valid hn
  let : f.IsOver (Spec (.of ℚ)) := ⟨forgetLevel_over level25_valid hn⟩
  let F := (curve 25 level25_valid).functionField
  let E := (curve (25*n) (level25_mul_valid hn)).functionField
  let e := f.functionFieldAlgHom ℚ
  let : Algebra F E := e.toRingHom.toAlgebra
  let : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq fun r ↦ (e.commutes r).symm
  have hF : IsFunctionField ℚ F := Scheme.IsCurveOver.isFunctionField
  obtain ⟨t, ht, hdeg⟩ := exists_finrank_adjoin_eq_gonality hF
  have hTx : Transcendental ℚ (e t) := fun h ↦ ht ((isAlgebraic_algHom_iff e e.injective).mp h)
  have he : Module.finrank e.fieldRange E = Module.finrank F E :=
    e.finrank_fieldRange (fun _ ↦ rfl)
  have hd := forgetLevel25_degree_mul_index hn
  change Module.finrank e.fieldRange E * 300 = _ at hd
  have hg : gonality ℚ F = 5 := gonality_25_eq_five h25
  refine ⟨e t, hTx, ?_⟩
  change Module.finrank ℚ⟮algebraMap F E t⟯ E * 60 = _
  rw [IntermediateField.finrank_adjoin_simple_algebraMap, hdeg, ← he,
    hg]
  calc
    (5 * Module.finrank e.fieldRange E) * 60 =
        Module.finrank e.fieldRange E * 300 := by ring
    _ = _ := hd

/-- Pulling a gonality pencil back along the forgetful map gives the rational upper bound. -/
theorem gonality_25_mul_upper_of_gonality_25_le_five
    (h25 : rationalGonality 25 level25_valid ≤ 5) {n : ℕ} (hn : 0 < n) :
    rationalGonality (25*n) (level25_mul_valid hn) * 60 ≤ modularIndex (Gamma1 (25*n)) := by
  obtain ⟨t, ht, hdeg⟩ := exists_pencil_25_mul_of_gonality_25_le_five h25 hn
  rw [← hdeg]
  exact Nat.mul_le_mul_right 60 (gonality_le_finrank_adjoin ht)

/-- The exact rational gonality in Remark 3.5 follows throughout the tower from a degree-five
pencil at level 25. -/
theorem gonality_25_mul_eq_index_div_sixty
    (h25 : rationalGonality 25 level25_valid ≤ 5) {n : ℕ} (hn : 0 < n) (h6 : ¬ 6 ∣ n) :
    (rationalGonality (25*n) (level25_mul_valid hn) : ℚ) =
      (modularIndex (Gamma1 (25*n)) : ℚ) / 60 := by
  have hu : (rationalGonality (25*n) (level25_mul_valid hn) : ℚ) * 60 ≤
      (modularIndex (Gamma1 (25*n)) : ℚ) := by
    exact_mod_cast gonality_25_mul_upper_of_gonality_25_le_five h25 hn
  have hlo := primitiveCount_le_gonality_mul_120 (level25_mul_valid hn) (by omega : ¬ 6 ∣ 25*n)
  have hl : (primitiveCount (25*n) : ℚ) ≤ 120 * rationalGonality (25*n) (level25_mul_valid hn) := by
    exact_mod_cast hlo
  apply le_antisymm ((le_div_iff₀ (by norm_num : (0 : ℚ) < 60)).mpr hu)
  rw [modularIndex_eq_half_primitiveCount (level25_mul_valid hn)]
  linarith

#print axioms modularIndex_gammaOne25
#print axioms five_le_gonality_25
#print axioms forgetLevel25_degree_mul_index
#print axioms exists_pencil_25_mul_of_gonality_25_le_five
#print axioms gonality_25_mul_eq_index_div_sixty

end
end Remark35RationalTower
