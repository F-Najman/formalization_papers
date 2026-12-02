import Theorem12GammaOneFibres

/-! # The paper's rational gonality bounds for Γ₁ -/

open AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry GonalitySpecialization
open NajmanSupersingular.YOneModel SectionFive SectionFive.GoodPrime

namespace TheoremTwelve
noncomputable section

/-- The projective index of Γ₁(N), expressed as half the second Jordan totient. -/
def gammaOneJordanIndex (N : ℕ) : ℚ := (ArithmeticFunction.jordanTotient 2 N : ℤ) / 2

private theorem rational_bound_of_mul_bound (N p d : ℕ) [Fact p.Prime] (hN : 4 ≤ N)
    (h : (p-1) * primitiveCount N ≤ (24*(p^2+1)) * d) :
    ((p : ℚ)-1) / (12*((p : ℚ)^2+1)) * gammaOneJordanIndex N ≤ (d : ℚ) := by
  have hp := (Fact.out : p.Prime).one_le
  have hQ : ((p : ℚ)-1) * primitiveCount N ≤ (24*((p : ℚ)^2+1)) * d := by
    rw [← Nat.cast_one, ← Nat.cast_sub hp]
    exact_mod_cast h
  have hj : (ArithmeticFunction.jordanTotient 2 N : ℚ) = (primitiveCount N : ℚ) := by
    exact_mod_cast (primitiveCount_eq_jordanTotient (n := N) (by omega)).symm
  have hpos : (0 : ℚ) < 24*((p : ℚ)^2+1) := by positivity
  rw [gammaOneJordanIndex, hj]
  calc
    _ = (((p : ℚ)-1) * primitiveCount N) / (24*((p : ℚ)^2+1)) := by
      field_simp
      ring
    _ ≤ _ := (div_le_iff₀ hpos).mpr (by simpa only [mul_comm (d : ℚ)] using hQ)

variable (N : ℕ) [NeZero N]

/-- The structural morphism of the canonical compactification over the complex numbers. -/
abbrev gammaOneComplexStructure :=
  modularJLineFiberStructure N ℂ (Nat.cast_ne_zero.mpr (NeZero.ne N))

theorem gammaOneComplex_geometricallyIntegral (hN : 4 ≤ N) :
    GeometricallyIntegral (gammaOneComplexStructure N) := by
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N+1)
  let : Fact p.Prime := ⟨hp⟩
  have hpd : ¬ p ∣ N := fun h =>
    (show ¬ p ≤ N from by omega) (Nat.le_of_dvd (NeZero.pos N) h)
  exact gammaOne_canonicalField_geometricallyIntegral N p hpd hN (complexCoefficientMap p) _

/-- Theorem 1.2 for the canonical complex Γ₁ curve, with the paper's rational coefficient. -/
theorem gammaOne_complex_rational_bound (p : ℕ) [Fact p.Prime] (hN : 4 ≤ N) (hp : ¬ p ∣ N) :
    letI := gammaOneComplex_geometricallyIntegral N hN
    ((p : ℚ)-1) / (12*((p : ℚ)^2+1)) * gammaOneJordanIndex N ≤
      (fieldMorphismGonality (gammaOneComplexStructure N) : ℚ) := by
  let _ := gammaOneComplex_geometricallyIntegral N hN
  exact rational_bound_of_mul_bound N p _ hN
    (gammaOne_canonicalField_gonality_bound N p hp hN (complexCoefficientMap p) _)

/-- The structural morphism of the canonical geometric special fibre at p. -/
abbrev gammaOneGeometricSpecialStructure (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ N) :=
  modularJLineFiberStructure N (AlgebraicClosure (ZMod p)) (by
    rw [← map_natCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))]
    exact (map_ne_zero _).mpr (level_nonzero_residue p N hp))

theorem gammaOneGeometricSpecial_geometricallyIntegral
    (p : ℕ) [Fact p.Prime] (hN : 4 ≤ N) (hp : ¬ p ∣ N) :
    GeometricallyIntegral (gammaOneGeometricSpecialStructure N p hp) :=
  gammaOne_canonicalField_geometricallyIntegral N p hp hN (geometricSpecialCoefficientMap p) _

/-- Theorem 1.2 for the canonical geometric reduction of the Γ₁ curve. -/
theorem gammaOne_geometricSpecial_rational_bound (p : ℕ) [Fact p.Prime]
    (hN : 4 ≤ N) (hp : ¬ p ∣ N) :
    letI := gammaOneGeometricSpecial_geometricallyIntegral N p hN hp
    ((p : ℚ)-1) / (12*((p : ℚ)^2+1)) * gammaOneJordanIndex N ≤
      (fieldMorphismGonality (gammaOneGeometricSpecialStructure N p hp) : ℚ) := by
  let _ := gammaOneGeometricSpecial_geometricallyIntegral N p hN hp
  exact rational_bound_of_mul_bound N p _ hN
    (gammaOne_canonicalField_gonality_bound N p hp hN (geometricSpecialCoefficientMap p) _)

/-- The D/60 corollary over the complex numbers when six does not divide the level. -/
theorem gammaOne_complex_index_div_sixty (hN : 4 ≤ N) (h6 : ¬ 6 ∣ N) :
    letI := gammaOneComplex_geometricallyIntegral N hN
    gammaOneJordanIndex N / 60 ≤ (fieldMorphismGonality (gammaOneComplexStructure N) : ℚ) := by
  let _ := gammaOneComplex_geometricallyIntegral N hN
  by_cases h2 : 2 ∣ N
  · have h3 : ¬ 3 ∣ N := fun h =>
      h6 ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h)
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    convert gammaOne_complex_rational_bound N 3 hN h3 using 1
    ring
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    convert gammaOne_complex_rational_bound N 2 hN h2 using 1
    ring

#print axioms gammaOne_complex_rational_bound
#print axioms gammaOne_geometricSpecial_rational_bound
#print axioms gammaOne_complex_index_div_sixty

end
end TheoremTwelve
