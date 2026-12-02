import SectionFiveQuinaryAgreement
import SectionFiveBinaryAgreement
import SectionFiveGoodPrimeGonality
import SectionFiveGoodPrimeDensity
import SectionFiveTernaryDensity

/-! # Density and sporadic lifts using the auxiliary primes two and five -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity GonalitySpecialization
open NajmanSupersingular.YOneModel
namespace SectionFive
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem quinaryDensityEven (N : ℕ) (hN : 4 ≤ N) (he : 2 ∣ N) (h5 : ¬5 ∣ N) :
    SporadicLifts.DensityBound (curve N hN ↘ Spec (.of ℚ)) (primitiveCount N) 216 := by
  let : NeZero N := ⟨by omega⟩
  obtain ⟨hs,hp,hi⟩ := GoodPrime.model_good 5 N h5 hN he
  apply GoodPrime.density_of_special_estimates (k := Quinary.F25) N 5 h5 hN
    (primitiveCount N) 216
  · intro d hd K _ g
    apply GoodPrime.degree_lt_gonality_of_special_bound 5 N h5 hN 156 d (by omega) _ g
    exact fun L _ _ _ _ ↦ Quinary.gonality_bound (K := L) N hN h5
  · intro C c _ _ _ i _ hi d hd H
    exact hd.not_ge (Quinary.threshold N hN h5 c i hi d H)

/-- The density theorem at five, including odd levels by descent from twice the level. -/
theorem theorem13a_at_five (N : ℕ) (hN : 4 ≤ N) (h5 : ¬5 ∣ N) :
    SporadicLifts.DensityBound (curve N hN ↘ Spec (.of ℚ)) (primitiveCount N) 216 := by
  have h5' : ¬5 ∣ N*2 := fun h ↦ (Nat.prime_five.dvd_mul.mp h).elim h5 (by decide)
  have H := quinaryDensityEven (N*2) (by omega) (dvd_mul_left 2 N) h5'
  simpa only [one_mul] using density_descends_primitiveCount hN (by decide : 0 < 2)
    1 216 (by simpa only [one_mul] using H)

/-- At two the special-fibre count and gonality supply the estimate on a good model. -/
theorem theorem13a_at_two_of_goodModel (N : ℕ) [NeZero N] (hN : 4 ≤ N) (h2 : ¬2 ∣ N)
    [SmoothOfRelativeDimension 1 (GoodPrime.modelStructure 2 N h2)]
    [GeometricallyIntegral (GoodPrime.modelStructure 2 N h2)] :
    SporadicLifts.DensityBound (curve N hN ↘ Spec (.of ℚ)) (primitiveCount N) 216 := by
  have := (GoodPrime.model_proper_flat 2 N h2 hN).1
  apply GoodPrime.density_of_special_estimates (k := BinaryFour) N 2 h2 hN
    (primitiveCount N) 216
  · intro d hd K _ g
    apply GoodPrime.degree_lt_gonality_of_special_bound 2 N h2 hN 120 d (by omega) _ g
    intro L _ _ _ _
    have H := jordanTotient_div_120_le_gonality_char_two (K := L) hN
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2)
    rw [← primitiveCount_eq_jordanTotient (n := N) (by omega)] at H
    push_cast at H
    exact_mod_cast (show (primitiveCount N : ℚ) ≤ 120 * gonality L (geometricCurve N L).functionField by linarith)
  · intro C c _ _ _ i _ hi d hd H
    classical
    obtain ⟨A,m,hA,D,hV,σ,hσ,j,hj,hOver⟩ := H
    let : Fintype σ := Fintype.ofFinite _
    exact hd.not_ge (binary_density_threshold_of_varying_divisorFamily N hN h2 c i hi m d A D hV j hOver)

private theorem h37 : 4 ≤ 37 := by decide

/-- All fibres over degree-six closed points consist of sporadic points as soon
as one of three or five is available. -/
theorem theorem14_of_not_dvd_fifteen {k : ℕ} (hk : 0 < k) (h15 : ¬15 ∣ 37*k)
    (y : curve (37*k) (by omega))
    (hc : IsClosed ({forgetLevel 37 k h37 hk y} : Set (curve 37 h37)))
    (hx : (curve 37 h37 ↘ Spec (.of ℚ)).residueDegree (forgetLevel 37 k h37 hk y) = 6) :
    SporadicLifts.IsSporadic (curve (37*k) (by omega) ↘ Spec (.of ℚ)) y := by
  by_cases h3 : 3 ∣ 37*k
  · have h5 : ¬5 ∣ 37*k := fun hv ↦ h15 ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 hv)
    have H := theorem13a_at_five (37*k) (by omega) h5
    refine proposition51_of_density h37 hk 5 ?_ y hc ?_
    · intro e he
      exact H e (by norm_num at he; omega)
    · rw [hx, primitiveCount_37]
      decide
  · exact theorem14_prime_to_three hk h3 y hc hx

#print axioms theorem13a_at_five
#print axioms theorem13a_at_two_of_goodModel
#print axioms theorem14_of_not_dvd_fifteen

end
end SectionFive
