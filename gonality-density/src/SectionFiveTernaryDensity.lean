import SectionFiveTernarySection
import SectionFiveTernaryAgreement
import SectionFiveTernaryArithmetic
import SectionFiveTernaryGonality
import SectionFiveDensityDescent

/-! # Theorem 1.3(a) at three and Theorem 1.4 at every level prime to three -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry GonalitySpecialization NajmanSupersingular.YOneModel
namespace SectionFive
noncomputable section

private theorem density_at_three_even (N : ℕ) (hN : 4 ≤ N) (he : 2 ∣ N) (h3 : ¬3 ∣ N) :
    SporadicLifts.DensityBound (curve N hN ↘ Spec (.of ℚ)) (primitiveCount N) 192 := by
  let : NeZero N := ⟨by omega⟩
  apply (Ternary.densityBound_curve_iff N h3 hN he _ _).mpr
  intro d hd
  by_contra hInf
  let p := Ternary.modelStructure N h3
  obtain ⟨hs,hp,hi⟩ := Ternary.model_good N h3 hN he
  let j := Ternary.modelJMap N h3
  have : IsFinite j := Ternary.modelJMap_isFinite N h3 hN
  obtain ⟨σ,hσ⟩ := Ternary.exists_model_section N h3 hN he
  have h := hasVaryingTernaryDivisorFamily_of_infinite p j (Ternary.modelJMap_comp N h3)
    σ hσ d (fun g ↦ Ternary.degree_lt_gonality_of_fieldPoint N h3 hN he d (by omega) g) hInf
  exact not_hasVaryingModularTernaryDivisorFamily_of_below_threshold N hN he h3 d hd h

/-- The arithmetic density estimate at three for the smooth proper rational modular curve.
Equivalently, every degree strictly below J₂(N)/192 occurs only finitely often. -/
theorem theorem13a_at_three (N : ℕ) (hN : 4 ≤ N) (h3 : ¬3 ∣ N) :
    SporadicLifts.DensityBound (curve N hN ↘ Spec (.of ℚ)) (primitiveCount N) 192 :=
  density_at_three_of_even_levels density_at_three_even N hN h3

private theorem four_le_37 : 4 ≤ 37 := by decide

/-- At every multiple of 37 prime to three, all lifts of every degree-six closed point
of X₁(37) are sporadic. -/
theorem theorem14_prime_to_three {k : ℕ} (hk : 0 < k) (h3 : ¬ 3 ∣ 37*k)
    (y : curve (37*k) (by omega))
    (hc : IsClosed ({forgetLevel 37 k four_le_37 hk y} : Set (curve 37 four_le_37)))
    (hx : (curve 37 four_le_37 ↘ Spec (.of ℚ)).residueDegree
      (forgetLevel 37 k four_le_37 hk y) = 6) :
    SporadicLifts.IsSporadic (curve (37*k) (by omega) ↘ Spec (.of ℚ)) y :=
  theorem14_of_ternary_density hk (theorem13a_at_three _ (by omega) h3) y hc hx

end
end SectionFive

#print axioms SectionFive.theorem13a_at_three
#print axioms SectionFive.theorem14_prime_to_three
