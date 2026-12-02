import SectionFiveAuxiliaryDensity
import SectionFiveTwoLocalModel
import TatePuncturedAllCharacteristics

/-! # The binary density estimate and all admissible levels of Theorem 1.4 -/

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry NajmanSupersingular.YOneModel
namespace SectionFive
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem density_at_two_three_dvd (N : ℕ) (hN : 4 ≤ N) (h3 : 3 ∣ N) (h2 : ¬2 ∣ N) :
    SporadicLifts.DensityBound (curve N hN ↘ Spec (.of ℚ)) (primitiveCount N) 216 := by
  let : NeZero N := ⟨by omega⟩
  have cmp := hasPuncturedSignComparison N
  obtain ⟨hs,_,hi⟩ := GoodPrime.model_good_two_of_signComparison N hN h3 h2 cmp
  exact theorem13a_at_two_of_goodModel N hN h2

/-- All degrees strictly below J₂(N)/216 occur only finitely often on X₁(N) over ℚ
at any odd level. Descent along X₁(3N) → X₁(N) removes the divisibility by three
used in the construction of the affine j-chart. -/
theorem theorem13a_at_two (N : ℕ) (hN : 4 ≤ N) (h2 : ¬2 ∣ N) :
    SporadicLifts.DensityBound (curve N hN ↘ Spec (.of ℚ)) (primitiveCount N) 216 := by
  have h2' : ¬2 ∣ N*3 := fun h ↦ (Nat.prime_two.dvd_mul.mp h).elim h2 (by decide)
  have H := density_at_two_three_dvd (N*3) (by omega) (dvd_mul_left 3 N) h2'
  simpa only [one_mul] using density_descends_primitiveCount hN (by decide : 0 < 3)
    1 216 (by simpa only [one_mul] using H)

private theorem h37 : 4 ≤ 37 := by decide

/-- Theorem 1.4. Every lift of every closed degree-six point of X₁(37) is sporadic
at every level divisible by 37 and not divisible by 30. -/
theorem theorem14 {k : ℕ} (hk : 0 < k) (h30 : ¬30 ∣ 37*k)
    (x : curve 37 h37) (hc : IsClosed ({x} : Set _))
    (hx : (curve 37 h37 ↘ Spec (.of ℚ)).residueDegree x = 6)
    (y : curve (37*k) (by omega)) (hy : forgetLevel 37 k h37 hk y = x) :
    SporadicLifts.IsSporadic (curve (37*k) (by omega) ↘ Spec (.of ℚ)) y := by
  have hc' : IsClosed ({forgetLevel 37 k h37 hk y} : Set _) := hy ▸ hc
  have hx' : (curve 37 h37 ↘ Spec (.of ℚ)).residueDegree (forgetLevel 37 k h37 hk y) = 6 := hy ▸ hx
  by_cases h15 : 15 ∣ 37*k
  · have h2 : ¬2 ∣ 37*k := fun hv ↦ h30 ((by decide : Nat.Coprime 2 15).mul_dvd_of_dvd_of_dvd hv h15)
    have H := theorem13a_at_two (37*k) (by omega) h2
    refine proposition51_of_density h37 hk 2 ?_ y hc' ?_
    · simpa only [show 2-1 = 1 by decide, one_mul, show 24*(2+1)^2 = 216 by decide] using H
    · rw [hx', primitiveCount_37]
      decide
  · exact theorem14_of_not_dvd_fifteen hk h15 y hc' hx'

end
end SectionFive

#print axioms SectionFive.theorem13a_at_two
#print axioms SectionFive.theorem14
