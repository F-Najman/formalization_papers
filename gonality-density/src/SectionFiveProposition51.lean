import Theorem13a
import SectionFiveGeneralDegree

/-! # Sporadic lifts from arbitrary fine level over ℚ -/

open AlgebraicGeometry CategoryTheory CongruenceSubgroup TheoremTwelve

namespace SectionFive

/-- Proposition 5.1. A closed point of X₁(M) below the density threshold
at ℓ has only sporadic lifts to X₁(Mk), for every k ≥ 1 with ℓ ∤ Mk. -/
theorem proposition51 {M ℓ : ℕ} (hM : 5 ≤ M) (hℓ : ℓ.Prime)
    (x : curve M (by omega)) (hx : IsClosed ({x} : Set _))
    (hdeg : ((curve M (by omega) ↘ Spec (.of ℚ)).residueDegree x : ℚ) <
      ((ℓ : ℚ) - 1) * Theorem12.modularIndex (Gamma1 M) / (12 * ((ℓ : ℚ) + 1)^2))
    {k : ℕ} (hk : 0 < k) (hgood : ¬ ℓ ∣ M*k)
    (y : curve (M*k) (by nlinarith)) (hy : forgetLevel M k (by omega) hk y = x) :
    SporadicLifts.IsSporadic (curve (M*k) (by nlinarith) ↘ Spec (.of ℚ)) y := by
  let : Fact ℓ.Prime := ⟨hℓ⟩
  let : NeZero (M*k) := ⟨Nat.mul_ne_zero (by omega) hk.ne'⟩
  apply proposition51_of_density (by omega) hk ℓ
    (Theorem13.densityBound_all_primes (M*k) ℓ (by nlinarith) hgood) y
  · rwa [hy]
  · rw [hy]
    rw [← gammaOneJordanIndex_eq_modularIndex M (by omega), gammaOneJordanIndex,
      ← primitiveCount_eq_jordanTotient (n := M) (by omega), Int.cast_natCast] at hdeg
    have h := (lt_div_iff₀ (by positivity)).mp hdeg
    have hQ : (24 * ((ℓ : ℚ) + 1)^2) * (curve M (by omega) ↘ Spec (.of ℚ)).residueDegree x <
        ((ℓ : ℚ) - 1) * primitiveCount M := by
      linarith only [h]
    rw [← Nat.cast_one, ← Nat.cast_sub hℓ.one_le] at hQ
    exact_mod_cast hQ

#print axioms proposition51

end SectionFive
