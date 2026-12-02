import X1191.SiegelEulerFactors
import X1191.StrengEulerProducts
import X1191.PrimeEulerTaylor

/-! Specialization of the odd-level Euler product expansion to level 191. -/
open TauCeti
namespace X1191.SiegelEulerTaylor
noncomputable section

theorem analyticAt_half (k : ℕ) : AnalyticAt ℂ (half k) 0 :=
  PrimeEulerTaylor.analyticAt_half 95 k

theorem half_zero {k : ℕ} (hk : 0 < k) : half k 0 = 1 :=
  PrimeEulerTaylor.half_zero 95 hk

theorem factorAt_zero {k : ℕ} (hk : 0 < k) (hk' : k < 191) : factorAt k 0 = 1 :=
  PrimeEulerTaylor.factorAt_zero 95 hk hk'

theorem analyticAt_factorAt (k : ℕ) : AnalyticAt ℂ (factorAt k) 0 :=
  PrimeEulerTaylor.analyticAt_factorAt 95 k

theorem analyticAt_reduced (a : Fin 95 → ℤ) : AnalyticAt ℂ (reduced a) 0 :=
  PrimeEulerTaylor.analyticAt_reduced 95 a

@[simp] theorem reduced_zero (a : Fin 95 → ℤ) : reduced a 0 = 1 :=
  PrimeEulerTaylor.reduced_zero 95 a

theorem taylorSeries_reduced (a : Fin 95 → ℤ) :
    taylorSeries (reduced a) 0 =
      PowerSeries.map (Int.castRingHom ℂ) (StrengIntegrality.reducedProduct a) :=
  PrimeEulerTaylor.taylorSeries_reduced 95 a

#print axioms taylorSeries_reduced
end
end X1191.SiegelEulerTaylor
