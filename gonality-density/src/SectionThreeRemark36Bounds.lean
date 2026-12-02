import SectionThreeRemark36
import Remark36Upper
import Remark36UnitGonality

/-! # The two asymptotic bounds of Remark 3.6 over the rational numbers -/

open Filter TauCeti X1191 X1191.PrimeProduct
open scoped Topology

namespace TheoremTwelve
open VanHoeijSmith

/-- At every prime p ≥ 17 the admissible product with exponents −1,1,1,−1
at the labels 1,4,7,8 gives a rational function on X₁(p) of bounded degree. -/
theorem remark36_upper_at_prime {p : ℕ} (hp : p.Prime) (h17 : 17 ≤ p) :
    (gammaOnePrimeRationalGonality p hp : ℝ) ≤ degreeSum p := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (4 ≤ p) := ⟨by omega⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have ha : Admissible p exponents 0 := by
    constructor
    · simpa only [mul_zero] using exponents_sum h17
    · rw [exponents_weighted_sum h17]
      exact dvd_zero _
  have h := Remark36UnitGonality.gonality_le_degreeValue (p := p) (by omega)
    exponents 0 ha (exponents_ne_zero h17)
  have heq : gammaOnePrimeRationalGonality p hp = gonality ℚ (PrimeModuli.K p) :=
    gammaOnePrimeRationalGonality_eq_fineOpen p hp (by omega)
  rw [heq, degreeSum_eq_label_sum hp.pos]
  apply h.trans_eq
  simp only [PrimeSiegelDegree.degreeValue, Int.cast_zero, max_self, nsmul_zero, add_zero]
  exact Finset.sum_congr rfl fun c _ ↦ congrArg (fun z : ℝ ↦ max z 0) (wideBernoulli_eq h17 c)

/-- The same explicit function gives the nearest-integer upper bound at these prime levels. -/
theorem remark36_rounded_upper {p : ℕ} (hp : p.Prime) (h17 : 17 ≤ p) :
    (gammaOnePrimeRationalGonality p hp : ℝ) ≤ (round ((11 : ℝ)*p^2/840) : ℝ) := by
  have hc : p.Coprime 420 := by
    rw [show 420 = 4*3*5*7 by decide]
    simp only [hp.coprime_iff_not_dvd, hp.dvd_mul, not_or]
    exact ⟨⟨⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
      Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩,
      Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩,
      Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩
  simpa only [degreeSum_eq_round hp.pos hc] using remark36_upper_at_prime hp h17

/-- The lower and upper limiting ratios use the same prime filter and the same
rational gonality. Both limits are taken in ℝ. -/
theorem remark36 :
    (1 / 120 : ℝ) ≤ liminf gammaOnePrimeRationalRatio primeLevelAtTop ∧
    liminf gammaOnePrimeRationalRatio primeLevelAtTop ≤ limsup gammaOnePrimeRationalRatio primeLevelAtTop ∧
    limsup gammaOnePrimeRationalRatio primeLevelAtTop ≤ (11 / 840 : ℝ) := by
  let := primeLevelAtTop_neBot
  have htop : Tendsto (Subtype.val : {p : ℕ // p.Prime} → ℕ) primeLevelAtTop atTop := tendsto_comap
  have hupper : ∀ᶠ p in primeLevelAtTop,
      (gammaOnePrimeRationalGonality p.val p.property : ℝ) ≤ degreeSum p.val := by
    filter_upwards [htop.eventually (eventually_ge_atTop 17)] with p hp using
      remark36_upper_at_prime p.property hp
  have hlower : ∀ᶠ p in primeLevelAtTop, (1/120 : ℝ) ≤ gammaOnePrimeRationalRatio p := by
    filter_upwards [htop.eventually (eventually_ge_atTop 5)] with p hp using
      gammaOnePrimeRationalRatio_lower hp
  have hbounded : primeLevelAtTop.IsBoundedUnder (· ≤ ·) gammaOnePrimeRationalRatio := by
    refine ⟨1, eventually_map.mpr ?_⟩
    have hc := (tendsto_degreeSum_div.comp htop).eventually_lt_const (by norm_num : (11/840 : ℝ) < 1)
    filter_upwards [hupper, hc] with p hp hnear
    have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
    exact (div_le_div_of_nonneg_right hp (by nlinarith : 0 ≤ (p.val : ℝ)^2-1)).trans hnear.le
  exact ⟨le_liminf_of_le hbounded.isCoboundedUnder_flip hlower,
    liminf_le_limsup hbounded ⟨_, eventually_map.mpr hlower⟩,
    limsup_of_eventually_le_degreeSum _ hupper⟩

/-- The two earlier numerical lower bounds compared in the remark. -/
theorem remark36_comparison_constants :
    (325 / 2^16 : ℚ) < 1 / 192 ∧ (1 / 192 : ℚ) < 1 / 120 := by norm_num

#print axioms remark36_rounded_upper
#print axioms remark36_upper_at_prime
#print axioms remark36

end TheoremTwelve
