import DensityMordellLangWeightedSimplex
import DensityMordellLangWeightedJetLength
import TauCeti.Analysis.SpecialFunctions.Choose

/-! # The leading growth of weighted formal jet lengths -/

open Finset Filter Topology
open scoped ENNReal Nat

namespace GonalityDensity

variable {σ K : Type*} [Fintype σ] [Field K]

private theorem tendsto_natFloor_mul_sub_div (θ : ℝ) (hθ : 0 < θ) (c : ℕ) :
    Tendsto (fun n : ℕ ↦ (↑(⌊θ * (n : ℝ)⌋₊ - c) : ℝ) / n) atTop (𝓝 θ) := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha := (tendsto_nat_floor_mul_div_atTop hθ.le).comp hcast
  have hb := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hcast
  have hc : ∀ᶠ n : ℕ in atTop, c ≤ ⌊θ * (n : ℝ)⌋₊ :=
    (tendsto_nat_floor_mul_atTop θ hθ).eventually_ge_atTop c
  have h := ha.sub (hb.const_mul (c : ℝ))
  apply (show Tendsto _ atTop (𝓝 θ) by simpa only [mul_zero, sub_zero] using h).congr'
  filter_upwards [hc] with n hn
  simp only [Function.comp_apply, Nat.cast_sub hn, div_eq_mul_inv, sub_mul]

private theorem tendsto_natFloor_mul_add_div (θ : ℝ) (hθ : 0 ≤ θ) (c : ℕ) :
    Tendsto (fun n : ℕ ↦ (↑(⌊θ * (n : ℝ)⌋₊ + c) : ℝ) / n) atTop (𝓝 θ) := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha := (tendsto_nat_floor_mul_div_atTop hθ).comp hcast
  have hb := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hcast
  simpa only [Function.comp_apply, Nat.cast_add, div_eq_mul_inv, add_mul, mul_zero, add_zero] using
    ha.add (hb.const_mul (c : ℝ))

/-- The exact leading growth of the number of monomials below a dilated
weighted index threshold. -/
theorem tendsto_natCard_lowWeightExponent_div_pow (r : σ → ℕ) (hr : ∀ i, 0 < r i)
    (θ : ℝ) (hθ : 0 < θ) :
    Tendsto
      (fun n : ℕ ↦ (Nat.card (LowWeightExponent (fun i ↦ (r i : ℝ≥0∞)⁻¹)
        (ENNReal.ofReal (θ * (n : ℝ)))) : ℝ) / (n : ℝ) ^ Fintype.card σ)
      atTop
      (𝓝 (θ ^ Fintype.card σ / (Fintype.card σ)! * (∏ i, (r i : ℝ)))) := by
  classical
  let d := Fintype.card σ
  let a (n : ℕ) := ⌊θ * (n : ℝ)⌋₊
  let lo (n : ℕ) := a n - 1
  let hi (n : ℕ) := a n + (d + 1)
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
  have hlo := TauCeti.tendsto_choose_div_pow_of_tendsto_div
    (tendsto_natFloor_mul_sub_div θ hθ 1) hinv d
  have hhi := TauCeti.tendsto_choose_div_pow_of_tendsto_div
    (tendsto_natFloor_mul_add_div θ hθ.le (d + 1)) hinv d
  let R : ℝ := ∏ i, (r i : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo.mul_const R) (hhi.mul_const R) ?_ ?_
  · have ha : ∀ᶠ n : ℕ in atTop, d + 1 ≤ a n :=
      (tendsto_nat_floor_mul_atTop θ hθ).eventually_ge_atTop _
    filter_upwards [ha] with n han
    let m := a n - (d + 1)
    let T := ENNReal.ofReal (θ * (n : ℝ))
    have hm : m + d = lo n := by dsimp [m, lo]; omega
    have hma : m + d + 1 = a n := by omega
    have hThreshold : ((m + d + 1 : ℕ) : ℝ≥0∞) ≤ T := by
      rw [hma, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))
    have HT : Finite (LowWeightExponent (fun i ↦ (r i : ℝ≥0∞)⁻¹) T) :=
      finite_lowWeightExponent_reciprocal r hr ENNReal.ofReal_ne_top
    have hmono : Nat.card (LowWeightExponent (fun i ↦ (r i : ℝ≥0∞)⁻¹)
        ((m + d + 1 : ℕ) : ℝ≥0∞)) ≤ Nat.card (LowWeightExponent (fun i ↦ (r i : ℝ≥0∞)⁻¹) T) :=
      Nat.card_le_card_of_injective
        (fun x ↦ (⟨x.val, x.2.trans_le hThreshold⟩ : LowWeightExponent (fun i ↦ (r i : ℝ≥0∞)⁻¹) T))
        (fun _ _ h ↦ Subtype.ext (congrArg
          (fun z : LowWeightExponent (fun i ↦ (r i : ℝ≥0∞)⁻¹) T ↦ z.val) h))
    have hcount := (weightedSimplex_natCard_lower r hr m).trans hmono
    rw [hm] at hcount
    have hReal : ((lo n).choose d : ℝ) * R ≤
        (Nat.card (LowWeightExponent (fun i ↦ (r i : ℝ≥0∞)⁻¹) T) : ℝ) := by
      simpa [R, Nat.cast_mul, Nat.cast_prod] using (Nat.cast_le.mpr hcount : (_ : ℝ) ≤ _)
    simpa only [div_mul_eq_mul_div] using
      div_le_div_of_nonneg_right hReal (by positivity : 0 ≤ (n : ℝ) ^ d)
  · filter_upwards with n
    let T := ENNReal.ofReal (θ * (n : ℝ))
    have hThreshold : T ≤ ((a n + 1 : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one]
      exact ENNReal.ofReal_le_ofReal (Nat.lt_floor_add_one _).le
    have hcount := weightedSimplex_natCard_upper r hr (a n + 1) hThreshold
    have htop : a n + 1 + d = hi n := by dsimp [hi]; omega
    change _ ≤ _
    rw [htop] at hcount
    have hReal : (Nat.card (LowWeightExponent (fun i ↦ (r i : ℝ≥0∞)⁻¹) T) : ℝ) ≤
        ((hi n).choose d : ℝ) * R := by
      simpa [R, Nat.cast_mul, Nat.cast_prod] using (Nat.cast_le.mpr hcount : (_ : ℝ) ≤ _)
    simpa only [div_mul_eq_mul_div] using
      div_le_div_of_nonneg_right hReal (by positivity : 0 ≤ (n : ℝ) ^ d)

/-- If an ideal vanishes to weighted order at least θ, the leading normalized
length of its powers is at least the formal jet constant. -/
theorem weightedJet_normalizedLength_lower
    (r : σ → ℕ) (hr : ∀ i, 0 < r i) (θ : ℝ) (hθ : 0 < θ)
    {I : Ideal (MvPowerSeries σ K)}
    (hI : I ≤ weightedJetIdeal (fun i ↦ (r i : ℝ≥0∞)⁻¹) (ENNReal.ofReal θ))
    (hfinite : ∀ n : ℕ, Module.length (MvPowerSeries σ K) (MvPowerSeries σ K ⧸ I ^ n) ≠ ⊤)
    {c : ℝ} (hc : Tendsto (fun n : ℕ ↦
      ((Module.length (MvPowerSeries σ K) (MvPowerSeries σ K ⧸ I ^ n)).toNat : ℝ) /
        (n : ℝ) ^ Fintype.card σ) atTop (𝓝 c)) :
    θ ^ Fintype.card σ / (Fintype.card σ)! * (∏ i, (r i : ℝ)) ≤ c := by
  apply le_of_tendsto_of_tendsto (tendsto_natCard_lowWeightExponent_div_pow r hr θ hθ) hc
  apply Eventually.of_forall
  intro n
  let w : σ → ℝ≥0∞ := fun i ↦ (r i : ℝ≥0∞)⁻¹
  dsimp only
  have he : n • ENNReal.ofReal θ = ENNReal.ofReal (θ * (n : ℝ)) := by
    rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul, mul_comm]
  rw [← he]
  have ht : (n • ENNReal.ofReal θ) ≠ ⊤ := by rw [he]; exact ENNReal.ofReal_ne_top
  have := finite_lowWeightExponent_reciprocal r hr ht
  let := Fintype.ofFinite (LowWeightExponent w (n • ENNReal.ofReal θ))
  have hle := ENat.toNat_le_toNat (card_lowWeightExponent_le_length_pow_quotient w hI n) (hfinite n)
  rw [ENat.toNat_natCast, ← Nat.card_eq_fintype_card] at hle
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)

end GonalityDensity

#print axioms GonalityDensity.tendsto_natCard_lowWeightExponent_div_pow
#print axioms GonalityDensity.weightedJet_normalizedLength_lower
