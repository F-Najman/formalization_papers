import DensityMordellLangPolynomialLengthLimits
import TauCeti.RingTheory.Length
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-! # Weighted lower bounds for Hilbert–Samuel multiplicity -/

namespace GonalityDensity

open Filter Topology IsLocalRing
open scoped ENNReal Nat

variable {σ K : Type*} [Fintype σ] [Field K]

private theorem weight_one_eq_cast_degree (u : σ →₀ ℕ) :
    u.weight (fun _ ↦ (1 : ℝ≥0∞)) = (u.degree : ℝ≥0∞) := by
  rw [Finsupp.weight_eq_sum, Finsupp.degree_eq_sum, Nat.cast_sum]
  simp

/-- The ordinary jet ideal is the corresponding power of the maximal ideal. -/
theorem weightedJetIdeal_one_eq_maximalIdeal_pow (m : ℕ) :
    weightedJetIdeal (K := K) (fun _ : σ ↦ 1) (m : ℝ≥0∞) =
      (maximalIdeal (MvPowerSeries σ K)) ^ m := by
  ext f
  rw [mem_weightedJetIdeal_iff, MvPowerSeries.mem_maximalIdeal_pow_iff_le_order]
  simp only [weight_one_eq_cast_degree, Nat.cast_lt]
  exact ⟨MvPowerSeries.nat_le_order, fun h u hu ↦
    MvPowerSeries.coeff_of_lt_order ((Nat.cast_lt.mpr hu).trans_le h)⟩

/-- The quotient by an ordinary jet has one composition factor per monomial
of degree below its threshold. -/
theorem length_maximalIdeal_pow_eq_natCard (m : ℕ) :
    Module.length (MvPowerSeries σ K)
      (MvPowerSeries σ K ⧸ maximalIdeal (MvPowerSeries σ K) ^ m) =
      (Nat.card (LowWeightExponent (fun _ : σ ↦ (1 : ℝ≥0∞)) (m : ℝ≥0∞)) : ℕ∞) := by
  have := finite_lowWeightExponent_reciprocal (fun _ : σ ↦ 1) (by simp)
    (t := (m : ℝ≥0∞)) (ENNReal.natCast_ne_top m)
  have hFinite : Finite (LowWeightExponent (fun _ : σ ↦ (1 : ℝ≥0∞)) (m : ℝ≥0∞)) := by
    simpa only [Nat.cast_one, inv_one] using this
  let := Fintype.ofFinite (LowWeightExponent (fun _ : σ ↦ (1 : ℝ≥0∞)) (m : ℝ≥0∞))
  rw [← weightedJetIdeal_one_eq_maximalIdeal_pow, length_weightedJetQuotient,
    Nat.card_eq_fintype_card]

/-- A primary ideal of weighted order at least `θ` has a Hilbert–Samuel
leading coefficient at least the volume of the corresponding weighted
simplex. The polynomial is for the lengths of the quotients by `I^(n+1)`. -/
theorem exists_weightedHilbertSamuelPolynomial
    (r : σ → ℕ) (hr : ∀ i, 0 < r i) (θ : ℝ) (hθ : 0 < θ)
    (I : Ideal (MvPowerSeries σ K))
    (hRad : I.radical = maximalIdeal (MvPowerSeries σ K))
    (hI : I ≤ weightedJetIdeal (fun i ↦ (r i : ℝ≥0∞)⁻¹) (ENNReal.ofReal θ)) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ Fintype.card σ ∧
      (∀ᶠ n : ℕ in atTop, P.eval (n : ℝ) =
        ((Module.length (MvPowerSeries σ K) (MvPowerSeries σ K ⧸ I ^ (n + 1))).toNat : ℝ)) ∧
      θ ^ Fintype.card σ / (Fintype.card σ)! * (∏ i, (r i : ℝ)) ≤ P.coeff (Fintype.card σ) := by
  classical
  let S := MvPowerSeries σ K
  let d := Fintype.card σ
  let m := maximalIdeal S
  have hmax : I.radical.IsMaximal := hRad ▸ maximalIdeal.isMaximal S
  have hFin : ∀ n : ℕ, Module.length S (S ⧸ I ^ n) ≠ ⊤ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact Module.length_ne_top_iff.mpr (Ideal.isFiniteLength_quotient_of_isMaximal_radical _
        (by simpa only [Ideal.radical_pow _ hn] using hmax))
  obtain ⟨Q, hQ⟩ := exists_eventually_eval_hilbertSamuelPolynomial I
    (IsNoetherian.noetherian _) (Ideal.isFiniteLength_quotient_of_isMaximal_radical _ hmax)
  let f : ℚ →+* ℝ := Rat.castHom ℝ
  let P := Q.map f
  have hP : ∀ᶠ n : ℕ in atTop, P.eval (n : ℝ) =
      ((Module.length S (S ⧸ I ^ (n + 1))).toNat : ℝ) := by
    filter_upwards [hQ] with n hn
    change (Q.map f).eval (n : ℝ) = _
    rw [← map_natCast f n, Polynomial.eval_map_apply, hn, map_natCast]
  obtain ⟨s, hs⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hRad.ge (IsNoetherian.noetherian m)
  let v := s + 1
  have hv : m ^ v ≤ I := (Ideal.pow_le_pow_right (Nat.le_succ _)).trans hs
  let T (n : ℕ) := LowWeightExponent (fun _ : σ ↦ (1 : ℝ≥0∞))
    (ENNReal.ofReal (((2 * v : ℕ) : ℝ) * (n : ℝ)))
  have hT : Tendsto (fun n : ℕ ↦ (Nat.card (T n) : ℝ) / (n : ℝ) ^ d) atTop
      (𝓝 ((((2 * v : ℕ) : ℝ) ^ d) / d !)) := by
    simpa [T, d] using tendsto_natCard_lowWeightExponent_div_pow (fun _ : σ ↦ 1)
      (by simp) (((2 * v : ℕ) : ℝ)) (by dsimp [v]; positivity)
  have hUp : ∀ᶠ n : ℕ in atTop, P.eval (n : ℝ) ≤ (Nat.card (T n) : ℝ) := by
    filter_upwards [hP, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hpow : m ^ (2 * v * n) ≤ I ^ (n + 1) := by
      calc
        _ ≤ m ^ (v * (n + 1)) := Ideal.pow_le_pow_right (by
          have hle : n + 1 ≤ 2 * n := by omega
          rw [mul_comm 2 v, mul_assoc]
          exact Nat.mul_le_mul_left _ hle)
        _ ≤ _ := by rw [pow_mul]; gcongr
    have hle := Module.length_le_of_surjective (Submodule.factor hpow)
      (Submodule.factor_surjective hpow)
    change Module.length S (S ⧸ I ^ (n + 1)) ≤
      Module.length S (S ⧸ m ^ (2 * v * n)) at hle
    rw [length_maximalIdeal_pow_eq_natCard] at hle
    have hfin := ENat.toNat_le_toNat hle (by simp)
    rw [ENat.toNat_natCast] at hfin
    rw [hn]
    unfold T
    rw [← Nat.cast_mul, ENNReal.ofReal_natCast]
    exact_mod_cast hfin
  have hlo : ∀ᶠ n : ℕ in atTop, 0 ≤ P.eval (n : ℝ) := by
    filter_upwards [hP] with n hn
    rw [hn]
    positivity
  have hd : P.natDegree ≤ d := natDegree_le_of_eventually_bounded_by_normalized P hT hlo hUp
  refine ⟨P, hd, hP, ?_⟩
  apply le_of_tendsto_of_tendsto (tendsto_natCard_lowWeightExponent_div_pow r hr θ hθ)
    (tendsto_eval_div_pow_of_natDegree_le P hd)
  filter_upwards [hP] with n hn
  let w : σ → ℝ≥0∞ := fun i ↦ (r i : ℝ≥0∞)⁻¹
  have he : n • ENNReal.ofReal θ = ENNReal.ofReal (θ * (n : ℝ)) := by
    rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul, mul_comm]
  rw [← he, hn]
  have ht : (n • ENNReal.ofReal θ) ≠ ⊤ := by rw [he]; exact ENNReal.ofReal_ne_top
  have := finite_lowWeightExponent_reciprocal r hr ht
  let := Fintype.ofFinite (LowWeightExponent w (n • ENNReal.ofReal θ))
  have hlow := card_lowWeightExponent_le_length_pow_quotient w hI n
  have hpow : I ^ (n + 1) ≤ I ^ n := Ideal.pow_le_pow_right (Nat.le_succ _)
  have hle := hlow.trans (Module.length_le_of_surjective (Submodule.factor hpow)
    (Submodule.factor_surjective hpow))
  have hle' := ENat.toNat_le_toNat hle (hFin (n + 1))
  rw [ENat.toNat_natCast, ← Nat.card_eq_fintype_card] at hle'
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle') (by positivity)

end GonalityDensity

#print axioms GonalityDensity.weightedJetIdeal_one_eq_maximalIdeal_pow
#print axioms GonalityDensity.length_maximalIdeal_pow_eq_natCard
#print axioms GonalityDensity.exists_weightedHilbertSamuelPolynomial
