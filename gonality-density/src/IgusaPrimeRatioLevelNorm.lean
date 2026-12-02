import IgusaTameCuspJValue

/-! # The norm and the normalized order on the Laurent level -/

open TauCeti
open IgusaTameCuspInertia IgusaTameCusp
open scoped LaurentSeries PowerSeries WithZero NNReal

namespace IgusaPrimeRatio

noncomputable section

set_option maxHeartbeats 600000

variable {K : Type} [Field K] {N : ℕ} [NeZero N]

abbrev BaseLaurent (K : Type) [Field K] := K⸨X⸩

local instance : NormedField (BaseLaurent K) := laurentNormedField K
local instance : Field (CuspLevel K N) := levelField K N
local instance : Algebra (BaseLaurent K) (CuspLevel K N) := levelAlgebra K N
local instance : Algebra K (CuspLevel K N) := levelConstantAlgebra K N
local instance : Module.Finite (BaseLaurent K) (CuspLevel K N) := levelFinite K N
local instance : Algebra.IsAlgebraic (BaseLaurent K) (CuspLevel K N) := levelAlgebraic K N
local instance : NontriviallyNormedField (BaseLaurent K) := laurentNontriviallyNormedField K
local instance : NormedField (CuspLevel K N) := levelNormedField K N
local instance : NormedAlgebra (BaseLaurent K) (CuspLevel K N) := levelNormedAlgebra K N
local instance : CompleteSpace (CuspLevel K N) := levelComplete K N
local instance : IsUltrametricDist (CuspLevel K N) := levelUltrametric K N

abbrev tatePeriod (K : Type) [Field K] (N : ℕ) [NeZero N] : (CuspLevel K N)ˣ :=
  Units.map (algebraMap (BaseLaurent K) (CuspLevel K N) : BaseLaurent K →* CuspLevel K N)
    (cuspPeriod K)

abbrev tateVectorUnit (ζ : rootsOfUnity N K) (v : ZMod N × ZMod N) : (CuspLevel K N)ˣ :=
  cuspRootOfUnity K N ζ ^ v.1.val * cuspPeriodRoot K N ^ v.2.val


local instance : (Valued.v : Valuation (BaseLaurent K) ℤᵐ⁰).RankOne := laurentRankOne K

/-- The positive radius of the ramified Tate period root. -/
abbrev tateRadius (K : Type) [Field K] (N : ℕ) [NeZero N] : ℝ :=
  ‖(cuspPeriodRoot K N : CuspLevel K N)‖

theorem tateRadius_pos (K : Type) [Field K] (N : ℕ) [NeZero N] : 0 < tateRadius K N :=
  norm_pos_iff.mpr (cuspPeriodRoot K N).ne_zero

theorem norm_tatePeriod (K : Type) [Field K] (N : ℕ) [NeZero N] :
    ‖(tatePeriod K N : CuspLevel K N)‖ = tateRadius K N ^ N := by
  have h : cuspPeriodRoot K N ^ N = tatePeriod K N := cuspPeriodRoot_pow K N
  rw [← h, Units.val_pow_eq_pow_val, norm_pow]

private theorem norm_tatePeriod_value (K : Type) [Field K] (N : ℕ) [NeZero N] :
    ‖(tatePeriod K N : CuspLevel K N)‖ = (2 : ℝ)⁻¹ :=
  (norm_algebraMap' (CuspLevel K N) (cuspPeriod K : BaseLaurent K)).trans
    (cuspPeriod_norm K)

theorem tateRadius_lt_one (K : Type) [Field K] (N : ℕ) [NeZero N] : tateRadius K N < 1 := by
  by_contra! h
  have H := one_le_pow₀ h (n := N)
  rw [← norm_tatePeriod, norm_tatePeriod_value] at H
  norm_num at H

private abbrev scale (K : Type) [Field K] (N : ℕ) [NeZero N] : ℝ≥0 :=
  ‖(cuspPeriodRoot K N : CuspLevel K N)‖₊⁻¹

private theorem scale_one_lt : 1 < scale K N :=
  (NNReal.coe_lt_coe.mp (by
    change (1 : ℝ) < (tateRadius K N)⁻¹
    exact (one_lt_inv₀ (tateRadius_pos K N)).mpr (tateRadius_lt_one K N)))

private theorem scale_pow : scale K N ^ N = (2 : ℝ≥0) := by
  apply NNReal.coe_injective
  change ((tateRadius K N)⁻¹) ^ N = 2
  rw [inv_pow, ← norm_tatePeriod, norm_tatePeriod_value, inv_inv]

private abbrev normFromValuation : CuspLevel K N →*₀ ℝ≥0 :=
  (WithZeroMulInt.toNNReal (scale_one_lt (K := K) (N := N)).ne_zero).comp (levelValuation K N)

private def levelAbsoluteValue : AbsoluteValue (CuspLevel K N) ℝ where
  toFun x := (normFromValuation (K := K) (N := N) x : ℝ)
  map_mul' x y := by rw [map_mul, NNReal.coe_mul]
  nonneg' _ := NNReal.coe_nonneg _
  eq_zero' x := by
    change (↑(normFromValuation (K := K) (N := N) x) : ℝ) = 0 ↔ x = 0
    rw [NNReal.coe_eq_zero]
    change WithZeroMulInt.toNNReal (scale_one_lt (K := K) (N := N)).ne_zero
      (levelValuation K N x) = 0 ↔ x = 0
    exact ⟨fun h => (levelValuation K N).zero_iff.mp
      (by_contra fun hx => WithZeroMulInt.toNNReal_ne_zero _ hx h), fun h => by simp [h]⟩
  add_le' x y := by
    let m := WithZeroMulInt.toNNReal (scale_one_lt (K := K) (N := N)).ne_zero
    let v := levelValuation K N
    have hm : Monotone m := (WithZeroMulInt.toNNReal_strictMono (scale_one_lt (K := K) (N := N))).monotone
    have h := hm (v.map_add x y)
    rw [hm.map_max] at h
    exact (NNReal.coe_le_coe.mpr h).trans (max_le
      (le_add_of_nonneg_right (NNReal.coe_nonneg _))
      (le_add_of_nonneg_left (NNReal.coe_nonneg _)))

private theorem laurent_norm_eq_valuation (x : BaseLaurent K) :
    ‖x‖ = ((WithZeroMulInt.toNNReal (show (2 : ℝ≥0) ≠ 0 by norm_num))
      ((Valued.v : Valuation (BaseLaurent K) ℤᵐ⁰) x) : ℝ) := by
  rw [Valued.toNormedField.norm_def]
  change ((WithZeroMulInt.toNNReal (show (2 : ℝ≥0) ≠ 0 by norm_num))
    (MonoidWithZeroHom.ValueGroup₀.embedding ((Valued.v : Valuation (BaseLaurent K) ℤᵐ⁰).restrict x)) : ℝ)
      = _
  rw [Valuation.embedding_restrict]

private theorem levelAbsoluteValue_extends (x : BaseLaurent K) :
    levelAbsoluteValue (K := K) (N := N) (algebraMap (BaseLaurent K) (CuspLevel K N) x) =
      ‖x‖ := by
  let v : Valuation (BaseLaurent K) ℤᵐ⁰ := Valued.v
  rw [laurent_norm_eq_valuation]
  apply congrArg NNReal.toReal
  change WithZeroMulInt.toNNReal (scale_one_lt (K := K) (N := N)).ne_zero
    (levelValuation K N (algebraMap (BaseLaurent K) (CuspLevel K N) x)) =
    WithZeroMulInt.toNNReal (show (2 : ℝ≥0) ≠ 0 by norm_num) (v x)
  have H : levelValuation K N (algebraMap (BaseLaurent K) (CuspLevel K N) x) = v x ^ N :=
    TauCeti.LaurentSeries.Level.valuation_algebraMap K ⟨N, NeZero.pos N⟩ x
  rw [H]
  by_cases hx : v x = 0
  · rw [hx, zero_pow (NeZero.ne N), map_zero, map_zero]
  · rw [WithZeroMulInt.toNNReal_neg_apply _ (pow_ne_zero N hx),
      WithZeroMulInt.toNNReal_neg_apply _ hx, WithZero.log_pow, nsmul_eq_mul,
      zpow_mul, zpow_natCast, scale_pow]

/-- At nonzero elements the spectral norm is the radius raised to the order in the
normalized Laurent valuation. -/
theorem norm_level_eq_radius_zpow_ord {x : CuspLevel K N} (hx : x ≠ 0) :
    ‖x‖ = tateRadius K N ^ (levelValuation K N).ord x := by
  have H := spectralNorm_unique_field_norm_ext (levelAbsoluteValue_extends (K := K) (N := N)) x
  rw [NormedAlgebra.norm_eq_spectralNorm (BaseLaurent K), ← H]
  change ((WithZeroMulInt.toNNReal (scale_one_lt (K := K) (N := N)).ne_zero)
    (levelValuation K N x) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ ((levelValuation K N).ne_zero_iff.mpr hx),
    NNReal.coe_zpow, Valuation.ord_def, zpow_neg]
  change ((tateRadius K N)⁻¹) ^ _ = _
  rw [inv_zpow]

private theorem algebraMap_const_eq (c : K) :
    algebraMap K (CuspLevel K N) c =
      algebraMap (BaseLaurent K) (CuspLevel K N) (algebraMap K (BaseLaurent K) c) := rfl

private theorem laurentValuation_const_le (c : K) :
    (Valued.v : Valuation (BaseLaurent K) ℤᵐ⁰) (algebraMap K (BaseLaurent K) c) ≤ 1 := by
  change (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰) (algebraMap K K⸨X⸩ c) ≤ 1
  rw [← WithZero.exp_zero, show (0 : ℤ) = -0 by simp,
    LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
  intro n hn
  have hne : (0 : ℤ) ≠ n := by omega
  simp only [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  exact HahnSeries.coeff_single_of_ne hne.symm

/-- Every nonzero element of the constant field has unit norm in the Laurent level. -/
theorem norm_level_const_eq_one (c : K) (hc : c ≠ 0) :
    ‖algebraMap K (CuspLevel K N) c‖ = 1 := by
  rw [algebraMap_const_eq, norm_algebraMap', laurent_norm_eq_valuation]
  let v : Valuation (BaseLaurent K) ℤᵐ⁰ := Valued.v
  have hv : v (algebraMap K (BaseLaurent K) c) = 1 := by
    refine le_antisymm (laurentValuation_const_le c) ?_
    have H := laurentValuation_const_le c⁻¹
    change v (algebraMap K (BaseLaurent K) c⁻¹) ≤ 1 at H
    rw [map_inv₀, map_inv₀] at H
    refine (inv_le_one₀ ?_).mp H
    exact (v.ne_zero_iff.mpr ((_root_.map_ne_zero (algebraMap K (BaseLaurent K))).mpr hc)).pos
  change (↑(WithZeroMulInt.toNNReal _ (v (algebraMap K (BaseLaurent K) c))) : ℝ) = 1
  rw [hv, map_one, NNReal.coe_one]

theorem norm_tateVectorUnit (ζ : rootsOfUnity N K) (v : ZMod N × ZMod N) :
    ‖(tateVectorUnit ζ v : CuspLevel K N)‖ = tateRadius K N ^ v.2.val := by
  have hζ : ‖(cuspRootOfUnity K N ζ : CuspLevel K N)‖ = 1 := by
    change ‖algebraMap (BaseLaurent K) (CuspLevel K N) (algebraMap K (BaseLaurent K)
      ((ζ : Kˣ) : K))‖ = 1
    rw [← algebraMap_const_eq]
    exact norm_level_const_eq_one ((ζ : Kˣ) : K) (ζ : Kˣ).ne_zero
  change ‖(cuspRootOfUnity K N ζ : CuspLevel K N) ^ v.1.val *
    (cuspPeriodRoot K N : CuspLevel K N) ^ v.2.val‖ = _
  rw [norm_mul, norm_pow, norm_pow, hζ, one_pow, one_mul]

#print axioms norm_level_eq_radius_zpow_ord
#print axioms norm_level_const_eq_one

end

end IgusaPrimeRatio
