import IgusaPrimeRatioInterior
import IgusaPrimeRatioPositive
import IgusaPrimeRatioMatrices
import IgusaPrimeCuspLabelsDegree
import IgusaNormalizedTateBranch

/-! # A strict gonality bound for every prime-level component -/
open AlgebraicGeometry CategoryTheory TauCeti IgusaTameCuspInertia IgusaTameCusp IgusaTameGenus
open IgusaGonality IgusaMarkedTower IgusaPrimeCuspLabels IgusaPrimeRatioMatrices IgusaPrimeRatio
open scoped MatrixGroups
namespace IgusaAllTame
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N] [Fact p.Prime] [CharP K p]
local instance : Field (CuspLevel K N) := levelField K N
local instance : Algebra K (CuspLevel K N) := levelConstantAlgebra K N
local instance : NormedField (CuspLevel K N) := levelNormedField K N

/-- The ratio of marked x-coordinate differences has a genuine pole, is regular
over finite j, and its total pole degree is strictly below DΓ(N)/24. -/
theorem tame_strict_upper_prime (T : Mark K p N) (hp : N.Prime) (hN : 7 ≤ N) :
    24 * gonality K T.base.functionField < principalIndex N := by
  classical
  let : Fact (1 < N) := ⟨by omega⟩
  have h4 : 4 ≤ N := by omega
  obtain ⟨S,ζ,hζ,hc,hgon⟩ := exists_tate_component_of_same_gonality T h4
  obtain ⟨φ,P,hφ,hord,hj,hfix⟩ := exists_normalized_tate_place S ζ hζ hc
  let hs := Theorem12.tameComponent_stable S
  let eval (g : LevelGroup p 0 N) := φ (S.tameFieldAction hs g (ratio S))
  have order (g : LevelGroup p 0 N) :
      (levelValuation K N).ord (eval g) = (cuspTranslate S P g).ord (ratio S) := by
    change (levelValuation K N).ord (φ _) = (P.map _).ord _
    rw [hord, Place.ord_map]
    rfl
  let w := poleMatrix p N
  have hw₁ : (firstColumn w).2 = 1 := rfl
  have hw₂ : (secondColumn w).2 = 0 := rfl
  have h1val : (1 : ZMod N).val = 1 := ZMod.val_one N
  have hw : 1 < ‖eval w‖ := by
    change 1 < ‖φ (S.tameFieldAction hs w (ratio S))‖
    rw [ratio_apply_tate ζ hζ S h4 hs w φ hφ]
    exact (norm_tateVectorRatio_of_zero_second ζ hζ hp hN _ _
      (by rw [hw₁]; exact one_ne_zero) (by rw [hw₁,h1val]; omega)
      hw₂ (poleMatrix_second_top_ne_zero p N)).2.2
  have hz := ratio_ne_zero S h4
  have ev_ne (g : LevelGroup p 0 N) : eval g ≠ 0 :=
    (map_ne_zero φ).mpr ((map_ne_zero _).mpr hz)
  let r := tateRadius K N
  have hr₀ := tateRadius_pos K N
  have hr₁ := tateRadius_lt_one K N
  have hnorm (g : LevelGroup p 0 N) : ‖eval g‖ = r ^ (cuspTranslate S P g).ord (ratio S) :=
    (norm_level_eq_radius_zpow_ord (ev_ne g)).trans (congrArg (r ^ ·) (order g))
  let z := Units.mk0 (ratio S) hz
  rw [← hgon]
  apply twentyFour_mul_gonality_lt S P z hj hfix (ratio_regular_of_j_regular S h4) _ _ hp hN
  · refine ⟨cuspTranslate S P w, lt_of_not_ge fun h => hw.not_ge ?_⟩
    rw [hnorm]
    exact zpow_le_one₀ hr₀ hr₁.le h
  · intro g h
    obtain ⟨hu,hv⟩ := first_top_and_second_bottom_ne_zero g h
    have H : ‖eval g‖ = 1 := by
      change ‖φ (S.tameFieldAction hs g (ratio S))‖ = 1
      rw [ratio_apply_tate ζ hζ S h4 hs g φ hφ]
      exact (norm_tateVectorRatio_of_zero_first ζ hζ hp hN _ _ h hu hv).2
    rw [hnorm] at H
    exact (zpow_le_one_iff_right_of_lt_one₀ hr₀ hr₁).mp H.le
  · intro g ha haN
    have ho : N % 2 = 1 := by obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega); omega
    have hhalf : 2 * (bottomRow g).1.val < N := by omega
    have H := norm_ratio_tate_le_of_prime_positive_first ζ hζ S h4 hp hs g φ hφ ha hhalf
    let b := cuspPoleBound N (bottomRow g).1.val (bottomRow g).2.val
    change ‖eval g‖ ≤ (r ^ b)⁻¹ at H
    rw [hnorm, ← zpow_natCast, ← zpow_neg] at H
    have B := (zpow_le_zpow_iff_right_of_lt_one₀ hr₀ hr₁).mp H
    change -(cuspTranslate S P g).ord (ratio S) ≤ (b : ℤ)
    omega

#print axioms tame_strict_upper_prime
end
end IgusaAllTame
