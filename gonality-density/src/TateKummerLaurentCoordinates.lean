import TateClosedSubringCoordinates
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# Integral power series inside the Laurent series field of their coefficient fraction field
-/

open scoped PowerSeries LaurentSeries NNReal WithZero
open PowerSeries TauCeti

namespace NajmanSupersingular.YOneModel

noncomputable section

variable {R F : Type*} [CommRing R] [Field F]

/-- The actual inclusion of coefficientwise power series into a Laurent series field. -/
def tatePowerSeriesLaurentRingHom (f : R →+* F) : R⟦X⟧ →+* F⸨X⸩ :=
  (algebraMap F⟦X⟧ F⸨X⸩).comp (PowerSeries.map f)

@[simp] theorem tatePowerSeriesLaurentRingHom_apply (f : R →+* F) (w : R⟦X⟧) :
    tatePowerSeriesLaurentRingHom f w = ((PowerSeries.map f w : F⟦X⟧) : F⸨X⸩) := rfl

private theorem mem_range_tatePowerSeriesLaurentRingHom (f : R →+* F) (x : F⸨X⸩) :
    x ∈ Set.range (tatePowerSeriesLaurentRingHom f) ↔
      ∀ d : ℤ, x.coeff d ∈ (if d < 0 then ({0} : Set F) else Set.range f) := by
  constructor
  · rintro ⟨w, rfl⟩ d
    rw [tatePowerSeriesLaurentRingHom_apply, PowerSeries.coeff_coe]
    by_cases h : d < 0
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right h, coeff_map]
      exact Set.mem_range_self _
  · intro h
    have hx (n : ℕ) : ∃ a : R, f a = x.coeff n := by
      have hn : ¬ (n : ℤ) < 0 := Int.natCast_nonneg _ |>.not_gt
      exact Set.mem_range.mp (by simpa only [ite_eq_right hn] using h (n : ℤ))
    choose a ha using hx
    refine ⟨PowerSeries.mk a, ?_⟩
    apply HahnSeries.ext
    funext d
    rw [tatePowerSeriesLaurentRingHom_apply, PowerSeries.coeff_coe]
    by_cases hd : d < 0
    · have hz : x.coeff d = 0 := by simpa [hd] using h d
      simp [hd, hz]
    · rw [ite_eq_right hd, coeff_map, coeff_mk, ha, Int.natAbs_of_nonneg (le_of_not_gt hd)]

/-- The image of (R[[t]]) in the Laurent series field is closed for its (t)-adic topology.
There is no finiteness assumption on the residue field. -/
theorem isClosed_range_tatePowerSeriesLaurentRingHom (f : R →+* F) :
    IsClosed (Set.range (tatePowerSeriesLaurentRingHom f)) := by
  let : UniformSpace F := ⊥
  let S (d : ℤ) := if d < 0 then ({0} : Set F) else Set.range f
  have h : Set.range (tatePowerSeriesLaurentRingHom f) =
      ⋂ d : ℤ, (fun x : F⸨X⸩ ↦ x.coeff d) ⁻¹' S d := by
    ext x
    simpa only [Set.mem_iInter, Set.mem_preimage, S] using
      mem_range_tatePowerSeriesLaurentRingHom f x
  rw [h]
  exact isClosed_iInter fun d ↦ (isClosed_discrete (S d)).preimage
    (LaurentSeries.uniformContinuous_coeff d).continuous

/-- The t-adic absolute value with ‖t‖ = 1/2 is defined even when the
coefficient field is infinite. -/
local instance tateLaurentRankOne :
    (Valued.v : Valuation F⸨X⸩ ℤᵐ⁰).RankOne where
  hom' := (WithZeroMulInt.toNNReal (show (2 : ℝ≥0) ≠ 0 by norm_num)).comp
    MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := (WithZeroMulInt.toNNReal_strictMono (show (1 : ℝ≥0) < 2 by norm_num)).comp
    MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := by
    have h : Valued.v ((PowerSeries.X : F⟦X⟧) : F⸨X⸩) = WithZero.exp (-1 : ℤ) := by
      simpa using LaurentSeries.valuation_X_pow F 1
    exact ⟨_, by rw [h]; exact WithZero.exp_ne_zero, by rw [h]; simp⟩

/-- The complete Laurent-series field with the norm agreeing with its valued-field uniformity. -/
abbrev tateLaurentNormedField (F : Type*) [Field F] : NormedField F⸨X⸩ :=
  Valued.toNormedField _ ℤᵐ⁰

local instance : NormedField F⸨X⸩ := tateLaurentNormedField F

theorem norm_tateLaurent_X : ‖((PowerSeries.X : F⟦X⟧) : F⸨X⸩)‖ = (2 : ℝ)⁻¹ := by
  have hv : Valued.v ((PowerSeries.X : F⟦X⟧) : F⸨X⸩) = WithZero.exp (-1 : ℤ) := by
    simpa using LaurentSeries.valuation_X_pow F 1
  rw [Valued.toNormedField.norm_def]
  change (((WithZeroMulInt.toNNReal (show (2 : ℝ≥0) ≠ 0 by norm_num))
    (MonoidWithZeroHom.ValueGroup₀.embedding ((Valued.v : Valuation F⸨X⸩ ℤᵐ⁰).restrict
      ((PowerSeries.X : F⟦X⟧) : F⸨X⸩))) : ℝ≥0) : ℝ) = _
  rw [Valuation.embedding_restrict, hv,
    WithZeroMulInt.toNNReal_neg_apply (by norm_num : (2 : ℝ≥0) ≠ 0)
      WithZero.exp_ne_zero, WithZero.log_exp, zpow_neg_one]
  simp

/-- The formal variable as a unit of the Tate Laurent series field. -/
def tateLaurentUniformizer (F : Type*) [Field F] : F⸨X⸩ˣ :=
  Units.mk0 ((PowerSeries.X : F⟦X⟧) : F⸨X⸩) (by
    rw [← norm_ne_zero_iff, norm_tateLaurent_X]
    norm_num)

/-- The actual multiplicative Tate parameters have power-series coordinates at a tame Kummer
root of the period, including at a nontrivial parameter lying entirely in the coefficients. -/
theorem tateLaurentKummer_coordinates_mem (f : R →+* F) {N a : ℕ}
    (ha : a < N) (ζ : Rˣ) (hζ : (ζ : R) ^ N = 1)
    (hcentral : a = 0 → IsUnit (1 - (ζ : R))) :
    let t := tateLaurentUniformizer F
    let j := tatePowerSeriesLaurentRingHom f
    let c := Units.map (j.comp PowerSeries.C).toMonoidHom ζ
    let u := c * t ^ a
    tateUniformizationX (t ^ N) u ∈ Set.range j ∧
      tateUniformizationY (t ^ N) u ∈ Set.range j := by
  let t := tateLaurentUniformizer F
  let j := tatePowerSeriesLaurentRingHom f
  let g := j.comp (PowerSeries.C : R →+* R⟦X⟧)
  let c := Units.map g.toMonoidHom ζ
  let q := t ^ N
  let u := c * t ^ a
  let v := t ^ (N - a) * c⁻¹
  let S := j.range
  have hS : IsClosed (S : Set F⸨X⸩) := isClosed_range_tatePowerSeriesLaurentRingHom f
  have ht : (t : F⸨X⸩) ∈ S := by
    refine ⟨PowerSeries.X, ?_⟩
    simp [j, tateLaurentUniformizer, t]
  have hn : ‖(t : F⸨X⸩)‖ < 1 := by
    change ‖((PowerSeries.X : F⟦X⟧) : F⸨X⸩)‖ < 1
    rw [norm_tateLaurent_X]
    norm_num
  have hc : (c : F⸨X⸩) ∈ S := ⟨PowerSeries.C (ζ : R), rfl⟩
  have hc' : (↑c⁻¹ : F⸨X⸩) ∈ S := by
    refine ⟨PowerSeries.C (↑ζ⁻¹ : R), ?_⟩
    change ((Units.map g.toMonoidHom (ζ⁻¹) : F⸨X⸩ˣ) : F⸨X⸩) = (↑c⁻¹ : F⸨X⸩)
    rw [map_inv]
  have hnc : ‖(c : F⸨X⸩)‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (Nat.ne_zero_of_lt ha)).mp
    rw [← norm_pow, one_pow]
    change ‖(g (ζ : R)) ^ N‖ = 1
    rw [← map_pow, hζ, map_one, norm_one]
  have hU : (u : F⸨X⸩) ∈ S := S.mul_mem hc (S.pow_mem ht a)
  have hNu : ‖(u : F⸨X⸩)‖ = ‖(t : F⸨X⸩)‖ ^ a := by
    change ‖(c : F⸨X⸩) * (t : F⸨X⸩) ^ a‖ = _
    rw [norm_mul, norm_pow, hnc, one_mul]
  have hv_eq : (q : F⸨X⸩) * (u : F⸨X⸩)⁻¹ = (v : F⸨X⸩) := by
    have hvu : v * u = q := by
      calc
        v * u = (t ^ (N - a) * t ^ a) * (c⁻¹ * c) := by
          dsimp [v, u]
          ac_rfl
        _ = q := by simp [← pow_add, Nat.sub_add_cancel ha.le, q]
    have hvu' := congrArg (fun w : F⸨X⸩ˣ ↦ (w : F⸨X⸩)) hvu
    change (v : F⸨X⸩) * (u : F⸨X⸩) = (q : F⸨X⸩) at hvu'
    rw [← hvu', mul_assoc, mul_inv_cancel₀ u.ne_zero, mul_one]
  have hqNorm : ‖(q : F⸨X⸩)‖ < 1 := by
    change ‖(t : F⸨X⸩) ^ N‖ < 1
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hn (Nat.ne_zero_of_lt ha)
  have hvNorm : ‖(v : F⸨X⸩)‖ < 1 := by
    change ‖(t : F⸨X⸩) ^ (N - a) * (↑c⁻¹ : F⸨X⸩)‖ < 1
    rw [norm_mul, norm_pow, Units.val_inv_eq_inv_val, norm_inv, hnc, inv_one, mul_one]
    exact pow_lt_one₀ (norm_nonneg _) hn (Nat.sub_ne_zero_of_lt ha)
  have hi : (1 - (u : F⸨X⸩))⁻¹ ∈ S := by
    by_cases az : a = 0
    · obtain ⟨w, hw⟩ := hcentral az
      have he : g (w : R) = 1 - (u : F⸨X⸩) := by
        rw [hw, map_sub, map_one]
        simp [u, az, c]
      refine ⟨PowerSeries.C (↑w⁻¹ : R), ?_⟩
      change g (↑w⁻¹ : R) = _
      rw [← he]
      change ((Units.map g.toMonoidHom (w⁻¹) : F⸨X⸩ˣ) : F⸨X⸩) =
        ((Units.map g.toMonoidHom w : F⸨X⸩ˣ) : F⸨X⸩)⁻¹
      rw [map_inv, Units.val_inv_eq_inv_val]
    · have hs : ‖(u : F⸨X⸩)‖ < 1 := by
        rw [hNu]
        exact pow_lt_one₀ (norm_nonneg _) hn az
      rw [← tsum_geometric_of_norm_lt_one hs]
      exact tsum_mem (s := S.toAddSubmonoid) hS (fun n ↦ S.pow_mem hU n)
  have hNu₁ : ‖(u : F⸨X⸩)‖ ≤ 1 := by
    rw [hNu]
    exact pow_le_one₀ (norm_nonneg _) hn.le
  have hv_mem : (q : F⸨X⸩) * (u : F⸨X⸩)⁻¹ ∈ S := by
    rw [hv_eq]
    exact S.mul_mem (S.pow_mem ht (N - a)) hc'
  have hv_norm : ‖(q : F⸨X⸩) * (u : F⸨X⸩)⁻¹‖ < 1 := by
    rwa [hv_eq]
  exact tateUniformization_coordinates_mem_closedSubring S hS q u hqNorm
    (S.pow_mem ht N) hU hNu₁ hv_mem hv_norm hi

#print axioms isClosed_range_tatePowerSeriesLaurentRingHom
#print axioms norm_tateLaurent_X
#print axioms tateLaurentKummer_coordinates_mem

end
end NajmanSupersingular.YOneModel
