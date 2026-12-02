import TateKummerLaurentCoordinates
import TateJLinePunctured
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Equation
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Compatibility of the analytic Tate period with formal Laurent expansion
-/

open TauCeti Filter Finset
open scoped PowerSeries LaurentSeries WithZero

attribute [local instance] NajmanSupersingular.YOneModel.tateLaurentRankOne

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (F : Type*) [Field F]

local instance : NormedField F⸨X⸩ := tateLaurentNormedField F

/-- A positive power of the uniformizer is a valid period of the analytic Tate curve. -/
theorem norm_tateLaurentUniformizer_pow_lt_one (N : ℕ) (hN : N ≠ 0) :
    ‖((tateLaurentUniformizer F ^ N : F⸨X⸩ˣ) : F⸨X⸩)‖ < 1 := by
  change ‖((((PowerSeries.X : F⟦X⟧) : F⸨X⸩)) ^ N)‖ < 1
  rw [norm_pow, norm_tateLaurent_X]
  exact pow_lt_one₀ (by norm_num) (by norm_num) hN

private theorem tateLaurentSeries_norm_le_pow (B : F⟦X⟧) (m : ℕ)
    (hb : ∀ i < m, PowerSeries.coeff i B = 0) :
    ‖(B : F⸨X⸩)‖ ≤ ‖((PowerSeries.X : F⟦X⟧) : F⸨X⸩)‖ ^ m := by
  rw [← norm_pow, Valued.toNormedField.norm_le_iff, LaurentSeries.valuation_X_pow]
  exact (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero F B).mpr hb

private theorem coeff_expand_eq_sum (f : ℤ⟦X⟧) (N : ℕ) (hN : N ≠ 0) (n d : ℕ) (hd : d < N * n) :
    PowerSeries.coeff d (PowerSeries.expand N hN (PowerSeries.map (Int.castRingHom F) f)) =
      PowerSeries.coeff d (∑ i ∈ range n, PowerSeries.C ((PowerSeries.coeff i f : ℤ) : F) *
        (PowerSeries.X : F⟦X⟧) ^ (N * i)) := by
  simp only [map_sum, PowerSeries.coeff_C_mul_X_pow]
  by_cases hn : N ∣ d
  · obtain ⟨i, rfl⟩ := hn
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_map, sum_eq_single i]
    · simp
    · intro b _ hbi
      have hneq : N * i ≠ N * b :=
        fun h ↦ hbi (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hN) h).symm
      simp [hneq]
    · intro hin
      exact False.elim (hin (mem_range.mpr ((Nat.mul_lt_mul_left (Nat.pos_of_ne_zero hN)).mp hd)))
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hn]
    symm
    refine sum_eq_zero fun b _ ↦ ?_
    have hneq : d ≠ N * b := fun h ↦ hn ⟨b, h⟩
    simp [hneq]

/-- Expanding the actual formal series by (q = t^N) gives exactly its analytic evaluation
in the complete Laurent series field, for every integral formal power series. -/
theorem evalIntSeries_tateLaurentUniformizer_pow (N : ℕ) (hN : N ≠ 0) (f : ℤ⟦X⟧) :
    evalIntSeries ((tateLaurentUniformizer F ^ N : F⸨X⸩ˣ) : F⸨X⸩)
      (norm_tateLaurentUniformizer_pow_lt_one F N hN) f =
      ((PowerSeries.expand N hN (PowerSeries.map (Int.castRingHom F) f) : F⟦X⟧) : F⸨X⸩) := by
  let t := ((PowerSeries.X : F⟦X⟧) : F⸨X⸩)
  let q := t ^ N
  let A := PowerSeries.expand N hN (PowerSeries.map (Int.castRingHom F) f)
  let p (i : ℕ) := PowerSeries.C ((PowerSeries.coeff i f : ℤ) : F) *
    (PowerSeries.X : F⟦X⟧) ^ (N * i)
  have hq : ‖q‖ < 1 := norm_tateLaurentUniformizer_pow_lt_one F N hN
  have hp (i : ℕ) : ((p i : F⟦X⟧) : F⸨X⸩) = ((PowerSeries.coeff i f : ℤ) : F⸨X⸩) * q ^ i := by
    change ((algebraMap F⟦X⟧ F⸨X⸩) (p i)) = _
    have hc : PowerSeries.C ((PowerSeries.coeff i f : ℤ) : F) =
        ((PowerSeries.coeff i f : ℤ) : F⟦X⟧) := map_intCast _ _
    change (algebraMap F⟦X⟧ F⸨X⸩) (PowerSeries.C ((PowerSeries.coeff i f : ℤ) : F) *
      (PowerSeries.X : F⟦X⟧) ^ (N * i)) = _
    rw [hc, map_mul, map_pow, map_intCast, pow_mul]
    rfl
  have hsum (n : ℕ) : ((∑ i ∈ range n, p i : F⟦X⟧) : F⸨X⸩) =
      ∑ i ∈ range n, ((PowerSeries.coeff i f : ℤ) : F⸨X⸩) * q ^ i := by
    change (algebraMap F⟦X⟧ F⸨X⸩) (∑ i ∈ range n, p i) = _
    rw [map_sum]
    exact sum_congr rfl (fun i _ ↦ hp i)
  have hlim : Tendsto (fun n : ℕ ↦ ∑ i ∈ range n, ((PowerSeries.coeff i f : ℤ) : F⸨X⸩) * q ^ i)
      atTop (nhds (A : F⸨X⸩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound (n : ℕ) : ‖(∑ i ∈ range n, ((PowerSeries.coeff i f : ℤ) : F⸨X⸩) * q ^ i) -
        (A : F⸨X⸩)‖ ≤ ‖q‖ ^ n := by
      rw [← hsum, ← PowerSeries.coe_sub]
      change ‖(((∑ i ∈ range n, p i) - A : F⟦X⟧) : F⸨X⸩)‖ ≤ ‖t ^ N‖ ^ n
      rw [norm_pow, ← pow_mul]
      refine tateLaurentSeries_norm_le_pow F _ _ fun d hd ↦ ?_
      rw [map_sub, sub_eq_zero]
      exact (coeff_expand_eq_sum F f N hN n d hd).symm
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (tendsto_pow_atTop_nhds_zero_of_lt_one
      (norm_nonneg _) hq)
  rw [evalIntSeries_apply]
  exact tendsto_nhds_unique (summable_intCast_mul_pow (PowerSeries.coeff · f) hq).hasSum.tendsto_sum_nat hlim

variable {R : Type*} [CommRing R]

/-- The map of formal disks obtained by adjoining the root (t) of the period (q = t^N)
and using a field containing the coefficients. -/
def tateKummerLaurentRingHom (f : R →+* F) (N : ℕ) (hN : N ≠ 0) :
    R⟦X⟧ →+* F⸨X⸩ :=
  (tatePowerSeriesLaurentRingHom f).comp (PowerSeries.expand N hN).toRingHom

@[simp] theorem tateKummerLaurentRingHom_X (f : R →+* F) (N : ℕ) (hN : N ≠ 0) :
    tateKummerLaurentRingHom F f N hN PowerSeries.X =
      ↑(tateLaurentUniformizer F ^ N : F⸨X⸩ˣ) := by
  simp [tateKummerLaurentRingHom, tateLaurentUniformizer]

/-- The actual map from the punctured formal Tate disk into the complete Laurent series field. -/
def tateKummerPuncturedLaurentRingHom (f : R →+* F) (N : ℕ) (hN : N ≠ 0) :
    PuncturedTateDisk R →+* F⸨X⸩ :=
  IsLocalization.Away.lift (PowerSeries.X : R⟦X⟧)
    (g := tateKummerLaurentRingHom F f N hN) (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- The curve of the actual punctured formal model becomes the analytic Tate curve on the
Kummer Laurent field. The marked points from the Laurent coordinates therefore refer to
this same Weierstrass equation. -/
theorem puncturedTateCurve_map_tateKummerPuncturedLaurentRingHom
    (f : R →+* F) (N : ℕ) (hN : N ≠ 0) :
    (puncturedTateCurve R).map (tateKummerPuncturedLaurentRingHom F f N hN) =
      tateCurveAt (tateLaurentUniformizer F ^ N) (norm_tateLaurentUniformizer_pow_lt_one F N hN) := by
  rw [WeierstrassCurve.map_map, tateCurveAt_def]
  congr 1
  apply RingHom.ext
  intro z
  change tateKummerPuncturedLaurentRingHom F f N hN
      (algebraMap R⟦X⟧ (PuncturedTateDisk R) (PowerSeries.map (Int.castRingHom R) z)) = _
  unfold tateKummerPuncturedLaurentRingHom
  rw [IsLocalization.Away.lift_eq, evalIntSeries_tateLaurentUniformizer_pow]
  simp only [tateKummerLaurentRingHom, RingHom.comp_apply, tatePowerSeriesLaurentRingHom_apply]
  congr 2
  change PowerSeries.map f (PowerSeries.expand N hN (PowerSeries.map (Int.castRingHom R) z)) =
    PowerSeries.expand N hN (PowerSeries.map (Int.castRingHom F) z)
  rw [PowerSeries.map_expand]
  congr 1
  change ((PowerSeries.map f).comp (PowerSeries.map (Int.castRingHom R))) z = _
  rw [← PowerSeries.map_comp]
  exact congrArg (fun g : ℤ →+* F ↦ PowerSeries.map g z) (Subsingleton.elim _ _)

/-- The integral Weierstrass equation on the standard Kummer disk. -/
def tateKummerFormalCurve (R : Type*) [CommRing R] (N : ℕ) (hN : N ≠ 0) :
    WeierstrassCurve R⟦X⟧ :=
  tateCurve.map ((PowerSeries.expand N hN).toRingHom.comp (PowerSeries.map (Int.castRingHom R)))

private theorem tateKummerFormalCurve_map_toLaurent (f : R →+* F) (N : ℕ) (hN : N ≠ 0) :
    (tateKummerFormalCurve R N hN).map (tatePowerSeriesLaurentRingHom f) =
      tateCurveAt (tateLaurentUniformizer F ^ N) (norm_tateLaurentUniformizer_pow_lt_one F N hN) := by
  rw [← puncturedTateCurve_map_tateKummerPuncturedLaurentRingHom F f N hN,
    tateKummerFormalCurve, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1
  apply RingHom.ext
  intro z
  change tateKummerLaurentRingHom F f N hN (PowerSeries.map (Int.castRingHom R) z) =
    tateKummerPuncturedLaurentRingHom F f N hN
      (algebraMap R⟦X⟧ (PuncturedTateDisk R) (PowerSeries.map (Int.castRingHom R) z))
  rw [tateKummerPuncturedLaurentRingHom, IsLocalization.Away.lift_eq]

set_option maxHeartbeats 1000000 in
private theorem tatePowerSeriesLaurentRingHom_injective (f : R →+* F)
    (hf : Function.Injective f) : Function.Injective (tatePowerSeriesLaurentRingHom f) :=
  (show Function.Injective (HahnSeries.ofPowerSeries ℤ F) from HahnSeries.ofPowerSeries_injective).comp
    (PowerSeries.map_injective f hf)

/-- Away from the identity, the Kummer representatives give actual affine points of the
integral Weierstrass equation. Both coordinates recover the analytic Tate coordinates. -/
theorem tateKummerFormalCurve_hasAffineCoordinates (f : R →+* F) (hf : Function.Injective f)
    {N a : ℕ} (ha : a < N) (ζ : Rˣ) (hζ : (ζ : R) ^ N = 1)
    (hcentral : a = 0 → IsUnit (1 - (ζ : R)))
    (hnonidentity : (Units.map ((tatePowerSeriesLaurentRingHom f).comp PowerSeries.C).toMonoidHom ζ *
      tateLaurentUniformizer F ^ a) ∉ Subgroup.zpowers (tateLaurentUniformizer F ^ N)) :
    let hN := Nat.ne_zero_of_lt ha
    let j := tatePowerSeriesLaurentRingHom f
    let q := tateLaurentUniformizer F ^ N
    let u := Units.map (j.comp PowerSeries.C).toMonoidHom ζ * tateLaurentUniformizer F ^ a
    ∃ x y : R⟦X⟧, (tateKummerFormalCurve R N hN).toAffine.Equation x y ∧
      j x = tateUniformizationX q u ∧ j y = tateUniformizationY q u := by
  let j := tatePowerSeriesLaurentRingHom f
  let q := tateLaurentUniformizer F ^ N
  let u := Units.map (j.comp PowerSeries.C).toMonoidHom ζ * tateLaurentUniformizer F ^ a
  have hN : N ≠ 0 := Nat.ne_zero_of_lt ha
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := tateLaurentKummer_coordinates_mem f ha ζ hζ hcentral
  refine ⟨x, y, ?_, hx, hy⟩
  have h := equation_tateUniformizationX_tateUniformizationY_of_notMem_zpowers q u
    (norm_tateLaurentUniformizer_pow_lt_one F N hN) hnonidentity
  apply (WeierstrassCurve.Affine.map_equation _ (tatePowerSeriesLaurentRingHom_injective F f hf) x y).mp
  change ((tateKummerFormalCurve R N hN).map j).toAffine.Equation (j x) (j y)
  rw [tateKummerFormalCurve_map_toLaurent F f N hN, hx, hy]
  exact h

#print axioms norm_tateLaurentUniformizer_pow_lt_one
#print axioms evalIntSeries_tateLaurentUniformizer_pow
#print axioms puncturedTateCurve_map_tateKummerPuncturedLaurentRingHom
#print axioms tateKummerFormalCurve_hasAffineCoordinates

end
end NajmanSupersingular.YOneModel
