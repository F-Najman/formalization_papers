import DensityMordellLangWeightedFormalNorm
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The dimension of a weighted formal jet quotient -/

open Finset Finsupp
open scoped ENNReal

namespace GonalityDensity

variable {σ K : Type*} [Field K]

/-- Weighted order is superadditive under multiplication in the power-series ring. -/
theorem weightedJetIdeal_mul_le (w : σ → ℝ≥0∞) (s t : ℝ≥0∞) :
    weightedJetIdeal (K := K) w s * weightedJetIdeal w t ≤ weightedJetIdeal w (s + t) := by
  classical
  apply Ideal.mul_le.mpr
  intro f hf g hg
  apply mem_weightedJetIdeal_iff.mpr
  intro d hd
  rw [MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  have hsum : i.weight w + j.weight w = d.weight w := by
    rw [← map_add, Finset.mem_antidiagonal.mp hij]
  by_cases hi : i.weight w < s
  · rw [(mem_weightedJetIdeal_iff.mp hf) i hi, zero_mul]
  · have hj : j.weight w < t := by
      by_contra! h
      exact (not_lt_of_ge (hsum ▸ add_le_add (le_of_not_gt hi) h)) hd
    rw [(mem_weightedJetIdeal_iff.mp hg) j hj, mul_zero]

theorem pow_le_weightedJetIdeal {I : Ideal (MvPowerSeries σ K)} (w : σ → ℝ≥0∞)
    {t : ℝ≥0∞} (hI : I ≤ weightedJetIdeal w t) (n : ℕ) :
    I ^ n ≤ weightedJetIdeal w (n • t) := by
  induction n with
  | zero =>
    intro f _
    exact mem_weightedJetIdeal_iff.mpr (fun _ hd ↦ by simp at hd)
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    refine le_trans ?_ (weightedJetIdeal_mul_le w _ _)
    gcongr

/-- The exponents of the coefficients retained by the weighted jet quotient. -/
abbrev LowWeightExponent (w : σ → ℝ≥0∞) (t : ℝ≥0∞) :=
  {d : σ →₀ ℕ // d.weight w < t}

private def weightedJetCoefficients (w : σ → ℝ≥0∞) (t : ℝ≥0∞) :
    MvPowerSeries σ K →ₗ[K] (LowWeightExponent w t → K) where
  toFun f d := MvPowerSeries.coeff d.1 f
  map_add' f g := funext fun d ↦ map_add (MvPowerSeries.coeff d.1) f g
  map_smul' c f := funext fun d ↦ (MvPowerSeries.coeff d.1).map_smul c f

private theorem weightedJetCoefficients_surjective (w : σ → ℝ≥0∞) (t : ℝ≥0∞) :
    Function.Surjective (weightedJetCoefficients (K := K) w t) := by
  classical
  intro y
  let f : MvPowerSeries σ K := fun d ↦ if h : d.weight w < t then y ⟨d, h⟩ else 0
  refine ⟨f, funext fun d ↦ ?_⟩
  change MvPowerSeries.coeff d.val f = y d
  rw [MvPowerSeries.coeff_apply]
  exact dite_eq_left d.2

/-- The quotient by an order threshold consists of precisely the retained
coefficients, with no relations between them. -/
noncomputable def weightedJetQuotientLinearEquiv (w : σ → ℝ≥0∞) (t : ℝ≥0∞) :
    (MvPowerSeries σ K ⧸ (weightedJetIdeal (K := K) w t).restrictScalars K) ≃ₗ[K]
      (LowWeightExponent w t → K) := by
  let f := weightedJetCoefficients (K := K) w t
  have hKer : LinearMap.ker f = (weightedJetIdeal (K := K) w t).restrictScalars K := by
    ext g
    rw [LinearMap.mem_ker, funext_iff]
    change (∀ d : LowWeightExponent w t, MvPowerSeries.coeff d.val g = 0) ↔
      g ∈ weightedJetIdeal w t
    exact ⟨fun h ↦ mem_weightedJetIdeal_iff.mpr (fun d hd ↦ h ⟨d, hd⟩),
      fun h d ↦ mem_weightedJetIdeal_iff.mp h d.val d.2⟩
  rw [← hKer]
  exact f.quotKerEquivOfSurjective (weightedJetCoefficients_surjective w t)

theorem finite_lowWeightExponent_of_box [Fintype σ] (w : σ → ℝ≥0∞) (t : ℝ≥0∞)
    (B : σ → ℕ) (hB : ∀ i, t ≤ B i • w i) :
    Finite (LowWeightExponent w t) := by
  classical
  have hlt (d : LowWeightExponent w t) (i : σ) : d.val i < B i := by
    by_contra! hi
    have h : (d.val i) • w i ≤ d.val.weight w := by
      rw [Finsupp.weight_eq_sum]
      exact Finset.single_le_sum (f := fun j ↦ d.val j • w j)
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)
    have hmono : B i • w i ≤ d.val i • w i := by
      rw [nsmul_eq_mul, nsmul_eq_mul]
      gcongr
    exact (not_lt_of_ge ((hB i).trans (hmono.trans h))) d.2
  exact Finite.of_injective (fun d i ↦ (⟨d.val i, hlt d i⟩ : Fin (B i))) (by
    intro a b h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i))

/-- The codimension of a weighted formal ideal is the number of retained monomials. -/
theorem finrank_weightedJetQuotient (w : σ → ℝ≥0∞) (t : ℝ≥0∞)
    [Fintype (LowWeightExponent w t)] :
    Module.finrank K (MvPowerSeries σ K ⧸ (weightedJetIdeal (K := K) w t).restrictScalars K) =
      Fintype.card (LowWeightExponent w t) :=
  (weightedJetQuotientLinearEquiv (K := K) w t).finrank_eq.trans
    (Module.finrank_fintype_fun_eq_card K)

end GonalityDensity

#print axioms GonalityDensity.pow_le_weightedJetIdeal
#print axioms GonalityDensity.finrank_weightedJetQuotient
