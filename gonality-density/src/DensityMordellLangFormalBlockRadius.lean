import DensityMordellLangGrowingSectionLocalBounds
import TauCeti.Data.Finsupp.Weight
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.ENNReal.Inv

/-! # Separate derivative radii for formal coordinate blocks -/

open Finset Finsupp

namespace GonalityDensity

variable {F κ : Type*} [Field F] [Fintype κ] {σ : κ → Type*}

/-- Total order in one block of a multivariate Hasse jet. -/
noncomputable def formalBlockJetDegree (b : κ) : ((Σ i, σ i) →₀ ℕ) →+ ℕ := by
  classical
  exact Finsupp.weight fun j => if j.1 = b then 1 else 0

/-- The product of the individual derivative radii raised to the
corresponding block orders. -/
noncomputable def formalBlockRadius (B : κ → ℝ) : ((Σ i, σ i) →₀ ℕ) →+ Additive ℝ where
  toFun d := Additive.ofMul (∏ i, B i ^ formalBlockJetDegree i d)
  map_zero' := by change (∏ i, B i ^ formalBlockJetDegree i 0) = 1; simp
  map_add' d e := by
    change (∏ i, B i ^ formalBlockJetDegree i (d + e)) =
      (∏ i, B i ^ formalBlockJetDegree i d) * ∏ i, B i ^ formalBlockJetDegree i e
    simp only [map_add, pow_add, Finset.prod_mul_distrib]

theorem formalBlockRadius_nonneg (B : κ → ℝ) (hB : ∀ i, 0 ≤ B i)
    (d : (Σ i, σ i) →₀ ℕ) : 0 ≤ Additive.toMul (formalBlockRadius B d) :=
  Finset.prod_nonneg fun i _ => pow_nonneg (hB i) _

omit [Fintype κ] in
theorem formalBlockJetDegree_embDomain [DecidableEq κ] (i j : κ) (d : σ i →₀ ℕ) :
    formalBlockJetDegree j (Finsupp.embDomain (Function.Embedding.sigmaMk i) d) =
      if i = j then d.degree else 0 := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => by_cases h : i = j <;> simp [h, hd, he]
  | single a n =>
    rw [Finsupp.embDomain_single]
    by_cases h : i = j
    · simp [formalBlockJetDegree, Finsupp.weight_single, h]
    · simp [formalBlockJetDegree, Finsupp.weight_single, h]

theorem formalBlockRadius_embDomain (B : κ → ℝ) (i : κ) (d : σ i →₀ ℕ) :
    Additive.toMul (formalBlockRadius B (Finsupp.embDomain (Function.Embedding.sigmaMk i) d)) =
      B i ^ d.degree := by
  classical
  change (∏ j, B j ^ formalBlockJetDegree j
    (Finsupp.embDomain (Function.Embedding.sigmaMk i) d)) = _
  rw [Finset.prod_eq_single i]
  · simp [formalBlockJetDegree_embDomain]
  · intro j _ hj
    simp [formalBlockJetDegree_embDomain, hj.symm]
  · simp

/-- A series in one coordinate block obeys the anisotropic coefficient
bound on the whole product chart, with zero coefficients outside its block. -/
theorem abv_coeff_formalBlock_rename_le
    (v : AbsoluteValue F ℝ) (B : κ → ℝ) (hB : ∀ i, 0 ≤ B i)
    (i : κ) (f : MvPowerSeries (σ i) F) (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ e : σ i →₀ ℕ, v (MvPowerSeries.coeff e f) ≤ A * B i ^ e.degree)
    (d : (Σ i, σ i) →₀ ℕ) :
    v (MvPowerSeries.coeff d (MvPowerSeries.rename (Function.Embedding.sigmaMk i) f)) ≤
      A * Additive.toMul (formalBlockRadius B d) := by
  classical
  let e := Function.Embedding.sigmaMk (β := σ) i
  by_cases h : d ∈ Set.range (Finsupp.embDomain e)
  · obtain ⟨q, rfl⟩ := h
    rw [MvPowerSeries.coeff_embDomain_rename, formalBlockRadius_embDomain]
    exact hf q
  · have hz := MvPowerSeries.coeff_rename_eq_zero (e : σ i → Σ i, σ i) f
      (by simpa [Finsupp.embDomain_eq_mapDomain] using h)
    rw [hz, map_zero]
    exact mul_nonneg hA (formalBlockRadius_nonneg B hB d)

omit [Field F] [Fintype κ] in
theorem formalBlockJetDegree_mul_inv_le_weight (r : κ → ℕ) (d : (Σ i, σ i) →₀ ℕ) (i : κ) :
    (formalBlockJetDegree i d : ENNReal) * (r i : ENNReal)⁻¹ ≤
      d.weight (fun j => (r j.1 : ENNReal)⁻¹) := by
  classical
  simp only [formalBlockJetDegree, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Nat.cast_sum,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  by_cases h : j.1 = i
  · simp [h]
  · simp [h]

omit [Field F] [Fintype κ] in
/-- Each block order of a jet below a reciprocal-weighted threshold is
bounded by the corresponding real cap, rounded down strictly. -/
theorem formalBlockJetDegree_le_pred_ceil_of_reciprocal
    (r : κ → ℕ) (hr : ∀ i, 0 < r i) (t : ℝ)
    (d : (Σ i, σ i) →₀ ℕ) (hd : d.weight (fun j => (r j.1 : ENNReal)⁻¹) < ENNReal.ofReal t)
    (i : κ) :
    formalBlockJetDegree i d ≤ ⌈t * (r i : ℝ)⌉₊ - 1 := by
  have hr' : 0 < (r i : ℝ) := by exact_mod_cast hr i
  have h := (formalBlockJetDegree_mul_inv_le_weight r d i).trans_lt hd
  rw [← div_eq_mul_inv, ← ENNReal.ofReal_natCast (r i),
    ← ENNReal.ofReal_natCast (formalBlockJetDegree i d), ← ENNReal.ofReal_div_of_pos hr'] at h
  have hDiv := (ENNReal.ofReal_lt_ofReal_iff'.mp h).1
  have hlt : (formalBlockJetDegree i d : ℝ) < t * (r i : ℝ) := (div_lt_iff₀ hr').mp hDiv
  have hceil := (Nat.add_one_le_ceil_iff).mpr hlt
  omega

end GonalityDensity

#print axioms GonalityDensity.abv_coeff_formalBlock_rename_le
#print axioms GonalityDensity.formalBlockJetDegree_le_pred_ceil_of_reciprocal
