import DensityMordellLangSliceCutNormalization
import DensityMordellLangHypersurfaceFibre

/-! # Arithmetic bounds from the first nonzero coefficient of a deformed slice minor -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues
open scoped Polynomial Nat

variable {k σ : Type*} [Field k] [NumberField k] [Fintype σ] {r : ℕ}

local notation "K₀" => FractionRing (MvPolynomial (Fin r) k)
local notation "E₀" => FractionRing K₀[X]

/-- The degree cost of the deformed cut and graph columns. -/
def deformedSliceDegreeBound (σ : Type*) [Fintype σ] (N : ℕ)
    (W : (Fin (r+1) → ℕ) → ℕ) (w : Fin (r+1) → ℕ) : ℕ :=
  (Fintype.card σ).multichoose (N+1) * W w + (Fintype.card σ + N).choose N * w 0

/-- The initial-coefficient height budget, before taking primitive factors. -/
noncomputable def deformedSliceInitialHeightBound (k σ : Type*) [Field k] [NumberField k]
    [Fintype σ] (N : ℕ) (h : ℝ) (m : ℕ) : ℝ :=
  (Fintype.card σ).multichoose (N+1) *
    (h + totalWeight k * (Real.log 3 + Real.log (2 * m + 1))) +
  (Fintype.card σ + N).choose N * totalWeight k * Real.log 2

/-- The full height budget includes the coefficient costs for taking a primitive factor. -/
noncomputable def deformedSliceFactorHeightBound (k σ : Type*) [Field k] [NumberField k]
    [Fintype σ] (N : ℕ) (h : ℝ) (m : ℕ) (W : (Fin (r+1) → ℕ) → ℕ) : ℝ :=
  deformedSliceInitialHeightBound k σ N h m +
    (Module.finrank ℚ k : ℝ) *
      (2 * ∑ j : Fin (r+1), deformedSliceDegreeBound σ N W (Pi.single j 1) : ℕ) * Real.log 2

set_option maxHeartbeats 650000 in
/-- Once the characteristic polynomial divides the initial coefficient, primitive whole
and selected residue equations satisfy the input budgets, retaining the actual local length. -/
theorem selected_degree_height_from_deformedSlice_initial
    (A : Type*) [CommRing A] [Algebra K₀ A] [Module.Finite K₀ A]
    (x : A) (D₀ : MvPolynomial (Fin (r+1)) k) (hD₀ : D₀ ≠ 0)
    (N : ℕ) (h : ℝ) (m : ℕ) (W : (Fin (r+1) → ℕ) → ℕ)
    (hDdeg : ∀ w, D₀.weightedTotalDegree w ≤ deformedSliceDegreeBound σ N W w)
    (hDheight : D₀.logHeight ≤ deformedSliceInitialHeightBound k σ N h m)
    (hχ : (Algebra.lsmul K₀ K₀ A x).charpoly ∣ normVariableMap (K := K₀) D₀)
    (q : Ideal A) [q.IsMaximal] :
    let e := (Module.length (Localization.AtPrime q) (Localization.AtPrime q)).toNat
    ∃ F H : MvPolynomial (Fin (r+1)) k,
      ((finSuccEquiv k r) F).IsPrimitive ∧ ((finSuccEquiv k r) H).IsPrimitive ∧
      Associated (normVariableMap (K := K₀) F) (Algebra.lsmul K₀ K₀ (A ⧸ q) x).charpoly ∧
      Associated (normVariableMap (K := K₀) H) (Algebra.lsmul K₀ K₀ A x).charpoly ∧
      F ^ e ∣ H ∧ H ∣ D₀ ∧
      (∀ w, H.weightedTotalDegree w ≤ deformedSliceDegreeBound σ N W w ∧
        e * F.weightedTotalDegree w ≤ deformedSliceDegreeBound σ N W w) ∧
      H.logHeight ≤ deformedSliceFactorHeightBound k σ N h m W ∧
      e * F.logHeight ≤ deformedSliceFactorHeightBound k σ N h m W := by
  intro e
  obtain ⟨F,H,hF,hH,hmF,hmH,hFH,hHD,hW,hHh,hFh⟩ :=
    selected_degree_height_from_charpoly_equation D₀ hD₀ A x hχ q
  have hDdegree : (∑ j, D₀.degreeOf j) ≤
      ∑ j : Fin (r+1), deformedSliceDegreeBound σ N W (Pi.single j 1) :=
    sum_le_sum (fun j _ ↦ by
      simpa only [weightedTotalDegree_piSingle] using hDdeg (Pi.single j 1))
  have hErr : D₀.logHeight + (Module.finrank ℚ k : ℝ) * (2 * ∑ j, D₀.degreeOf j : ℕ) *
      Real.log 2 ≤ deformedSliceFactorHeightBound k σ N h m W := by
    unfold deformedSliceFactorHeightBound
    have hCast : ((2 * ∑ j, D₀.degreeOf j : ℕ) : ℝ) ≤
        (2 * ∑ j : Fin (r+1), deformedSliceDegreeBound σ N W (Pi.single j 1) : ℕ) := by
      exact_mod_cast (Nat.mul_le_mul_left 2 hDdegree)
    exact add_le_add hDheight (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hCast (by positivity)) (Real.log_nonneg (by norm_num)))
  exact ⟨F,H,hF,hH,hmF,hmH,hFH,hHD,fun w ↦
    ⟨(hW w).1.trans (hDdeg w), (hW w).2.trans (hDdeg w)⟩,
    hHh.trans hErr, hFh.trans hErr⟩

end GonalityDensity

#print axioms GonalityDensity.selected_degree_height_from_deformedSlice_initial
