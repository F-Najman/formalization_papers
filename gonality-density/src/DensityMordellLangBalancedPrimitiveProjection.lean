import DensityMordellLangBalancedFactorHeight
import DensityMordellLangPowerSliceFactor
import DensityMordellLangPowerSliceCoverBounds

/-! # Eliminating the balancing parameters from affine projection bounds -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues
open scoped Polynomial

variable {k σ : Type*} [Field k] [NumberField k] [Fintype σ] [DecidableEq σ] {r : ℕ}

local notation "K₀" => FractionRing (MvPolynomial (Fin r) k)

/-- The arithmetic bounds for a primitive projection equation, including
the original component multiplicity. The constants depend only on the
number of transverse coordinates. -/
def BalancedPrimitiveProjectionBounds (v : σ) (w : σ → ℕ) (δ : Fin r → ℕ)
    (L M : ℕ) (h : ℝ) (e : ℕ) (F : MvPolynomial (Fin (r+1)) k) : Prop :=
  let n := Fintype.card σ
  let C := 2*n^2
  let W := ∏ j ∈ univ.erase v, w j
  let Q := totalWeight k
  let D : ℝ := Module.finrank ℚ k
  (∀ j : Fin r, e * F.degreeOf j.succ ≤ C^(n-1)*W*δ j) ∧
    e * F.degreeOf 0 ≤ C^n * ∏ j, w j ∧
    (e : ℝ)*F.logHeight ≤ (C : ℝ)^(n-1)*W *
      (h + Q*(Real.log 3 + Real.log (2*M+1)) + D*2*Real.log 2*(∑ j, δ j : ℕ)) +
      (C : ℝ)^n*L*W*((Q+D*2)*Real.log 2)

set_option maxHeartbeats 850000 in
/-- The first coefficient for the power cover gives rectangular partial-degree
and height estimates for the original primitive equation. All auxiliary cover
exponents cancel, including when the selected residue has multiplicity `e`. -/
theorem balanced_bounds_of_primitive_cover_factor
    (v : σ) (w : σ → ℕ) (δ : Fin r → ℕ) (L M : ℕ) (h : ℝ) (hh : 0 ≤ h)
    (hw : ∀ i, 0 < w i) (hL : ∀ i, w i ≤ L)
    (e : ℕ) (F D₀ : MvPolynomial (Fin (r+1)) k) (p : Polynomial K₀)
    (hF : (finSuccEquiv k r F).IsPrimitive) (hrep : Associated (normVariableMap (K := K₀) F) p)
    (hD : D₀ ≠ 0)
    (hdeg : ∀ ω, D₀.weightedTotalDegree ω ≤
      deformedSliceDegreeBound σ (balancedSliceCutoff σ L) (sliceParameterWeight δ) ω)
    (hheight : D₀.logHeight ≤ deformedSliceInitialHeightBound k σ (balancedSliceCutoff σ L) h M)
    (hcover : let a := fun i ↦ sliceBalancingPower L (w i)
      (p.comp (Polynomial.X ^ a v)) ^ ((∏ i ∈ univ.erase v, a i)*e) ∣ normVariableMap (K := K₀) D₀) :
    BalancedPrimitiveProjectionBounds v w δ L M h e F := by
  classical
  let n := Fintype.card σ
  let N := balancedSliceCutoff σ L
  let C := 2*n^2
  let a := fun i ↦ sliceBalancingPower L (w i)
  let E := ∏ i ∈ univ.erase v, a i
  let W := ∏ i ∈ univ.erase v, w i
  have ha := (sliceBalancingPower_bounds (hw v) (hL v)).1
  have hN := (card_add_balancedSliceCutoff v L ((hw v).trans_le (hL v))).le
  have hcan := balanced_projection_estimates v w L N C hw hL hN
  obtain ⟨hparam, hret, herr⟩ :=
    retainedCoordinateExpansion_factor_coordinate_bounds F D₀ p (a v) (E*e) ha hD hF hrep hcover
  have hcol (j : Fin (r+1)) : D₀.degreeOf j ≤
      deformedSliceDegreeBound σ N (sliceParameterWeight δ) (Pi.single j 1) := by
    simpa only [weightedTotalDegree_piSingle] using hdeg (Pi.single j 1)
  refine ⟨fun j ↦ hcan.1 (δ j) _ ?_, hcan.2.1 _ ?_, ?_⟩
  · have hb := (hparam j).trans (hcol j.succ)
    simpa [deformedSliceDegreeBound, mul_assoc, Pi.single_apply, Fin.succ_ne_zero] using hb
  · have hb := hret.trans (hcol 0)
    simpa [deformedSliceDegreeBound, mul_assoc, mul_comm, mul_left_comm] using hb
  · have hs : (∑ j : Fin (r+1), D₀.degreeOf j) ≤
        ∑ j : Fin (r+1), deformedSliceDegreeBound σ N (sliceParameterWeight δ) (Pi.single j 1) := by
      exact Finset.sum_le_sum fun j _ ↦ (weightedTotalDegree_piSingle j D₀) ▸ hdeg (Pi.single j 1)
    have hcost : (E:ℝ)*((e:ℝ)*F.logHeight) ≤
        deformedSliceFactorHeightBound k σ N h M (sliceParameterWeight δ) := by
      unfold deformedSliceFactorHeightBound
      rw [← mul_assoc, ← Nat.cast_mul]
      apply herr.trans
      apply add_le_add hheight
      gcongr
    have hresult := balanced_deformedSlice_factorHeight v w L N C hw hL hN h hh M
      (sliceParameterWeight δ) _ hcost
    simpa only [Fin.sum_univ_succ, sliceParameterWeight_single_zero, zero_add,
      sliceParameterWeight_single_succ] using hresult

end GonalityDensity

#print axioms GonalityDensity.balanced_bounds_of_primitive_cover_factor
