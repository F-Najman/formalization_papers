import DensityMordellLangFormalNumeratorFrame
import DensityMordellLangTensorSectionRows
import Mathlib.RingTheory.PiTensorProduct

/-! # Exact monomial row tests in the tensor algebra of selected fields -/

namespace GonalityDensity

open PiTensorProduct Finset Matrix Height
open scoped TensorProduct

variable {k : Type*} [Field k]

/-- Passing between a product of the factor images in the coordinate algebra
and the multilinear tensor preserves all linear relations, even when the
factor elements come from an overcomplete list of monomials. -/
theorem finChartTensor_relation_iff_piTensor {J : Type*} [Fintype J]
    (n : ℕ) (A : Fin n → CommAlgCat k) (v : ∀ i, J → A i) (c : J → k) :
    (∑ t, c t • ∏ i, finFieldTensorInclude k n A i (v i t)) = 0 ↔
      (∑ t, c t • tprod k (fun i ↦ v i t)) = 0 := by
  classical
  let T := (⨂[k] i, (A i : Type _))
  let m (i : Fin n) : A i →ₐ[k] T := PiTensorProduct.singleAlgHom (R := k) (A := fun i ↦ (A i : Type _)) i
  let φ := finChartTensorLift n A m
  have he (f : ∀ i, A i) : φ (∏ i, finFieldTensorInclude k n A i (f i)) = tprod k f := by
    rw [map_prod]
    simp only [φ,finChartTensorLift_include]
    change (∏ i, (tprodMonoidHom k) (Pi.mulSingle i (f i))) = _
    rw [← map_prod,Finset.univ_prod_mulSingle]
    rfl
  let L := (MultilinearMap.mkPiAlgebra k (Fin n) (finFieldTensor k n A)).compLinearMap
    (fun i ↦ (finFieldTensorInclude k n A i).toLinearMap)
  constructor
  · intro h
    have hh := congrArg φ h
    simpa only [map_sum,map_smul,he,map_zero] using hh
  · intro h
    have hh := congrArg (PiTensorProduct.lift L) h
    simpa only [map_sum,map_smul,PiTensorProduct.lift.tprod,L,MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply,AlgHom.toLinearMap_apply,map_zero] using hh

/-- Assemble varying individual selected-field row tests into a genuine
matrix on the iterated field tensor. Both the exact relation and the
coefficient-height estimate refer to the same matrix. -/
theorem exists_finChartTensor_product_row_test [NumberField k] {J : Type*} [Fintype J]
    {n : ℕ} (A : Fin n → CommAlgCat k) (v : ∀ i, J → A i) (H : Fin n → ℝ)
    (ht : ∀ i, ∃ (I : Type) (_ : Fintype I) (M : Matrix I J k),
      (∀ r, Height.logHeightAff (M.row r) ≤ H i) ∧
        ∀ c : J → k, M *ᵥ c = 0 ↔ ∑ t, c t • v i t = 0) :
    ∃ (I : Type) (_ : Fintype I) (M : Matrix I J k),
      (∀ r, Height.logHeightAff (M.row r) ≤ ∑ i, H i) ∧
        ∀ c : J → k, M *ᵥ c = 0 ↔
          (∑ t, c t • ∏ i, finFieldTensorInclude k n A i (v i t)) = 0 := by
  classical
  choose I hI M hH hM using ht
  let (i : Fin n) : Fintype (I i) := hI i
  let N (p : ∀ i, I i) (t : J) := ∏ i, M i (p i) t
  refine ⟨_,inferInstance,N,fun p ↦ (logHeightAff_diagonalProduct_le
    (fun i ↦ (M i).row (p i))).trans (sum_le_sum (fun i _ ↦ hH i (p i))),?_⟩
  intro c
  rw [finChartTensor_relation_iff_piTensor,tensor_section_relation_iff_product_rows v M hM]
  constructor
  · intro h p; simpa [N,Matrix.mulVec,dotProduct,mul_comm] using congrFun h p
  · intro h; funext p; simpa [N,Matrix.mulVec,dotProduct,mul_comm] using h p

end GonalityDensity

#print axioms GonalityDensity.exists_finChartTensor_product_row_test
