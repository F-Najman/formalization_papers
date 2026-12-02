import DensityMordellLangAffineHeightLocalProduct
import DensityMordellLangMultiplicationMatrixRelations
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Exact coefficient tests for external products on independent factors -/

namespace GonalityDensity

open Matrix Finset Height AdmissibleAbsValues Module PiTensorProduct

variable {k ι j : Type*} [Field k] [Fintype ι] [Fintype j]

private def sectionCombination {V : Type*} [AddCommGroup V] [Module k V] (v : j → V) :
    (j → k) →ₗ[k] V where
  toFun c := ∑ t, c t • v t
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,mul_smul]

/-- A map on prescribed section columns extends linearly exactly when it respects their relations. -/
theorem exists_linearMap_on_columns_of_relation_implication {V W : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (v : j → V) (w : j → W)
    (h : ∀ c : j → k, (∑ t, c t • v t) = 0 → (∑ t, c t • w t) = 0) :
    ∃ f : V →ₗ[k] W, ∀ t, f (v t) = w t := by
  classical
  let L := sectionCombination (k := k) v
  let M := sectionCombination (k := k) w
  have hk : LinearMap.ker L ≤ LinearMap.ker M := fun c h₀ ↦ h c h₀
  let U := ((LinearMap.ker L).liftQ M hk).comp L.quotKerEquivRange.symm.toLinearMap
  obtain ⟨f,hf⟩ := U.exists_extend
  have hf' (c : j → k) : f (L c) = M c := by
    have H := LinearMap.congr_fun hf (L.rangeRestrict c)
    change f (L c) = (LinearMap.ker L).liftQ M hk (L.quotKerEquivRange.symm ⟨L c,_⟩) at H
    simpa [LinearMap.quotKerEquivRange_symm_apply_image] using H
  refine ⟨f,fun t ↦ ?_⟩
  simpa [L,M,sectionCombination,Pi.single_apply,ite_smul] using hf' (Pi.single t 1)

/-- Over a field any exact system of tests on each individual family of
columns gives an exact system for their tensor products: its row entries
are the componentwise products of one row chosen from each factor. -/
theorem tensor_section_relation_iff_product_rows
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    {n : ι → Type*} [∀ i, Fintype (n i)] (v : ∀ i, j → V i)
    (A : ∀ i, Matrix (n i) j k)
    (hA : ∀ i (c : j → k), A i *ᵥ c = 0 ↔ (∑ t, c t • v i t) = 0)
    (c : j → k) :
    (∑ t, c t • tprod k (fun i ↦ v i t)) = 0 ↔
      ∀ p : ∀ i, n i, (∑ t, c t * ∏ i, A i (p i) t) = 0 := by
  classical
  let w (i : ι) (t : j) (p : n i) := A i p t
  have h (i : ι) (a : j → k) : (∑ t, a t • v i t) = 0 ↔ (∑ t, a t • w i t) = 0 := by
    rw [← hA]
    have he : A i *ᵥ a = ∑ t, a t • w i t := by
      funext p
      simp [Matrix.mulVec,dotProduct,w,mul_comm,Finset.sum_apply]
    rw [he]
  choose f hf using fun i ↦ exists_linearMap_on_columns_of_relation_implication (v i) (w i) (fun a ↦ (h i a).mp)
  choose g hg using fun i ↦ exists_linearMap_on_columns_of_relation_implication (w i) (v i) (fun a ↦ (h i a).mpr)
  have he : (∑ t, c t • tprod k (fun i ↦ v i t)) = 0 ↔
      (∑ t, c t • tprod k (fun i ↦ w i t)) = 0 := by
    constructor
    · intro hz
      have := congrArg (PiTensorProduct.map f) hz
      simpa only [map_sum,map_smul,PiTensorProduct.map_tprod,hf,map_zero] using this
    · intro hz
      have := congrArg (PiTensorProduct.map g) hz
      simpa only [map_sum,map_smul,PiTensorProduct.map_tprod,hg,map_zero] using this
  rw [he]
  let b := Basis.piTensorProduct (fun i ↦ Pi.basisFun k (n i))
  constructor
  · intro h p
    have hh := DFunLike.congr_fun (congrArg b.repr h) p
    simpa [b,w,Finsupp.finsetSum_apply] using hh
  · intro h
    apply b.repr.injective
    ext p
    simpa [b,w,Finsupp.finsetSum_apply] using h p

/-- The joint height of a row of entrywise products is bounded by the
sum of the affine row heights on the factors. -/
theorem logHeightAff_diagonalProduct_le [AdmissibleAbsValues k] (z : ι → j → k) :
    logHeightAff (fun t ↦ ∏ i, z i t) ≤ ∑ i, logHeightAff (z i) := by
  classical
  let X (i : ι) (v : AbsoluteValue k ℝ) := max (⨆ t, v (z i t)) 1
  have h (v : AbsoluteValue k ℝ) (t : j) : v (∏ i, z i t) ≤ ∏ i, X i v := by
    rw [map_prod]
    exact prod_le_prod₀ (fun i _ ↦ v.nonneg _) (fun i _ ↦
      (coefficient_le_tupleSup v (z i) (Or.inr ⟨t,rfl⟩)).trans (le_max_left _ _))
  have H := logHeightAff_le_of_local_affineFactors_pow z (fun t ↦ ∏ i, z i t)
    1 le_rfl (fun _ ↦ 1) (fun v _ t ↦ by simpa [X] using h v t) (fun v t ↦ by simpa [X] using h v.val t)
  simpa using H

end GonalityDensity

#print axioms GonalityDensity.tensor_section_relation_iff_product_rows
#print axioms GonalityDensity.logHeightAff_diagonalProduct_le
