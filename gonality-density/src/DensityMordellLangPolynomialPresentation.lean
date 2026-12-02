import DensityMordellLangHypersurfaceFibre
import TauCeti.LinearAlgebra.Charpoly.Pi
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.Algebra.BigOperators.Associated

/-! # The determinant of a polynomial presentation and the coordinate characteristic polynomial -/

namespace GonalityDensity

open Module Submodule LinearMap Polynomial

set_option maxHeartbeats 850000 in
/-- For a square polynomial presentation of nonzero determinant, the
cokernel is finite over the ground field. Multiplication by the parameter
on that cokernel has characteristic polynomial associated to the determinant.
Smith decomposition retains the multiplicity of every cyclic summand. -/
theorem polynomial_presentation_charpoly {K M : Type*} [Field K] [AddCommGroup M]
    [Module K[X] M] [Module K M] [IsScalarTower K K[X] M]
    [Module.Free K[X] M] [Module.Finite K[X] M] (f : M →ₗ[K[X]] M) (hf : f.det ≠ 0) :
    ∃ h : Module.Finite K (M ⧸ f.range), letI := h
      Associated f.det (Algebra.lsmul K K (M ⧸ f.range) (X : K[X])).charpoly := by
  classical
  let b := Module.Free.chooseBasis K[X] M
  let e : M ≃ₗ[K[X]] f.range := LinearEquiv.ofInjective f
    (injective_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hf))
  have hr : finrank K[X] f.range = finrank K[X] M := e.finrank_eq.symm
  let a := smithNormalFormCoeffs b hr
  let b' := smithNormalFormTopBasis b hr
  let e' := b'.equiv (smithNormalFormBotBasis b hr) (Equiv.refl _)
  have he : LinearMap.det (f.range.subtype ∘ₗ (e' : M →ₗ[K[X]] f.range)) = ∏ i, a i := by
    rw [← det_toMatrix b', ← Matrix.det_diagonal]
    congr 1
    ext i j
    simp [toMatrix_apply, e', a, b', Matrix.diagonal_apply, Finsupp.single_apply]
    grind
  have ha : Associated f.det (∏ i, a i) := by
    rw [← he]
    convert associated_det_comp_equiv f.range.subtype e e' using 2
    ext x
    simp [e]
  let V (i) := K[X] ⧸ Ideal.span ({a i} : Set K[X])
  have hn (i) : a i ≠ 0 := smithNormalFormCoeffs_ne_zero b hr i
  let : ∀ i, Module.Finite K (V i) := fun i ↦ Module.Finite.of_basis (AdjoinRoot.powerBasis (hn i)).basis
  let E : (M ⧸ f.range) ≃ₗ[K[X]] (∀ i, V i) := f.range.quotientEquivPiSpan b hr
  let hQ := Module.Finite.equiv (E.restrictScalars K).symm
  let : Module.Finite K (M ⧸ f.range) := hQ
  refine ⟨hQ, ?_⟩
  rw [E.charpoly_lsmul_eq (k := K) (X : K[X])]
  let g (i) := Algebra.lsmul K K (V i) (X : K[X])
  have hg : Algebra.lsmul K K (∀ i, V i) (X : K[X]) = LinearMap.piMap g := by
    exact LinearMap.ext (fun v ↦ funext (fun i ↦ rfl))
  rw [hg, LinearMap.charpoly_piMap]
  apply ha.trans (Associated.prod _ _ _ ?_)
  intro i _
  exact adjoinRoot_charpoly_associated (a i) (hn i)

end GonalityDensity

#print axioms GonalityDensity.polynomial_presentation_charpoly
