import DensityMordellLangAffineProductFieldTensor
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Finite

namespace GonalityDensity

open MvPolynomial
open scoped TensorProduct

universe u v

variable {k : Type u} [Field k]

/-- Joint parameter coordinates in the actual ordered tensor chart algebra. -/
noncomputable def tensorChartParameterMap {n : ℕ} (A : Fin n → CommAlgCat.{u} k)
    {σ : Fin n → Type v} (f : ∀ i, MvPolynomial (σ i) k →ₐ[k] A i) :
    MvPolynomial (Σ i, σ i) k →ₐ[k] finFieldTensor k n A :=
  MvPolynomial.aeval (fun x ↦ finFieldTensorInclude k n A x.1 (f x.1 (X x.2)))

private def finSigmaSuccEquiv {n : ℕ} (σ : Fin (n+1) → Type v) :
    (Σ i, σ i) ≃ σ 0 ⊕ (Σ i : Fin n, σ i.succ) where
  toFun := fun ⟨i,x⟩ ↦ Fin.cases (motive := fun j ↦ σ j → _)
    Sum.inl (fun j z ↦ Sum.inr ⟨j,z⟩) i x
  invFun := Sum.elim (fun x ↦ ⟨0,x⟩) (fun ⟨i,x⟩ ↦ ⟨i.succ,x⟩)
  left_inv := by
    rintro ⟨i,x⟩
    cases i using Fin.cases <;> rfl
  right_inv := by
    rintro (x|⟨i,x⟩) <;> rfl

/-- Combining the independently finite dominant factor charts gives a
finite injective polynomial projection of their tensor algebra. -/
theorem tensorChartParameterMap_finite_injective {n : ℕ}
    (A : Fin n → CommAlgCat.{u} k)
    {σ : Fin n → Type v} (f : ∀ i, MvPolynomial (σ i) k →ₐ[k] A i)
    (hf : ∀ i, (f i).toRingHom.Finite) (hi : ∀ i, Function.Injective (f i)) :
    (tensorChartParameterMap A f).toRingHom.Finite ∧
      Function.Injective (tensorChartParameterMap A f) := by
  induction n with
  | zero =>
    let f₀ : MvPolynomial (Σ i, σ i) k →ₐ[k] k := tensorChartParameterMap A f
    have h : f₀ = (MvPolynomial.isEmptyAlgEquiv k (Σ i, σ i)).toAlgHom := by
      apply MvPolynomial.algHom_ext
      exact fun i ↦ Fin.elim0 i.1
    change f₀.toRingHom.Finite ∧ Function.Injective f₀
    rw [h]
    exact ⟨RingEquiv.finite _,AlgEquiv.injective _⟩
  | succ n ih =>
    let B : Fin n → CommAlgCat.{u} k := fun i ↦ A i.succ
    let h : ∀ i : Fin n, MvPolynomial (σ i.succ) k →ₐ[k] B i := fun i ↦ f i.succ
    obtain ⟨hf',hi'⟩ := ih B h (fun i ↦ hf i.succ) (fun i ↦ hi i.succ)
    let e := (MvPolynomial.renameEquiv k (finSigmaSuccEquiv σ)).trans
      (MvPolynomial.tensorEquivSum k (σ 0) (Σ i : Fin n, σ i.succ) k).symm
    let g := Algebra.TensorProduct.map (f 0) (tensorChartParameterMap B h)
    have hEq : tensorChartParameterMap A f = g.comp e.toAlgHom := by
      apply MvPolynomial.algHom_ext
      rintro ⟨i,x⟩
      simp only [tensorChartParameterMap, MvPolynomial.aeval_X]
      cases i using Fin.cases with
      | zero =>
        change (f 0 (X x) ⊗ₜ[k] (1 : finFieldTensor k n B)) = g (e (X ⟨0,x⟩))
        have he : e (X ⟨0,x⟩) = X x ⊗ₜ[k] 1 := by
          apply (MvPolynomial.tensorEquivSum k (σ 0) (Σ i : Fin n, σ i.succ) k).injective
          simp [e,finSigmaSuccEquiv]
        rw [he]
        simp [g,Algebra.TensorProduct.map_tmul]
      | succ i =>
        change ((1 : A 0) ⊗ₜ[k] finFieldTensorInclude k n B i (h i (X x))) = g (e (X ⟨i.succ,x⟩))
        have he : e (X ⟨i.succ,x⟩) = 1 ⊗ₜ[k] X ⟨i,x⟩ := by
          apply (MvPolynomial.tensorEquivSum k (σ 0) (Σ i : Fin n, σ i.succ) k).injective
          simp [e,finSigmaSuccEquiv]
        rw [he]
        simp [g,tensorChartParameterMap,Algebra.TensorProduct.map_tmul]
    rw [hEq]
    exact ⟨(RingHom.Finite.tensorProductMap (hf 0) hf').comp (RingEquiv.finite _),
      (TensorProduct.map_injective_of_flat_flat (f 0).toLinearMap
        (tensorChartParameterMap B h).toLinearMap (hi 0) hi').comp e.injective⟩

end GonalityDensity

#print axioms GonalityDensity.tensorChartParameterMap_finite_injective
