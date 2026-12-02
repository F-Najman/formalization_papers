import DensityMordellLangActualProductParameterAlgebra
import DensityMordellLangFiniteTensorFractionDomain
import DensityMordellLangProductFunctionFieldGeneration
import Mathlib.RingTheory.Algebraic.Integral

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Cube

namespace GonalityDensity

open MvPolynomial
universe u v

variable {k : Type u} [Field k]
local notation "B" => Spec (CommRingCat.of k)

noncomputable def boxFactorCoordinate
    {n : ℕ} (X : Fin n → Over B) (U : ∀ i, (X i).left.Opens)
    (i : Fin n) (x : Sec (X i).hom (U i)) :
    Sec (∏ᶜ X).hom (finProductAffineBox n X U) :=
  pullA (X i).hom (∏ᶜ X).hom (Pi.π X i).left (Over.w (Pi.π X i))
    (finProductAffineBox_le X U i) x

noncomputable def boxParameterMap {n : ℕ}
    (X : Fin n → Over B) (U : ∀ i, (X i).left.Opens)
    {σ : Fin n → Type v} (f : ∀ i, MvPolynomial (σ i) k →ₐ[k] Sec (X i).hom (U i)) :
    MvPolynomial (Σ i, σ i) k →ₐ[k] Sec (∏ᶜ X).hom (finProductAffineBox n X U) :=
  MvPolynomial.aeval (fun x ↦ boxFactorCoordinate X U x.1 (f x.1 (MvPolynomial.X x.2)))

private theorem exists_boxTensorEquiv_compatible {n : ℕ}
    (X : Fin n → Over B) (U : ∀ i, (X i).left.Opens) (hU : ∀ i, IsAffineOpen (U i)) :
    let A (i : Fin n) := CommAlgCat.of k (Sec (X i).hom (U i))
    ∃ e : Sec (∏ᶜ X).hom (finProductAffineBox n X U) ≃ₐ[k] finFieldTensor k n A,
      ∀ i a, e (boxFactorCoordinate X U i a) = finFieldTensorInclude k n A i a := by
  intro A
  obtain ⟨_,ρ,hρ,hcoord⟩ := exists_injective_finProductAffineBox_to_tensor_factorwise
    n X U hU A (fun i ↦ AlgHom.id k (A i)) (fun _ ↦ fun _ _ h ↦ h)
  have hr : ρ.range = ⊤ := eq_top_of_finFieldTensorInclude_mem n A _ (fun i a ↦
    ⟨boxFactorCoordinate X U i a,hcoord i a⟩)
  have hsurj : Function.Surjective ρ := by
    intro x
    have hh : x ∈ ρ.range := by rw [hr]; trivial
    exact hh
  exact ⟨AlgEquiv.ofBijective ρ ⟨hρ,hsurj⟩,hcoord⟩

/-- Finite normalizations of the selected factors give an actual finite
dominant affine normalization of the product box. -/
theorem boxParameterMap_finite_injective {n : ℕ}
    (X : Fin n → Over B) (U : ∀ i, (X i).left.Opens) (hU : ∀ i, IsAffineOpen (U i))
    {σ : Fin n → Type v} (f : ∀ i, MvPolynomial (σ i) k →ₐ[k] Sec (X i).hom (U i))
    (hf : ∀ i, (f i).toRingHom.Finite) (hi : ∀ i, Function.Injective (f i)) :
    (boxParameterMap X U f).toRingHom.Finite ∧ Function.Injective (boxParameterMap X U f) := by
  let A (i : Fin n) := CommAlgCat.of k (Sec (X i).hom (U i))
  obtain ⟨e,he⟩ := exists_boxTensorEquiv_compatible X U hU
  have heq : e.toAlgHom.comp (boxParameterMap X U f) = tensorChartParameterMap A f := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,x⟩
    simp only [AlgHom.comp_apply, boxParameterMap, tensorChartParameterMap,
      MvPolynomial.aeval_X, AlgEquiv.toAlgHom_apply]
    exact he i _
  have heq' : boxParameterMap X U f = e.symm.toAlgHom.comp (tensorChartParameterMap A f) := by
    rw [← heq,← AlgHom.comp_assoc]
    simp
  obtain ⟨hfinite,hinj⟩ := tensorChartParameterMap_finite_injective A f hf hi
  rw [heq']
  exact ⟨(RingEquiv.finite _).comp hfinite,e.symm.injective.comp hinj⟩

/-- Pullbacks of any generating factor coordinate lists generate the actual
product chart algebra. -/
theorem adjoin_boxFactorCoordinates_eq_top {n : ℕ}
    (X : Fin n → Over B) (U : ∀ i, (X i).left.Opens) (hU : ∀ i, IsAffineOpen (U i))
    {σ : Fin n → Type v} (x : ∀ i, σ i → Sec (X i).hom (U i))
    (hx : ∀ i, Algebra.adjoin k (Set.range (x i)) = ⊤) :
    Algebra.adjoin k (Set.range (fun j : Σ i, σ i ↦ boxFactorCoordinate X U j.1 (x j.1 j.2))) = ⊤ := by
  let A (i : Fin n) := CommAlgCat.of k (Sec (X i).hom (U i))
  obtain ⟨e,he⟩ := exists_boxTensorEquiv_compatible X U hU
  let S := Algebra.adjoin k (Set.range (fun j : Σ i, σ i ↦ boxFactorCoordinate X U j.1 (x j.1 j.2)))
  have ht : S.map e.toAlgHom = ⊤ := by
    apply eq_top_of_finFieldTensorInclude_mem
    intro i a
    let Bᵢ := (S.map e.toAlgHom).comap (finFieldTensorInclude k n A i)
    have hB : Algebra.adjoin k (Set.range (x i)) ≤ Bᵢ := by
      apply Algebra.adjoin_le
      rintro _ ⟨j,rfl⟩
      change finFieldTensorInclude k n A i (x i j) ∈ S.map e.toAlgHom
      rw [← he i (x i j)]
      exact ⟨_,Algebra.subset_adjoin (Set.mem_range_self (⟨i,j⟩ : Σ i, σ i)),rfl⟩
    exact hB ((hx i).symm ▸ (show a ∈ (⊤ : Subalgebra k (A i)) by trivial))
  apply top_unique
  intro a _
  have hmem : e a ∈ S.map e.toAlgHom := by rw [ht]; trivial
  obtain ⟨b,hb,hb'⟩ := hmem
  exact (e.injective hb') ▸ hb

end GonalityDensity

#print axioms GonalityDensity.boxParameterMap_finite_injective
#print axioms GonalityDensity.adjoin_boxFactorCoordinates_eq_top
