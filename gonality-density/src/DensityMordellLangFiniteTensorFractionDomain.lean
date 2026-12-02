import DensityMordellLangAffineProductFieldTensor
import TauCeti.RingTheory.TensorProduct.IsDomain

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Cube
open scoped TensorProduct

namespace GonalityDensity
universe u

variable {k : Type u} [Field k]

/-- Passing separately to factor fraction fields preserves integrality of
the ordered tensor algebra. The last tensor factor is kept fixed. -/
theorem isDomain_finFieldTensor_fraction_with_right
    (n : ℕ) (A K : Fin n → CommAlgCat.{u} k)
    [∀ i, Algebra (A i) (K i)] [∀ i, IsScalarTower k (A i) (K i)]
    [∀ i, IsFractionRing (A i) (K i)]
    (B : Type u) [CommRing B] [Algebra k B]
    [IsDomain ((finFieldTensor k n A) ⊗[k] B)] :
    IsDomain ((finFieldTensor k n K) ⊗[k] B) := by
  induction n generalizing B with
  | zero => exact ‹IsDomain ((finFieldTensor k 0 A) ⊗[k] B)›
  | succ n ih =>
    let A' := finFieldTensor k n (fun i => A i.succ)
    let K' := finFieldTensor k n (fun i => K i.succ)
    have : IsDomain ((A 0 ⊗[k] A') ⊗[k] B) := ‹IsDomain ((finFieldTensor k (n + 1) A) ⊗[k] B)›
    let eA : ((A 0 ⊗[k] A') ⊗[k] B) ≃ₐ[k] A' ⊗[k] (A 0 ⊗[k] B) :=
      (Algebra.TensorProduct.congr (Algebra.TensorProduct.comm k (A 0) A')
        (AlgEquiv.refl : B ≃ₐ[k] B)).trans (Algebra.TensorProduct.assoc k k k A' (A 0) B)
    have : IsDomain (A' ⊗[k] (A 0 ⊗[k] B)) := eA.symm.toMulEquiv.isDomain
    have : IsDomain (K' ⊗[k] (A 0 ⊗[k] B)) :=
      ih (fun i => A i.succ) (fun i => K i.succ) (A 0 ⊗[k] B)
    let eMid : ((A 0 ⊗[k] K') ⊗[k] B) ≃ₐ[k] K' ⊗[k] (A 0 ⊗[k] B) :=
      (Algebra.TensorProduct.congr (Algebra.TensorProduct.comm k (A 0) K')
        (AlgEquiv.refl : B ≃ₐ[k] B)).trans (Algebra.TensorProduct.assoc k k k K' (A 0) B)
    let eMid' : ((A 0 ⊗[k] K') ⊗[k] B) ≃ₐ[k] A 0 ⊗[k] (K' ⊗[k] B) :=
      Algebra.TensorProduct.assoc k k k (A 0) K' B
    have : IsDomain (A 0 ⊗[k] (K' ⊗[k] B)) := (eMid'.symm.trans eMid).toMulEquiv.isDomain
    have : IsDomain (K 0 ⊗[k] (K' ⊗[k] B)) :=
      TauCeti.isDomain_tensorProduct_of_isLocalization (nonZeroDivisors (A 0)) le_rfl (K 0) _
    exact (Algebra.TensorProduct.assoc k k k (K 0) K' B).toMulEquiv.isDomain

/-- The tensor of the factor fraction fields is a domain whenever the
corresponding tensor of the affine chart algebras is a domain. -/
theorem isDomain_finFieldTensor_fraction
    (n : ℕ) (A K : Fin n → CommAlgCat.{u} k)
    [∀ i, Algebra (A i) (K i)] [∀ i, IsScalarTower k (A i) (K i)]
    [∀ i, IsFractionRing (A i) (K i)] [IsDomain (finFieldTensor k n A)] :
    IsDomain (finFieldTensor k n K) := by
  let eA := Algebra.TensorProduct.rid k k (finFieldTensor k n A)
  have : IsDomain (finFieldTensor k n A ⊗[k] k) := eA.toMulEquiv.isDomain
  have := isDomain_finFieldTensor_fraction_with_right n A K k
  exact (Algebra.TensorProduct.rid k k (finFieldTensor k n K)).symm.toMulEquiv.isDomain


/-- If a subalgebra contains every factor, it contains the whole finite
tensor product. -/
theorem eq_top_of_finFieldTensorInclude_mem (n : ℕ) (A : Fin n → CommAlgCat.{u} k)
    (S : Subalgebra k (finFieldTensor k n A))
    (hS : ∀ i a, finFieldTensorInclude k n A i a ∈ S) : S = ⊤ := by
  induction n with
  | zero =>
    apply top_unique
    intro x _
    exact S.algebraMap_mem x
  | succ n ih =>
    let T := finFieldTensor k n (fun i => A i.succ)
    change Subalgebra k (A 0 ⊗[k] T) at S
    let l : A 0 →ₐ[k] A 0 ⊗[k] T := Algebra.TensorProduct.includeLeft
    let r : T →ₐ[k] A 0 ⊗[k] T := Algebra.TensorProduct.includeRight
    have hr : S.comap r = ⊤ := by
      apply ih
      intro i a
      exact hS i.succ a
    have hright (t : T) : r t ∈ S := by
      change t ∈ S.comap r
      rw [hr]
      trivial
    suffices ∀ x : A 0 ⊗[k] T, x ∈ S from top_unique fun x _ => this x
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a t =>
      have hleft : l a ∈ S := hS 0 a
      have hm := S.mul_mem hleft (hright t)
      simpa only [l, r, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using hm
    | add x y hx hy => exact S.add_mem hx hy


set_option backward.isDefEq.respectTransparency false in
/-- Sections on a finite product affine box are exactly the ordered tensor
of the factor chart algebras. -/
theorem exists_finProductAffineBox_to_chartTensor_equiv
    (n : ℕ) (X : Fin n → Over (Spec (CommRingCat.of k)))
    (U : ∀ i, (X i).left.Opens) (hU : ∀ i, IsAffineOpen (U i)) :
    Nonempty (Sec (∏ᶜ X).hom (finProductAffineBox n X U) ≃ₐ[k]
      finFieldTensor k n (fun i => CommAlgCat.of k (Sec (X i).hom (U i)))) := by
  let A (i : Fin n) := CommAlgCat.of k (Sec (X i).hom (U i))
  obtain ⟨_, ρ, hρ, hFactor⟩ := exists_injective_finProductAffineBox_to_tensor_factorwise
    n X U hU A (fun i => AlgHom.id k (A i)) (fun _ => fun _ _ h => h)
  have hr : ρ.range = ⊤ := by
    apply eq_top_of_finFieldTensorInclude_mem
    intro i a
    refine ⟨pullA (X i).hom (∏ᶜ X).hom (Pi.π X i).left (Over.w (Pi.π X i))
      (finProductAffineBox_le X U i) a, ?_⟩
    exact hFactor i a
  refine ⟨AlgEquiv.ofBijective ρ ⟨hρ, fun a => ?_⟩⟩
  have ha : a ∈ ρ.range := by rw [hr]; trivial
  exact ha

set_option backward.isDefEq.respectTransparency false in
/-- A nonempty affine box of an integral product yields a faithful field
receiver for the tensor of the fraction fields of the factor charts. -/
theorem isDomain_finFieldTensor_affineBox_factorFraction
    (n : ℕ) (X : Fin n → Over (Spec (CommRingCat.of k)))
    [IsIntegral (∏ᶜ X).left]
    (U : ∀ i, (X i).left.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hne : Nonempty (finProductAffineBox n X U))
    (K : Fin n → CommAlgCat.{u} k)
    [∀ i, Algebra (Sec (X i).hom (U i)) (K i)]
    [∀ i, IsScalarTower k (Sec (X i).hom (U i)) (K i)]
    [∀ i, IsFractionRing (Sec (X i).hom (U i)) (K i)] :
    IsDomain (finFieldTensor k n K) := by
  let A (i : Fin n) := CommAlgCat.of k (Sec (X i).hom (U i))
  obtain ⟨e⟩ := exists_finProductAffineBox_to_chartTensor_equiv n X U hU
  have : Nonempty (finProductAffineBox n X U) := hne
  have : IsDomain (Sec (∏ᶜ X).hom (finProductAffineBox n X U)) :=
    IsIntegral.component_integral _
  have : IsDomain (finFieldTensor k n A) := e.symm.toMulEquiv.isDomain
  exact isDomain_finFieldTensor_fraction n A K

end GonalityDensity

#print axioms GonalityDensity.isDomain_finFieldTensor_fraction

#print axioms GonalityDensity.isDomain_finFieldTensor_affineBox_factorFraction
