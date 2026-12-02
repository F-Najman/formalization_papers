import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.Algebra.TensorProduct.BaseChange

/-! # Flat base change of the affine invariant quotient -/
open scoped TensorProduct

namespace Theorem13
noncomputable section

variable {R A S T G : Type} [CommRing R] [CommRing A] [CommRing S] [CommRing T]
  [Algebra R A] [Algebra R S] [Algebra A S] [Algebra R T] [IsScalarTower R A S]
  [Group G] [Finite G] [MulSemiringAction G S] [SMulCommClass G R S]
  [SMulCommClass G A S] [Algebra.IsInvariant A S G]

local notation "f" => (IsScalarTower.toAlgHom R A S)
local notation "σ" g => (MulSemiringAction.toAlgHom R S g)
local notation "fT" => (Algebra.TensorProduct.map (AlgHom.id R T) f)

/-- A finite group invariant ring commutes with flat extension of the coefficient ring,
without any invertibility requirement on the group order. -/
theorem mem_range_invariant_baseChange_iff [Module.Flat R T] (z : T ⊗[R] S) :
    z ∈ Set.range fT ↔
      ∀ g : G, Algebra.TensorProduct.map (AlgHom.id R T) (σ g) z = z := by
  classical
  let d : S →ₗ[R] G → S := LinearMap.pi fun g ↦ (σ g).toLinearMap - LinearMap.id
  have hd : Function.Exact (f).toLinearMap d := by
    intro x
    change d x = 0 ↔ x ∈ Set.range (algebraMap A S)
    have h : d x = 0 ↔ ∀ g : G, g • x = x := by
      refine ⟨fun h g ↦ ?_, fun h ↦ funext fun g ↦ ?_⟩
      · exact sub_eq_zero.mp (congrFun h g)
      · exact sub_eq_zero.mpr (h g)
    rw [h]
    exact ⟨Algebra.IsInvariant.isInvariant (A := A) (B := S) (G := G) x,
      fun ⟨a, ha⟩ g ↦ ha ▸ (MulSemiringAction.toAlgHom A S g).commutes a⟩
  have he := Module.Flat.lTensor_exact T hd
  have hf : (f).toLinearMap.lTensor T = (fT).toLinearMap := by
    ext x y
    rfl
  change z ∈ Set.range (fT).toLinearMap ↔ _
  rw [← hf, ← he z]
  letI : Fintype G := Fintype.ofFinite G
  let E := TensorProduct.piRight R R T (fun _ : G ↦ S)
  have heval (g : G) :
      LinearMap.proj g ∘ₗ E.toLinearMap ∘ₗ d.lTensor T =
        (Algebra.TensorProduct.map (AlgHom.id R T) (σ g)).toLinearMap - LinearMap.id := by
    apply TensorProduct.ext'
    intro a b
    change a ⊗ₜ[R] ((σ g) b - b) = a ⊗ₜ[R] (σ g) b - a ⊗ₜ[R] b
    exact TensorProduct.tmul_sub _ _ _
  rw [← E.injective.eq_iff, map_zero]
  refine ⟨fun h g ↦ ?_, fun h ↦ funext fun g ↦ ?_⟩
  · have H := congrFun h g
    change (LinearMap.proj g ∘ₗ E.toLinearMap ∘ₗ d.lTensor T) z = 0 at H
    rw [heval, LinearMap.sub_apply, LinearMap.id_apply] at H
    exact sub_eq_zero.mp H
  · change (LinearMap.proj g ∘ₗ E.toLinearMap ∘ₗ d.lTensor T) z = 0
    rw [heval, LinearMap.sub_apply, LinearMap.id_apply]
    exact sub_eq_zero.mpr (h g)

/-- Flat base change preserves faithfulness of the invariant algebra inclusion. -/
theorem invariant_baseChange_injective [Module.Flat R T] [FaithfulSMul A S] :
    Function.Injective fT := by
  have hf : (f).toLinearMap.lTensor T = (fT).toLinearMap := by
    ext x y
    rfl
  change Function.Injective (fT).toLinearMap
  rw [← hf]
  exact Module.Flat.lTensor_preserves_injective_linearMap (f).toLinearMap (FaithfulSMul.algebraMap_injective A S)

/-- The flat base change of the invariant algebra is the fixed ring of the base-changed action. -/
def invariant_baseChange_equiv [Module.Flat R T] [FaithfulSMul A S] :
    letI := Algebra.TensorProduct.rightMulSemiringAction (K := R) T S G
    (T ⊗[R] A) ≃+* FixedPoints.subring (T ⊗[R] S) G := by
  letI := Algebra.TensorProduct.rightMulSemiringAction (K := R) T S G
  have he (z : T ⊗[R] S) : z ∈ Set.range fT ↔ z ∈ FixedPoints.subring (T ⊗[R] S) G := by
    rw [mem_range_invariant_baseChange_iff (G := G), FixedPoints.mem_subring]
    rfl
  let F := (fT).toRingHom.codRestrict _ (fun z ↦ (he _).mp ⟨z, rfl⟩)
  refine RingEquiv.ofBijective F ⟨fun x y h ↦ invariant_baseChange_injective
    (congrArg Subtype.val h), ?_⟩
  intro z
  obtain ⟨a, ha⟩ := (he z.val).mpr z.property
  exact ⟨a, Subtype.ext ha⟩

@[simp] theorem invariant_baseChange_equiv_val [Module.Flat R T] [FaithfulSMul A S]
    (x : T ⊗[R] A) :
    letI := Algebra.TensorProduct.rightMulSemiringAction (K := R) T S G
    ((invariant_baseChange_equiv (G := G) x :
      FixedPoints.subring (T ⊗[R] S) G) : T ⊗[R] S) = fT x := rfl

/-- The base-changed action fixes the image of the base-changed invariant algebra. -/
theorem invariant_baseChange_smulCommClass [Module.Flat R T] :
    letI := Algebra.TensorProduct.rightMulSemiringAction (K := R) T S G
    letI := (fT).toRingHom.toAlgebra
    SMulCommClass G (T ⊗[R] A) (T ⊗[R] S) := by
  letI := Algebra.TensorProduct.rightMulSemiringAction (K := R) T S G
  letI := (fT).toRingHom.toAlgebra
  refine ⟨fun g a b ↦ ?_⟩
  have ha := (mem_range_invariant_baseChange_iff (G := G) (fT a)).mp ⟨a, rfl⟩ g
  change g • (fT a * b) = fT a * (g • b)
  rw [smul_mul']
  exact congrArg (· * (g • b)) ha

/-- The base-changed algebra inclusion still realizes the invariant ring. -/
theorem invariant_baseChange_isInvariant [Module.Flat R T] :
    letI := Algebra.TensorProduct.rightMulSemiringAction (K := R) T S G
    letI := (fT).toRingHom.toAlgebra
    Algebra.IsInvariant (T ⊗[R] A) (T ⊗[R] S) G := by
  letI := Algebra.TensorProduct.rightMulSemiringAction (K := R) T S G
  letI := (fT).toRingHom.toAlgebra
  exact ⟨fun z hz ↦ (mem_range_invariant_baseChange_iff (G := G) z).mpr hz⟩

#print axioms mem_range_invariant_baseChange_iff
#print axioms invariant_baseChange_injective
#print axioms invariant_baseChange_equiv
#print axioms invariant_baseChange_isInvariant
end
end Theorem13
