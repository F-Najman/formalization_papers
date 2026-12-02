import TauCeti.RingTheory.AdicCompletion.Extended
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Finite algebra base change to an adic completion

The usual linear equivalence between the completion of a finite module and
the tensor product with the base completion agrees with the multiplicative
map for a finite algebra.
-/

open scoped TensorProduct

namespace NajmanSupersingular.YOneModel

noncomputable section

universe u

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (I : Ideal A)

local notation "J" => I.map (algebraMap A B)
local notation "Ĉ" => AdicCompletion I A
local notation "D" => AdicCompletion J B

private theorem le_comap_extendedIdeal :
    I ≤ (J).comap (Algebra.ofId A B) := by
  change I ≤ (J).comap (algebraMap A B)
  exact Ideal.le_comap_map

private abbrev completionLeftAlgHom : Ĉ →ₐ[A] D :=
  AdicCompletion.mapₐ (Algebra.ofId A B) (le_comap_extendedIdeal I)

private abbrev completionRightAlgHom : B →ₐ[A] D :=
  IsScalarTower.toAlgHom A B D

/-- The map from the tensor product of the completed base and the original finite algebra
to the completion along the extended ideal. -/
def completionTensorAlgHom : (Ĉ ⊗[A] B) →ₐ[A] D :=
  Algebra.TensorProduct.lift (completionLeftAlgHom I) (completionRightAlgHom I)
    fun _ _ ↦ Commute.all _ _

private theorem completionLeft_mul_algebraMap (x : Ĉ) (b : B) :
    AdicCompletion.mapAlgebraMapLinearEquiv I B B (x • AdicCompletion.of I B b) =
      completionLeftAlgHom I x * algebraMap B D b := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [map_mul, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
  have h := AdicCompletion.evalₐ_mapₐ (Algebra.ofId A B) (le_comap_extendedIdeal I) n x
  rw [show AdicCompletion.evalₐ J n (completionLeftAlgHom I x) = _ from h]
  rw [← AdicCompletion.factor_eval_eq_evalₐ J _
    ((Ideal.smul_eq_mul _ _).trans_le Ideal.mul_le_left), AdicCompletion.eval_apply,
    AdicCompletion.val_mapAlgebraMapLinearEquiv]
  have hval : (x • AdicCompletion.of I B b).val n =
      AdicCompletion.evalₐ I n x • (AdicCompletion.of I B b).val n :=
    AdicCompletion.val_smul_eq_evalₐ_smul I n x _
  rw [hval]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [← ha]
  simp [← AdicCompletion.eval_apply, AdicCompletion.eval_of, Algebra.smul_def,
    ← Submodule.Quotient.mk_smul]
  change _ = Ideal.Quotient.mk (J ^ n) (algebraMap A B a) * _
  exact map_mul (Ideal.Quotient.mk (J ^ n)) _ _

variable [IsNoetherianRing A] [Module.Finite A B]

private theorem completionTensorAlgHom_bijective :
    Function.Bijective (completionTensorAlgHom I (B := B)) := by
  let L := AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I B
  let E := AdicCompletion.mapAlgebraMapLinearEquiv I B B
  have h : (completionTensorAlgHom I (B := B) : _ → _) = E ∘ L := by
    funext z
    induction z using TensorProduct.inductionOn with
    | tmul x b =>
      rw [Function.comp_apply, AdicCompletion.ofTensorProductEquivOfFiniteNoetherian_apply,
        AdicCompletion.ofTensorProduct_tmul, completionLeft_mul_algebraMap]
      simp [completionTensorAlgHom]
    | add z w hz hw => simp [hz, hw]
  rw [h]
  exact E.bijective.comp L.bijective

/-- Completion of a finite algebra over a Noetherian ring is tensor product with the completed base. -/
def completionTensorAlgEquiv : (Ĉ ⊗[A] B) ≃ₐ[A] D :=
  AlgEquiv.ofBijective (completionTensorAlgHom I) (completionTensorAlgHom_bijective I)

theorem completionTensorAlgEquiv_tmul (x : Ĉ) (b : B) :
    completionTensorAlgEquiv I (x ⊗ₜ[A] b) =
      completionLeftAlgHom I x * algebraMap B D b := by
  simp [completionTensorAlgEquiv, completionTensorAlgHom]

/-- The base-ring elements on the left tensor factor go to their canonical images in the
completed finite algebra. -/
theorem completionTensorAlgEquiv_of_tmul_one (a : A) :
    completionTensorAlgEquiv I (AdicCompletion.of I A a ⊗ₜ[A] (1 : B)) =
      AdicCompletion.of J B (algebraMap A B a) := by
  rw [completionTensorAlgEquiv_tmul, map_one, mul_one]
  exact AdicCompletion.mapₐ_of (Algebra.ofId A B) (le_comap_extendedIdeal I) a

#print axioms completionTensorAlgEquiv
#print axioms completionTensorAlgEquiv_of_tmul_one

end
end NajmanSupersingular.YOneModel
