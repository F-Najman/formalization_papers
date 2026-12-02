import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Finite free changes of coefficients for the Tate disk

The map sending a power series and a constant to their product identifies the
scalar extension of the formal disk with the formal disk over the new coefficients.
-/

open scoped PowerSeries TensorProduct
open PowerSeries

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]

/-- The algebra on power series associated to coefficientwise extension. -/
abbrev tateCoefficientPowerSeriesAlgebra : Algebra A⟦X⟧ B⟦X⟧ :=
  (PowerSeries.map (algebraMap A B)).toAlgebra

local instance tateCoefficientPowerSeriesAlgebra' : Algebra A⟦X⟧ B⟦X⟧ :=
  tateCoefficientPowerSeriesAlgebra A B

/-- The comparison on the formal disk, before proving it is bijective. -/
def tateCoefficientPowerSeriesHom : (A⟦X⟧ ⊗[A] B) →ₐ[A] B⟦X⟧ :=
  Algebra.TensorProduct.lift (PowerSeries.mapAlgHom (Algebra.ofId A B))
    (IsScalarTower.toAlgHom A B B⟦X⟧) fun _ _ ↦ Commute.all _ _

@[simp] theorem tateCoefficientPowerSeriesHom_tmul (f : A⟦X⟧) (b : B) :
    tateCoefficientPowerSeriesHom A B (f ⊗ₜ[A] b) =
      PowerSeries.map (algebraMap A B) f * C b := rfl

variable {ι : Type*} [Fintype ι]

private def powerSeriesCoeffInBasis (b : Module.Basis ι A B) (i : ι) (f : B⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun n ↦ b.equivFun (coeff n f) i

private theorem coeff_powerSeriesCoeffInBasis (b : Module.Basis ι A B) (i : ι) (f : B⟦X⟧) (n : ℕ) :
    coeff n (powerSeriesCoeffInBasis A B b i f) = b.equivFun (coeff n f) i :=
  coeff_mk _ _

private def powerSeriesCoeffAssembly (b : Module.Basis ι A B) (f : B⟦X⟧) :
    A⟦X⟧ ⊗[A] B :=
  ∑ i, powerSeriesCoeffInBasis A B b i f ⊗ₜ[A] b i

private theorem powerSeriesCoeffAssembly_zero (b : Module.Basis ι A B) :
    powerSeriesCoeffAssembly A B b 0 = 0 := by
  classical
  have h (i : ι) : powerSeriesCoeffInBasis A B b i (0 : B⟦X⟧) = 0 := by
    apply PowerSeries.ext
    intro n
    simp [coeff_powerSeriesCoeffInBasis]
  simp [powerSeriesCoeffAssembly, h]

private theorem powerSeriesCoeffAssembly_add (b : Module.Basis ι A B) (f g : B⟦X⟧) :
    powerSeriesCoeffAssembly A B b (f + g) =
      powerSeriesCoeffAssembly A B b f + powerSeriesCoeffAssembly A B b g := by
  classical
  have h (i : ι) : powerSeriesCoeffInBasis A B b i (f + g) =
      powerSeriesCoeffInBasis A B b i f + powerSeriesCoeffInBasis A B b i g := by
    apply PowerSeries.ext
    intro n
    simp [coeff_powerSeriesCoeffInBasis]
  simp [powerSeriesCoeffAssembly, h, TensorProduct.add_tmul, Finset.sum_add_distrib]

private theorem powerSeriesCoeffAssembly_rightInverse (b : Module.Basis ι A B) (f : B⟦X⟧) :
    tateCoefficientPowerSeriesHom A B (powerSeriesCoeffAssembly A B b f) = f := by
  classical
  apply PowerSeries.ext
  intro n
  rw [powerSeriesCoeffAssembly, map_sum, map_sum]
  simp only [tateCoefficientPowerSeriesHom_tmul, coeff_mul_C, coeff_map,
    coeff_powerSeriesCoeffInBasis, ← Algebra.smul_def]
  exact b.sum_equivFun (coeff n f)

private theorem powerSeriesCoeffAssembly_leftInverse (b : Module.Basis ι A B) (z : A⟦X⟧ ⊗[A] B) :
    powerSeriesCoeffAssembly A B b (tateCoefficientPowerSeriesHom A B z) = z := by
  classical
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp [powerSeriesCoeffAssembly_add, hz, hw]
  | tmul f x =>
      have h (i : ι) : powerSeriesCoeffInBasis A B b i (PowerSeries.map (algebraMap A B) f * C x) =
          C (b.equivFun x i) * f := by
        apply PowerSeries.ext
        intro n
        rw [coeff_powerSeriesCoeffInBasis, coeff_mul_C, coeff_map, coeff_C_mul, ← Algebra.smul_def]
        simp only [map_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_comm _ _
      rw [tateCoefficientPowerSeriesHom_tmul, powerSeriesCoeffAssembly]
      simp only [h]
      conv_rhs => rw [← b.sum_equivFun x, TensorProduct.tmul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← TensorProduct.smul_tmul, Algebra.smul_def]
      rfl

/-- A finite free extension commutes with forming the formal power-series disk. -/
def tateCoefficientPowerSeriesEquiv [Module.Free A B] [Module.Finite A B] :
    (A⟦X⟧ ⊗[A] B) ≃ₐ[A] B⟦X⟧ := by
  classical
  let b := Module.Free.chooseBasis A B
  letI : Fintype (Module.Free.ChooseBasisIndex A B) := Fintype.ofFinite _
  have hl : Function.LeftInverse (powerSeriesCoeffAssembly A B b)
      (tateCoefficientPowerSeriesHom A B) := powerSeriesCoeffAssembly_leftInverse A B b
  have hr : Function.RightInverse (powerSeriesCoeffAssembly A B b)
      (tateCoefficientPowerSeriesHom A B) := powerSeriesCoeffAssembly_rightInverse A B b
  exact AlgEquiv.ofBijective _ ⟨hl.injective, hr.surjective⟩

@[simp] theorem tateCoefficientPowerSeriesEquiv_tmul [Module.Free A B] [Module.Finite A B]
    (f : A⟦X⟧) (b : B) :
    tateCoefficientPowerSeriesEquiv A B (f ⊗ₜ[A] b) = PowerSeries.map (algebraMap A B) f * C b := by
  change tateCoefficientPowerSeriesHom A B (f ⊗ₜ[A] b) = _
  exact tateCoefficientPowerSeriesHom_tmul A B f b

/-- The scalar-extension equivalence respects the original formal disk. -/
def tateCoefficientPowerSeriesEquivOverDisk [Module.Free A B] [Module.Finite A B] :
    (A⟦X⟧ ⊗[A] B) ≃ₐ[A⟦X⟧] B⟦X⟧ where
  __ := (tateCoefficientPowerSeriesEquiv A B).toRingEquiv
  commutes' f := by
    change tateCoefficientPowerSeriesEquiv A B (f ⊗ₜ[A] (1 : B)) = _
    rw [tateCoefficientPowerSeriesEquiv_tmul, map_one, mul_one]
    rfl

#print axioms tateCoefficientPowerSeriesEquiv
#print axioms tateCoefficientPowerSeriesEquiv_tmul
#print axioms tateCoefficientPowerSeriesEquivOverDisk

end
end NajmanSupersingular.YOneModel
