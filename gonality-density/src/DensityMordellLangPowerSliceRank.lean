import DensityMordellLangPowerSliceBasis
import Mathlib.RingTheory.AlgebraTower
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Degree and scalar compatibility for the power cover of a cut quotient -/

namespace GonalityDensity

open MvPolynomial Finset Module
open scoped TensorProduct

variable {k σ τ : Type*} [Fintype σ]

section Ring

variable [CommRing k]

/-- The selected algebra structure uses the coordinatewise power map. -/
theorem powerSlice_algebraMap (e : σ ≃ τ) (a : σ → ℕ) :
    letI := powerSliceAlgebra (k := k) e a
    algebraMap (MvPolynomial σ k) (MvPolynomial τ k) = (powerSliceHom e a).toRingHom :=
  rfl

/-- An original coordinate becomes the corresponding power in the covered cut quotient. -/
@[simp]
theorem powerSlice_quotient_algebraMap_X (e : σ ≃ τ) (a : σ → ℕ)
    (I : Ideal (MvPolynomial σ k)) (i : σ) :
    letI := powerSliceAlgebra (k := k) e a
    let J := I.map (algebraMap (MvPolynomial σ k) (MvPolynomial τ k))
    algebraMap (MvPolynomial σ k ⧸ I) (MvPolynomial τ k ⧸ J) (Ideal.Quotient.mk I (X i)) =
      (Ideal.Quotient.mk J (X (e i))) ^ a i := by
  let := powerSliceAlgebra (k := k) e a
  intro J
  rw [Ideal.Quotient.algebraMap_quotient_map_quotient, ← map_pow]
  exact congrArg (Ideal.Quotient.mk J) (powerSliceHom_X e a i)

/-- The coefficient field or ring acts on the two cut quotients compatibly
with their power-cover algebra structure. -/
theorem powerSlice_quotient_scalarTower (e : σ ≃ τ) (a : σ → ℕ)
    (I : Ideal (MvPolynomial σ k)) :
    letI := powerSliceAlgebra (k := k) e a
    IsScalarTower k (MvPolynomial σ k ⧸ I)
      (MvPolynomial τ k ⧸ I.map (algebraMap (MvPolynomial σ k) (MvPolynomial τ k))) := by
  let := powerSliceAlgebra (k := k) e a
  let J := I.map (algebraMap (MvPolynomial σ k) (MvPolynomial τ k))
  constructor
  intro c b d
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective d
  change Ideal.Quotient.mk I (c • p) • Ideal.Quotient.mk J q =
    c • (Ideal.Quotient.mk I p • Ideal.Quotient.mk J q)
  rw [Ideal.Quotient.mk_smul_mk_quotient_map_quotient,
    Ideal.Quotient.mk_smul_mk_quotient_map_quotient]
  change Ideal.Quotient.mk J (powerSliceHom e a (c • p) * q) =
    Ideal.Quotient.mk J (c • (powerSliceHom e a p * q))
  rw [map_smul, smul_mul_assoc]

end Ring

/-- The cover of a finite cut quotient over a field is finite, and its
dimension multiplies by the product of the coordinate cover degrees.
This formula includes zero rings and nonreduced fibres. -/
theorem powerSlice_quotient_finite_finrank [Field k]
    (e : σ ≃ τ) {a : σ → ℕ} (ha : ∀ i, 0 < a i)
    (I : Ideal (MvPolynomial σ k)) [Module.Finite k (MvPolynomial σ k ⧸ I)] :
    letI := powerSliceAlgebra (k := k) e a
    let J := I.map (algebraMap (MvPolynomial σ k) (MvPolynomial τ k))
    Module.Finite k (MvPolynomial τ k ⧸ J) ∧
      Module.finrank k (MvPolynomial τ k ⧸ J) =
        Module.finrank k (MvPolynomial σ k ⧸ I) * ∏ i, a i := by
  classical
  let := powerSliceAlgebra (k := k) e a
  intro J
  let B := MvPolynomial σ k ⧸ I
  let D := MvPolynomial τ k ⧸ J
  let : IsScalarTower k B D := powerSlice_quotient_scalarTower e a I
  let b := (Module.finBasis k B).smulTower (powerSliceQuotientBasis e ha I)
  refine ⟨Module.Finite.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_prod, Fintype.card_fin, powerSliceBasis_card]

end GonalityDensity

#print axioms GonalityDensity.powerSlice_quotient_algebraMap_X
#print axioms GonalityDensity.powerSlice_quotient_scalarTower
#print axioms GonalityDensity.powerSlice_quotient_finite_finrank
