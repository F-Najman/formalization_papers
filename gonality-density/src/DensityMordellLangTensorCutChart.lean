import DensityMordellLangIsolatedDeformation
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Regular.Flat

/-! # The entire inverse image of a local intersection under a finite free cover -/

namespace GonalityDensity

open TensorProduct Algebra.TensorProduct
open scoped TensorProduct

variable {R S L : Type*} [CommRing R] [CommRing S] [CommRing L] [Algebra R S] [Algebra R L]

/-- Pulling a chart back along a cover leaves the two extensions of every
base ideal equal, whether one extends through the chart or through the cover. -/
theorem tensor_chart_cut_ideal (I : Ideal R) :
    (I.map (algebraMap R S)).map (includeRight (R := R) (A := L)) =
      (I.map (algebraMap R L)).map (algebraMap L (L ⊗[R] S)) := by
  change (I.map (algebraMap R S)).map (includeRight (R := R) (A := L)).toRingHom = _
  rw [Ideal.map_map, Ideal.map_map]
  apply congrArg (fun h : R →+* L ⊗[R] S ↦ I.map h)
  apply RingHom.ext
  intro r
  exact ((includeRight (R := R) (A := L) (B := S)).commutes r).trans
    (IsScalarTower.algebraMap_apply R L (L ⊗[R] S) r)

/-- If cover polynomials generate a chart on the base, their pullbacks
generate its entire inverse image, including a fibre with several closed points. -/
theorem tensor_chart_polynomials_surjective (J : Ideal L)
    (h : Function.Surjective (algebraMap R (L ⧸ J))) :
    let U := L ⊗[R] S
    let Q := J.map (algebraMap L U)
    Function.Surjective ((Ideal.Quotient.mk Q).comp (includeRight (R := R) (A := L)).toRingHom) := by
  intro U Q
  let e := Algebra.TensorProduct.quotientTensorEquiv (R := R) L S L J
  have he := (Algebra.TensorProduct.includeRight_surjective S h)
  intro z
  obtain ⟨y,hy⟩ := e.surjective z
  obtain ⟨x,hx⟩ := he y
  exact ⟨x, (congrArg e hx).trans hy⟩

/-- A finite free cover pulls a finite local intersection algebra back
to a finite algebra over the ground field, with an explicit basis and exact
dimension over the local intersection algebra. -/
theorem tensor_chart_cover_finite {k ι : Type*} [Field k] [Fintype ι]
    [Algebra k R] [Algebra k L] [IsScalarTower k R L]
    (J : Ideal L) (b : Module.Basis ι R S) [Module.Finite k (L ⧸ J)] :
    let A := L ⧸ J
    let U := L ⊗[R] S
    let Q := J.map (algebraMap L U)
    let e := Algebra.TensorProduct.quotientTensorEquiv (R := R) L S L J
    Module.Finite k (U ⧸ Q) ∧ Module.finrank k (U ⧸ Q) =
      Module.finrank k A * Fintype.card ι := by
  intro A U Q e
  let b' := b.baseChange A
  have : Module.Free A (A ⊗[R] S) := Module.Free.of_basis b'
  have : Module.Finite A (A ⊗[R] S) := Module.Finite.of_basis b'
  have : Module.Finite k (A ⊗[R] S) := Module.Finite.trans A _
  let eqv := e.toLinearEquiv.restrictScalars k
  refine ⟨Module.Finite.equiv eqv, ?_⟩
  rw [← eqv.finrank_eq, Module.finrank_eq_card_basis ((Module.finBasis k A).smulTower b'),
    Fintype.card_prod, Fintype.card_fin]

/-- The locally regular cut sequence remains regular after pulling the
chart back along a finite free cover. -/
theorem tensor_chart_weakly_regular {ι : Type*} (b : Module.Basis ι R S)
    (rs : List L) (h : RingTheory.Sequence.IsWeaklyRegular L rs) :
    RingTheory.Sequence.IsWeaklyRegular (L ⊗[R] S) (rs.map (algebraMap L (L ⊗[R] S))) := by
  have : Module.Free L (L ⊗[R] S) := Module.Free.of_basis (b.baseChange L)
  exact h.of_flat

end GonalityDensity

#print axioms GonalityDensity.tensor_chart_cover_finite
#print axioms GonalityDensity.tensor_chart_polynomials_surjective
#print axioms GonalityDensity.tensor_chart_weakly_regular
