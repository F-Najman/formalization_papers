import DensityMordellLangActualBoxParameterProjection
import DensityMordellLangFiniteChartFractionField

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Cube

namespace GonalityDensity

open MvPolynomial
universe u v

set_option maxHeartbeats 850000

variable {k : Type u} [Field k]
local notation "B" => Spec (CommRingCat.of k)

attribute [local instance] FractionRing.liftAlgebra

/-- The selected finite polynomial normalization with any chosen ordering
of its parameter coordinates. -/
noncomputable def reindexedBoxParameterMap {n N : ℕ}
    (X : Fin n → Over B) (U : ∀ i, (X i).left.Opens)
    {r : Fin n → Type v} (index : Fin N ≃ (Σ i, r i))
    (f : ∀ i, MvPolynomial (r i) k →ₐ[k] Sec (X i).hom (U i)) :
    MvPolynomial (Fin N) k →ₐ[k] Sec (∏ᶜ X).hom (finProductAffineBox n X U) :=
  (boxParameterMap X U f).comp (MvPolynomial.renameEquiv k index).toAlgHom

theorem reindexedBoxParameterMap_X {n N : ℕ}
    (X : Fin n → Over B) (U : ∀ i, (X i).left.Opens)
    {r : Fin n → Type v} (index : Fin N ≃ (Σ i, r i))
    (f : ∀ i, MvPolynomial (r i) k →ₐ[k] Sec (X i).hom (U i)) (j : Fin N) :
    reindexedBoxParameterMap X U index f (MvPolynomial.X j) =
      boxFactorCoordinate X U (index j).1 (f (index j).1 (MvPolynomial.X (index j).2)) := by
  simp [reindexedBoxParameterMap,boxParameterMap]

set_option backward.isDefEq.respectTransparency false in
theorem reindexedBoxParameterMap_finite_injective {n N : ℕ}
    (X : Fin n → Over B) (U : ∀ i, (X i).left.Opens) (hU : ∀ i, IsAffineOpen (U i))
    {r : Fin n → Type v} (index : Fin N ≃ (Σ i, r i))
    (f : ∀ i, MvPolynomial (r i) k →ₐ[k] Sec (X i).hom (U i))
    (hf : ∀ i, (f i).toRingHom.Finite) (hi : ∀ i, Function.Injective (f i)) :
    (reindexedBoxParameterMap X U index f).toRingHom.Finite ∧
      Function.Injective (reindexedBoxParameterMap X U index f) := by
  obtain ⟨hfinite,hinj⟩ := boxParameterMap_finite_injective X U hU f hf hi
  let e := MvPolynomial.renameEquiv k index
  unfold reindexedBoxParameterMap
  refine ⟨?_,hinj.comp e.injective⟩
  exact hfinite.comp e.toRingEquiv.finite

/-- The function field required by the denominator-free projection
is the fraction field of the actual affine product chart. -/
theorem finite_functionField_reindexedBox {n N : ℕ}
    (X : Fin n → Over B) (U : ∀ i, (X i).left.Opens) (hU : ∀ i, IsAffineOpen (U i))
    [IsDomain (Sec (∏ᶜ X).hom (finProductAffineBox n X U))]
    {r : Fin n → Type v} (index : Fin N ≃ (Σ i, r i))
    (f : ∀ i, MvPolynomial (r i) k →ₐ[k] Sec (X i).hom (U i))
    (hf : ∀ i, (f i).toRingHom.Finite) (hi : ∀ i, Function.Injective (f i))
    {σ : Fin n → Type u} (x : ∀ i, σ i → Sec (X i).hom (U i))
    (hx : ∀ i, Algebra.adjoin k (Set.range (x i)) = ⊤) :
    let R := MvPolynomial (Fin N) k
    let A := Sec (∏ᶜ X).hom (finProductAffineBox n X U)
    let g := reindexedBoxParameterMap X U index f
    let h := (reindexedBoxParameterMap_finite_injective X U hU index f hf hi).2
    letI : Algebra R A := g.toRingHom.toAlgebra
    letI : Module.IsTorsionFree R A := Module.isTorsionFree_iff_algebraMap_injective.mpr h
    let K := FractionRing R
    let L := FractionRing A
    Module.Finite K L ∧ Algebra.adjoin K (Set.range (fun j : Σ i, σ i ↦
      algebraMap A L (boxFactorCoordinate X U j.1 (x j.1 j.2)))) = ⊤ := by
  intro R A g h K L
  exact finite_fractionField_of_chartProjection g
    (reindexedBoxParameterMap_finite_injective X U hU index f hf hi).1 h _
    (adjoin_boxFactorCoordinates_eq_top X U hU x hx)

end GonalityDensity

#print axioms GonalityDensity.reindexedBoxParameterMap_X
#print axioms GonalityDensity.finite_functionField_reindexedBox
