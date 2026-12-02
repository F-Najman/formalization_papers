import DensityCubeProductBaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Segre
import TauCeti.AlgebraicGeometry.AbelianVariety.Basic

/-! # Projectivity of the actual product from a chosen finite projective embedding -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section ProductMap

variable {S X Y X' Y' : Scheme.{u}}
    {f : X ⟶ S} {g : Y ⟶ S} {f' : X' ⟶ S} {g' : Y' ⟶ S}
    (i : X ⟶ X') (j : Y ⟶ Y') (hi : i ≫ f' = f) (hj : j ≫ g' = g)

/-- The actual scheme map on the two chosen products induced by two maps over the base. -/
def cubeProductMap : pullback f g ⟶ pullback f' g' :=
  pullback.lift (pullback.fst f g ≫ i) (pullback.snd f g ≫ j)
    (by rw [Category.assoc, Category.assoc, hi, hj, pullback.condition])

@[reassoc (attr := simp)]
theorem cubeProductMap_fst :
    cubeProductMap i j hi hj ≫ pullback.fst f' g' = pullback.fst f g ≫ i :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem cubeProductMap_snd :
    cubeProductMap i j hi hj ≫ pullback.snd f' g' = pullback.snd f g ≫ j :=
  pullback.lift_snd _ _ _

/-- A product of closed immersions is a closed immersion, for the particular pullback
map whose coordinates are supplied by the two immersions. -/
theorem isClosedImmersion_cubeProductMap [IsClosedImmersion i] [IsClosedImmersion j] :
    IsClosedImmersion (cubeProductMap i j hi hj) := by
  let u := cubeBaseChangeMap g i hi
  let v := cubeBaseChangeMap f' j hj
  have hu : IsClosedImmersion u :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_cubeBaseChangeMap g i hi).flip
      inferInstance
  have hv : IsClosedImmersion v :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_cubeBaseChangeMap f' j hj).flip
      inferInstance
  have h : cubeProductMap i j hi hj =
      u ≫ (pullbackSymmetry f' g).hom ≫ v ≫ (pullbackSymmetry g' f').hom := by
    apply pullback.hom_ext <;> simp [u, v, pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd]
  rw [h]
  infer_instance

end ProductMap

section Polynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type u} [Field k] [Finite σ]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k))
    [IsClosedImmersion i]
    (hi : i ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) = f)

include hi in
/-- A polynomial closed embedding supplies projectivity over the prescribed field structure
map, without replacing the scheme. -/
theorem isProjectiveOver_of_polynomialClosedEmbedding :
    @Scheme.IsProjectiveOver k _ X ⟨f⟩ := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have : i.IsOver (Spec (.of k)) := ⟨hi⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion k i

include hi in
/-- The chosen double product, with its first projection as structure map, is projective via
the product of the given embedding and the native Segre closed immersion. -/
theorem isProjectiveOver_selfProduct_of_polynomialClosedEmbedding :
    @Scheme.IsProjectiveOver k _ (pullback f f) ⟨pullback.fst f f ≫ f⟩ := by
  let j := cubeProductMap i i hi hi
  let : (pullback f f).Over (Spec (.of k)) := ⟨pullback.fst f f ≫ f⟩
  have hJ : IsClosedImmersion j := isClosedImmersion_cubeProductMap i i hi hi
  let e := j ≫ Proj.segre (σ := σ) (τ := σ) k
  have : IsClosedImmersion e := inferInstanceAs (IsClosedImmersion (j ≫ Proj.segre (σ := σ) (τ := σ) k))
  have : e.IsOver (Spec (.of k)) := ⟨by
    change (j ≫ Proj.segre (σ := σ) (τ := σ) k) ≫
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (σ × σ) k) = pullback.fst f f ≫ f
    rw [Category.assoc, Proj.segre_toSpecCoeff, ← Category.assoc, cubeProductMap_fst,
      Category.assoc, hi]⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion k e

end Polynomial

#print axioms isClosedImmersion_cubeProductMap
#print axioms isProjectiveOver_of_polynomialClosedEmbedding
#print axioms isProjectiveOver_selfProduct_of_polynomialClosedEmbedding

end
end GonalityDensity
