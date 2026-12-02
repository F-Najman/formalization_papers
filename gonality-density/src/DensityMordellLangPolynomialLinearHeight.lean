import DensityMordellLangFiniteProjectiveMorphisms
import DensityMordellLangProjectiveCoordinates
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoordinateMap
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# The height comparison for polynomial and linear projective coordinates
-/

open AlgebraicGeometry CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace GonalityDensity

noncomputable section

universe u

variable (k σ : Type u) [Field k] [Fintype σ] [DecidableEq σ]

local notation "pgrad" => MvPolynomial.homogeneousSubmodule σ k
local notation "sgrad" => homogeneousSubmodule k (σ → k)
local notation "basis" => Pi.basisFun k σ
local notation "basisEquiv" => _root_.SymmetricAlgebra.equivMvPolynomial basis
local notation "B" => Spec (CommRingCat.of k)

attribute [local instance] MvPolynomial.gradedAlgebra

private def symmetricPolynomialGradedHom : sgrad →+*ᵍ pgrad where
  toRingHom := (basisEquiv).toRingHom
  map_mem {n} {x} hx := (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    ((_root_.SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff k (σ → k) basis n x).mpr hx)

/-- Comparison from polynomial projective space to the native linear
projective space whose standard basis is indexed by the same coordinates. -/
def polynomialProjToLinear : Proj pgrad ⟶ Proj sgrad :=
  Proj.map (symmetricPolynomialGradedHom k σ)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (basisEquiv).surjective)

theorem isClosedImmersion_polynomialProjToLinear : IsClosedImmersion (polynomialProjToLinear k σ) :=
  Proj.isClosedImmersion_map _ _ (basisEquiv).surjective

set_option backward.isDefEq.respectTransparency false in
theorem polynomialProjToLinear_over :
    polynomialProjToLinear k σ ≫ projToSpec k (σ → k) = Proj.toSpecCoeff pgrad := by
  rw [polynomialProjToLinear, projToSpec_def, ← Proj.toSpecCoeff_def]
  apply Proj.map_toSpecCoeff
  intro r
  apply Subtype.ext
  exact (basisEquiv).commutes r

private theorem mkPolynomialEval_comp_basisEquiv (v : σ → k) :
    (MvPolynomial.eval v).comp (symmetricPolynomialGradedHom k σ).toRingHom =
      (projEval v : _root_.SymmetricAlgebra k (σ → k) →+* k) := by
  have h : (MvPolynomial.aeval v).comp (basisEquiv).toAlgHom = projEval v := by
    apply _root_.SymmetricAlgebra.algHom_ext
    apply Module.Basis.ext basis
    intro i
    change (MvPolynomial.aeval v)
      (basisEquiv (_root_.SymmetricAlgebra.ι k (σ → k) (basis i))) =
        projEval v (_root_.SymmetricAlgebra.ι k (σ → k) (basis i))
    rw [_root_.SymmetricAlgebra.equivMvPolynomial_ι_apply, MvPolynomial.aeval_X,
      Pi.basisFun_apply, ← projCoord_def, projEval_projCoord]
  exact congrArg AlgHom.toRingHom h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- The scheme morphism attached to a nonzero polynomial coordinate vector
becomes the native rational section for the same vector. -/
theorem polynomialProjectivePoint_comp_polynomialProjToLinear (v : σ → k) (hv : v ≠ 0) :
    polynomialProjectivePoint v hv ≫ polynomialProjToLinear k σ =
      (fieldSectionOfVector k σ v hv).val := by
  unfold polynomialProjectivePoint polynomialProjToLinear
  rw [Proj.fromOfGlobalSections_map]
  change Proj.fromOfGlobalSections sgrad
      (((Scheme.ΓSpecIso (.of k)).inv.hom.comp (MvPolynomial.eval v)).comp
        (symmetricPolynomialGradedHom k σ).toRingHom) _ =
    Proj.fromOfGlobalSections sgrad ((Scheme.ΓSpecIso (.of k)).inv.hom.comp (projEval v : _ →+* k)) _
  congr 1
  exact congrArg ((Scheme.ΓSpecIso (.of k)).inv.hom.comp ·) (mkPolynomialEval_comp_basisEquiv k σ v)

variable [NumberField k]

set_option backward.isDefEq.respectTransparency false in
/-- The projective height of an actual scheme section computed through the
linear embedding equals the logarithmic height of its polynomial coordinates. -/
theorem projectiveHeightAlong_polynomial_coordinates {X : Scheme.{u}}
    {f : X ⟶ B} (e : X ⟶ Proj pgrad) (he : e ≫ Proj.toSpecCoeff pgrad = f)
    (p : FieldSection f) (v : σ → k) (hv : v ≠ 0)
    (hPoint : polynomialProjectivePoint v hv = p.val ≫ e) :
    projectiveHeightAlong (e ≫ polynomialProjToLinear k σ)
      (by rw [Category.assoc, polynomialProjToLinear_over, he]) p = Height.logHeight v := by
  unfold projectiveHeightAlong
  have h : (⟨p.val ≫ e ≫ polynomialProjToLinear k σ, by
    simp only [Category.assoc, polynomialProjToLinear_over]
    rw [he, p.property]⟩ : FieldSection (projToSpec k (σ → k))) =
      fieldSectionOfVector k σ v hv := by
    apply Subtype.ext
    change p.val ≫ e ≫ polynomialProjToLinear k σ = _
    rw [← Category.assoc, ← hPoint, polynomialProjectivePoint_comp_polynomialProjToLinear]
  exact (congrArg (projectiveSectionLogHeight k σ) h).trans
    (projectiveSectionLogHeight_ofVector k σ v hv)

#print axioms isClosedImmersion_polynomialProjToLinear
#print axioms polynomialProjectivePoint_comp_polynomialProjToLinear
#print axioms projectiveHeightAlong_polynomial_coordinates

end
end GonalityDensity
