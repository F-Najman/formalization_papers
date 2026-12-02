import DensityPolynomialTwistingLineBasic
import DensityMordellLangSectionProjectiveMap
import DensityMordellLangProjectiveHilbert
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Degree-one twisting lines on polynomial projective space

The polynomial and symmetric coordinate presentations give the same
twisting line under the graded map taking the indicated basis vectors
to the polynomial variables.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MvPolynomial
open TauCeti TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GonalityDensity

noncomputable section

universe u

variable (k : Type u) [Field k] (I : Type u)

local notation "H" => MvPolynomial.homogeneousSubmodule I k
local notation "P" => Proj H
local notation "S" => Spec (CommRingCat.of k)

/-- The canonical section corresponding to a projective variable. -/
def polynomialCoordinateSection (i : I) : Γ((polynomialTwistingLine k I).obj, ⊤) :=
  Proj.toTwistingSheaf H (show ((1 : ℕ) : ℤ) = 1 by rfl) ⊤
    ⟨MvPolynomial.X i, polynomialCoord_mem_grade_one k I i⟩

theorem nonvanishingLocus_polynomialCoordinateSection (i : I) :
    (polynomialTwistingLine k I).obj.nonvanishingLocus (polynomialCoordinateSection k I i) =
      Proj.basicOpen H (MvPolynomial.X i) := by
  exact Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf MvPolynomial.X
    (polynomialCoord_mem_grade_one k I) (iSup_polynomialCoordinateOpens_eq_top k I) 1
    ⟨MvPolynomial.X i, polynomialCoord_mem_grade_one k I i⟩

set_option backward.isDefEq.respectTransparency false in
/-- Polynomial projective space with finitely many variables embeds in
the symmetric projective presentation with the same degree-one twist. -/
theorem exists_symmetric_embedding_preserving_twist [Fintype I] :
    ∃ (N : ℕ)
      (g : P ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (N + 1) → k))),
      IsClosedImmersion g ∧ g.IsOver S ∧
        LineBundleClass.pullback g (LineBundleClass.mk (projectiveTwistingLine k N 1)) =
          LineBundleClass.mk (polynomialTwistingLine k I) := by
  classical
  let N := Fintype.card I
  let M := Fin (N + 1) → k
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k M
  let e : I ↪ Fin (N + 1) := (Fintype.equivFin I).toEmbedding.trans Fin.castSuccEmb
  let b : Fin (N + 1) → H 1 := Function.extend e
    (fun i => ⟨MvPolynomial.X i, polynomialCoord_mem_grade_one k I i⟩) (fun _ => 0)
  let L : M →ₗ[k] H 1 := (Pi.basisFun k (Fin (N + 1))).constr k b
  have hL (i : I) : (L (Pi.basisFun k (Fin (N + 1)) (e i)) : MvPolynomial I k) =
      MvPolynomial.X i := by
    have h : L ((Pi.basisFun k (Fin (N + 1))) (e i)) = b (e i) :=
      Module.Basis.constr_basis (Pi.basisFun k (Fin (N + 1))) k b (e i)
    rw [h]
    dsimp only [b]
    rw [Function.Injective.extend_apply e.injective]
  let f : 𝒜 →+*ᵍ H := _root_.SymmetricAlgebra.gradedLift k H L
  have hf : Function.Surjective f := by
    apply _root_.SymmetricAlgebra.gradedLift_surjective
    apply top_unique
    rw [← MvPolynomial.adjoin_range_X (R := k) (σ := I)]
    apply Algebra.adjoin_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨Pi.basisFun k (Fin (N + 1)) (e i), hL i⟩
  let hf' := HomogeneousIdeal.irrelevant_le_map_of_surjective f hf
  let g := Proj.map f hf'
  refine ⟨N, g, Proj.isClosedImmersion_map f hf' hf, ?_, ?_⟩
  · constructor
    change g ≫ TauCeti.SymmetricAlgebra.projToSpec k M = Proj.toSpecCoeff H
    rw [TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def]
    exact Proj.map_toSpecCoeff _ f hf' (_root_.SymmetricAlgebra.gradedLift_gradedZeroRingHom_algebraMap k H L)
  · rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    refine ⟨eqToIso (InvertibleSheaf.pullback_obj_obj g _) ≪≫ ?_⟩
    exact Proj.pullbackTwistingSheafIso f hf' (_root_.SymmetricAlgebra.ι k M)
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k M)
      (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k M id (by simp)) 1

end
end GonalityDensity

#print axioms GonalityDensity.nonvanishingLocus_polynomialCoordinateSection
#print axioms GonalityDensity.exists_symmetric_embedding_preserving_twist
