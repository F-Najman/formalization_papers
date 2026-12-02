import DensityMordellLangActualProductFrameCharts
import DensityMordellLangProductHomogeneousMonomialSpan

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open scoped BigOperators MonObj

namespace GonalityDensity
universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "B" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The arithmetic model gives the genuine, generating plus frame for
the native auxiliary line. Its normalized numerator monomials span
above the individual Serre thresholds on the actual varying factors. -/
theorem exists_actualAuxiliarySpanningData (D : AbelianProjectiveHeightData J)
    {n N : ℕ} (X : Fin (n+1) → Over B)
    (e : ∀ i, X i ⟶ J.toOver) [∀ i, IsClosedImmersion (e i).left]
    (hG : ∀ i, GeometricallyIntegral (X i).hom) (idx : Fin (N+2) ≃ D.index)
    (w : Fin (n+1) → ℕ) :
    let j := D.embedding ≫ polynomialProjToFinLinear (k := k) idx
    let c := LineBundleClass.pullback D.embedding
      (LineBundleClass.mk (polynomialProjectiveTwist k D.index 1))
    let Y := (∏ᶜ X).left
    letI : Y.Over B := ⟨(∏ᶜ X).hom⟩
    ∃ z : Fin (n+1) → ℕ, ∀ s t : ℕ, t ≤ 2*s →
      (∀ i, z i ≤ weightedAuxiliaryMultidegree w s t i) →
      let h (i : Fin n) :=
        (weightedAbelianSum e w ≫ Pi.π (fun _ : Fin n => J.toOver) i).left ≫ j
      let D' (i : Fin n) := (InvertibleSheaf.pullback (h i)).obj (projectiveTwistingLine k (N+1) s)
      let M := finTensorLine n D'
      let frame (a : Fin n → Fin (N+2)) := finTensorSection n D' ⊤ (fun i =>
        restrictedHomogeneousFormSection (h i) (projectiveCoordinatePower s (a i)))
      let E := weightedAuxiliaryExternalLine e w s t j
      ∃ (F : InvertibleSheaf Y) (_ : F.obj ⊗ M.obj ≅ E.obj),
        LineBundleClass.mk F =
          LineBundleClass.pullback (weightedAbelianDifference e w).left
            (differenceTargetClass (n := n) c) ^ s / weightedFactorClass e w c ^ t ∧
        (⨆ a, M.obj.nonvanishingLocus (frame a)) = ⊤ ∧
        Submodule.span k (Set.range (weightedAuxiliaryExternalMonomial j e w s t)) = ⊤ := by
  dsimp only
  let j := D.embedding ≫ polynomialProjToFinLinear (k := k) idx
  let c := LineBundleClass.pullback D.embedding (LineBundleClass.mk (polynomialProjectiveTwist k D.index 1))
  let := D.finiteIndex
  have := D.closedEmbedding
  have := isClosedImmersion_polynomialProjToFinLinear (k := k) idx
  have : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (D.embedding ≫ polynomialProjToFinLinear (k := k) idx))
  have : j.IsOver B := by
    constructor
    change j ≫ TauCeti.SymmetricAlgebra.projToSpec k (Fin (N+2) → k) = J.toOver.hom
    rw [show j = _ from rfl, Category.assoc, polynomialProjToFinLinear_over, D.overBase]
  have hc : c = LineBundleClass.pullback j (LineBundleClass.mk (projectiveTwistingLine k (N+1) 1)) := by
    rw [show j = _ from rfl, ← LineBundleClass.pullback_comp, pullback_twist_polynomialProjToFinLinear]
  have hCube : CubicalLineBundleClass J c :=
    cubicalLineBundleClass_of_projectiveEmbedding J D.embedding D.overBase _
  obtain ⟨z,hz⟩ := exists_span_weightedAuxiliaryExternalMonomial j e w hG
  refine ⟨z,fun s t hst hSpan => ?_⟩
  obtain ⟨F,iso,hF,_,_,_,hCover⟩ := exists_weightedAuxiliary_frame e w s t hst j c hc D.symmetricClass hCube
  exact ⟨F,iso,hF,hCover,hz s t hSpan⟩

end GonalityDensity

#print axioms GonalityDensity.exists_actualAuxiliarySpanningData
