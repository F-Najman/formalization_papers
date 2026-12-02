import DensityAbelSpecialResidueExtension
import DensityModularAbelContradiction

/-! # The arithmetic translate on the actual nine-element model at three -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open Scheme

namespace NajmanSupersingular.YOneModel

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

local notation "R" => modularThreeDVR
local notation "S" => Spec (CommRingCat.of modularThreeDVR)
local notation "κ" => IsLocalRing.ResidueField modularThreeDVR
local notation "η₃" => densityThreeGenericBase
local notation "s₃" => Spec.algebraMap modularThreeDVR (IsLocalRing.ResidueField modularThreeDVR)
local notation "p" n => densityModularThreeStructure n

local instance residueAtThreeFinite : Finite κ :=
  Finite.of_injective modularThreeResidueFieldIso modularThreeResidueFieldIso.injective

/-- The field with nine elements viewed as an extension of the actual residue field of the
arithmetic DVR. -/
def densityResidueThreeToNine : κ →+* TernaryNine :=
  (algebraMap (ZMod 3) TernaryNine).comp modularThreeResidueFieldIso.toRingHom

local instance residueAtThreeAlgebraNine : Algebra κ TernaryNine :=
  densityResidueThreeToNine.toAlgebra

/-- The coefficient map of the actual nine-element modular curve is the residue
extension by the nine-element field. -/
theorem densityThreeNineBase_eq_residueExtension :
    Spec.algebraMap κ TernaryNine ≫ s₃ = densityThreeNineBase := by
  change Spec.map (CommRingCat.ofHom densityResidueThreeToNine) ≫
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) = densityThreeNineBase
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun r : R →+* TernaryNine ↦ Spec.map (CommRingCat.ofHom r))
  change densityResidueThreeToNine.comp (IsLocalRing.residue R) =
    (algebraMap (ZMod 3) TernaryNine).comp modularThreeResidueMap
  simp only [densityResidueThreeToNine, RingHom.comp_assoc, modularThreeResidueFieldIso_comp]

local instance properThreeCurve (n : ℕ) : IsProper (p n) :=
  (densityModularThreeStructure_good n).2.1

local instance dimensionThreeCurve (n : ℕ) : RelativeDimensionLE 1 (p n) := by
  have := (densityModularThreeStructure_good n).1
  exact relativeDimensionLE_of_smoothOfRelativeDimension 1 (p n)

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Specialization of a generic effective translate on the canonical family gives a closed
Abel-class family on the actual nine-element modular curve. -/
theorem exists_densityModularThreeNine_closedAbelFamily_of_genericTranslate
    (n d : ℕ) [HasPicardScheme (p n)] [IsSeparated (picardScheme (p n)).hom]
    (G : Grp (Over S)) [IsProper G.X.hom]
    (u : G.X ⟶ picardScheme (p n)) [IsClosedImmersion u.left]
    (A : AbelianVariety ℚ)
    (i : Grp.mk A.toOver ⟶ (Over.pullback η₃).mapGrp.obj G)
    [IsClosedImmersion i.hom.hom.left] (hDim : 0 < A.dim)
    {H : Over S} [IsProper H.hom]
    (r : (relativeEffectiveCartierDegreeSubfunctor (p n) d).toFunctor.RepresentableBy H)
    (hClosed : IsClosedImmersion ((Over.pullback s₃).map (effectiveDivisorAbelMorphism (p n) r)).left)
    (y : 𝟙_ (Over (Spec (.of ℚ))) ⟶ (Over.pullback η₃).obj H)
    (hGen :
      let P := Grp.mk (picardScheme (p n))
      let β := effectiveDivisorAbelMorphism (p n) r
      let a : 𝟙_ (Over (Spec (.of ℚ))) ⟶ ((Over.pullback η₃).mapGrp.obj P).X :=
        y ≫ (Over.pullback η₃).map β
      Set.range ((i.hom.hom ≫ (Over.pullback η₃).map u) ≫ (leftTranslation a).hom).left ⊆
        Set.range ((Over.pullback η₃).map β).left) :
    ∃ (B : AbelianVariety TernaryNine)
      (w : B.toOver ⟶ (Over.pullback densityThreeNineBase).obj H),
      0 < B.dim ∧ IsClosedImmersion (w ≫ effectiveDivisorAbelMorphism (densityModularThreeNineStructure n)
        (relativeDivisorBaseChangeRepresentableBy (p n) densityThreeNineBase r)).left := by
  let P := Grp.mk (picardScheme (p n))
  let β := effectiveDivisorAbelMorphism (p n) r
  have hB : IsProper β.left := by
    have h : IsProper (β.left ≫ (picardScheme (p n)).hom) := by
      rw [Over.w β]
      infer_instance
    exact IsProper.of_comp β.left (picardScheme (p n)).hom
  have hNontrivial : Nontrivial A.toScheme := not_subsingleton_iff_nontrivial.mp fun hs ↦
    hDim.ne' (topologicalKrullDim_eq_zero_iff_subsingleton.mpr hs)
  have hConnected : ConnectedSpace A.toScheme := inferInstance
  obtain ⟨B, w, hBdim, hw⟩ := exists_closed_specialLift_of_generic_proper_image_translate
    G P (Grp.mk A.toOver) i u β y hGen
  obtain ⟨B', w', hB'dim, hw'⟩ := exists_closedAbelFamily_residueExtension (p n) r s₃
    B hBdim w (L := TernaryNine)
  have hRewritten :
      ∃ (B' : AbelianVariety TernaryNine)
        (w' : B'.toOver ⟶ (Over.pullback (Spec.algebraMap κ TernaryNine ≫ s₃)).obj H),
        0 < B'.dim ∧ IsClosedImmersion (w' ≫
          effectiveDivisorAbelMorphism (pullback.fst (Spec.algebraMap κ TernaryNine ≫ s₃) (p n))
            (relativeDivisorBaseChangeRepresentableBy (p n)
              (Spec.algebraMap κ TernaryNine ≫ s₃) r)).left :=
    ⟨B', w', hB'dim, hw'⟩
  rw [densityThreeNineBase_eq_residueExtension] at hRewritten
  exact hRewritten

#print axioms densityThreeNineBase_eq_residueExtension
#print axioms exists_densityModularThreeNine_closedAbelFamily_of_genericTranslate

end
end NajmanSupersingular.YOneModel
