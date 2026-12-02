import DensityAbelianClosureImage
import DensityAbelianTranslateValuative

/-! # Specializing a translate through an effective Abel point -/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [PerfectField (IsLocalRing.ResidueField R)]

local notation "S" => Spec (CommRingCat.of R)
local notation "Sη" => Spec (CommRingCat.of K)
local notation "κ" => IsLocalRing.ResidueField R
local notation "sη" => Spec.map (CommRingCat.ofHom (algebraMap R K))
local notation "s₀" => Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R)))

omit [PerfectField (IsLocalRing.ResidueField R)] in
set_option backward.isDefEq.respectTransparency false in
/-- A generic translating point lying in the image of a proper parameter can be extended
even when the ambient group scheme is not proper. -/
theorem exists_translation_extension_of_proper_image
    {H : Over S} [IsProper H.hom] (P : Grp (Over S)) (β : H ⟶ P.X)
    (y : 𝟙_ (Over Sη) ⟶ (Over.pullback sη).obj H) :
    ∃ a : 𝟙_ (Over S) ⟶ P.X,
      (y ≫ (Over.pullback sη).map β).left ≫ pullback.fst P.X.hom sη = sη ≫ a.left := by
  obtain ⟨z, hz, _⟩ := existsUnique_overSection_extension_over_dvr H y
  let a := z ≫ β
  refine ⟨a, ?_⟩
  have hPull : ((Over.pullback sη).map β).left ≫ pullback.fst P.X.hom sη =
      pullback.fst H.hom sη ≫ β.left := (Over.isPullback_pullback_map_left sη β).w
  rw [Over.comp_left, Category.assoc, hPull, ← Category.assoc, ← hz]
  exact Category.assoc _ _ _

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- A translation by a rational point of the proper effective-divisor parameter
specializes to a positive-dimensional reduced abelian parameter with closed
special Abel-class map. -/
theorem exists_closed_specialLift_of_generic_proper_image_translate
    (G P : Grp (Over S)) [IsProper G.X.hom] (A : Grp (Over Sη))
    (i : A ⟶ (Over.pullback sη).mapGrp.obj G) [IsClosedImmersion i.hom.hom.left]
    [ConnectedSpace A.X.left] [Nontrivial A.X.left]
    (u : G.X ⟶ P.X) [IsClosedImmersion u.left]
    {H : Over S} [IsProper H.hom] (β : H ⟶ P.X)
    [IsProper β.left] [IsClosedImmersion ((Over.pullback s₀).map β).left]
    (y : 𝟙_ (Over Sη) ⟶ (Over.pullback sη).obj H)
    (hgen :
      let a : 𝟙_ (Over Sη) ⟶ ((Over.pullback sη).mapGrp.obj P).X :=
        y ≫ (Over.pullback sη).map β
      Set.range ((i.hom.hom ≫ (Over.pullback sη).map u) ≫ (leftTranslation a).hom).left ⊆
        Set.range ((Over.pullback sη).map β).left) :
    ∃ (B : AbelianVariety κ) (w : B.toOver ⟶ (Over.pullback s₀).obj H),
      0 < B.dim ∧ IsClosedImmersion (w ≫ (Over.pullback s₀).map β).left := by
  obtain ⟨a, ha⟩ := exists_translation_extension_of_proper_image P β y
  let gp : ((Over.pullback sη).obj G.X).left ⟶ G.X.left := pullback.fst G.X.hom sη
  let t : P.X ≅ P.X := leftTranslation a
  have hPull : ((Over.pullback sη).map u).left ≫ pullback.fst P.X.hom sη =
      gp ≫ u.left := (Over.isPullback_pullback_map_left sη u).w
  have hProj := range_comp_translatedPoint_subset_ground_image sη P β a
    (i.hom.hom ≫ (Over.pullback sη).map u) (y ≫ (Over.pullback sη).map β) ha hgen
  have heq : (i.hom.hom ≫ (Over.pullback sη).map u).left ≫ pullback.fst P.X.hom sη ≫ t.hom.left =
      i.hom.hom.left ≫ genericFiberι R K G.X.hom ≫ u.left ≫ t.hom.left := by
    rw [Over.comp_left, Category.assoc, ← Category.assoc ((Over.pullback sη).map u).left,
      hPull, Category.assoc]
  rw [heq] at hProj
  exact exists_closed_specialLift_of_translated_generic_subgroup G A i u t β hProj

#print axioms exists_translation_extension_of_proper_image
#print axioms exists_closed_specialLift_of_generic_proper_image_translate

end
end GonalityDensity
