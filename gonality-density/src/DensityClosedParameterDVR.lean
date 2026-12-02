import DensityAbelianTranslateFromAbelPoint
import DensityAbelSpecialResidueExtension

/-! # Closed abelian parameters obtained by specialization -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section
universe u
set_option quotPrecheck false

variable {R K L : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [PerfectField (ResidueField R)] [Field L] [Algebra (ResidueField R) L]

local notation "S" => Spec (CommRingCat.of R)
local notation "Sη" => Spec (CommRingCat.of K)
local notation "κ" => IsLocalRing.ResidueField R
local notation "η" => Spec.algebraMap R K
local notation "s" => Spec.algebraMap R (IsLocalRing.ResidueField R)
local notation "t" => Spec.algebraMap (IsLocalRing.ResidueField R) L ≫ Spec.algebraMap R (IsLocalRing.ResidueField R)

set_option maxHeartbeats 1650000 in
set_option backward.isDefEq.respectTransparency false in
/-- A generic translate in the closed image of a proper parameter specializes to a
positive-dimensional abelian scheme embedded in the parameter over a residue extension. -/
theorem exists_closedParameter_of_genericTranslate
    (G P : Grp (Over S)) [IsProper G.X.hom] (u : G.X ⟶ P.X)
    [IsClosedImmersion u.left] (A : AbelianVariety K)
    (i : Grp.mk A.toOver ⟶ (Over.pullback η).mapGrp.obj G)
    [IsClosedImmersion i.hom.hom.left] (hDim : 0 < A.dim)
    {H : Over S} [IsProper H.hom] (β : H ⟶ P.X)
    [IsClosedImmersion β.left]
    (y : 𝟙_ (Over Sη) ⟶ (Over.pullback η).obj H)
    (hGen :
      let a : 𝟙_ (Over Sη) ⟶ ((Over.pullback η).mapGrp.obj P).X :=
        y ≫ (Over.pullback η).map β
      Set.range ((i.hom.hom ≫ (Over.pullback η).map u) ≫ (leftTranslation a).hom).left ⊆
        Set.range ((Over.pullback η).map β).left) :
    ∃ (B : AbelianVariety L) (w : B.toOver ⟶ (Over.pullback t).obj H),
      0 < B.dim ∧ IsClosedImmersion w.left := by
  have hβ : IsClosedImmersion ((Over.pullback s).map β).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (Over.isPullback_pullback_map_left s β).flip inferInstance
  have hNontrivial : Nontrivial A.toScheme := not_subsingleton_iff_nontrivial.mp fun hs ↦
    hDim.ne' (topologicalKrullDim_eq_zero_iff_subsingleton.mpr hs)
  have hConnected : ConnectedSpace A.toScheme := inferInstance
  obtain ⟨B, w, hB, hw⟩ := exists_closed_specialLift_of_generic_proper_image_translate
    G P (Grp.mk A.toOver) i u β y hGen
  obtain ⟨B', w', hB', hw'⟩ := exists_closedAbelLift_residueExtension s β B hB w (L := L)
  have hwM : Mono w'.left :=
    mono_of_mono w'.left ((Over.pullback t).map β).left
  have hBase : IsProper ((Over.pullback t).obj H).hom :=
    MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback H.hom t) inferInstance
  have hwComp : IsProper (w'.left ≫ ((Over.pullback t).obj H).hom) := by
    rw [Over.w w']
    exact B'.isProper
  have hwPr : IsProper w'.left := IsProper.of_comp w'.left ((Over.pullback t).obj H).hom
  exact ⟨B', w', hB', (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨hwPr, hwM⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- A specialization constructed after a DVR base change embeds in the original
parameter over the same residue extension. -/
theorem exists_closedParameter_of_genericTranslate_of_pullback
    {T : Scheme.{u}} (b : S ⟶ T) (sL : Spec (CommRingCat.of L) ⟶ T) (hsL : t ≫ b = sL)
    (G P : Grp (Over S)) [IsProper G.X.hom] (u : G.X ⟶ P.X)
    [IsClosedImmersion u.left] (A : AbelianVariety K)
    (i : Grp.mk A.toOver ⟶ (Over.pullback η).mapGrp.obj G)
    [IsClosedImmersion i.hom.hom.left] (hDim : 0 < A.dim)
    {H : Over T} [IsProper H.hom] (β : (Over.pullback b).obj H ⟶ P.X)
    [IsClosedImmersion β.left]
    (y : 𝟙_ (Over Sη) ⟶ (Over.pullback η).obj ((Over.pullback b).obj H))
    (hGen :
      let a : 𝟙_ (Over Sη) ⟶ ((Over.pullback η).mapGrp.obj P).X :=
        y ≫ (Over.pullback η).map β
      Set.range ((i.hom.hom ≫ (Over.pullback η).map u) ≫ (leftTranslation a).hom).left ⊆
        Set.range ((Over.pullback η).map β).left) :
    ∃ (B : AbelianVariety L) (w : B.toOver ⟶ (Over.pullback sL).obj H),
      0 < B.dim ∧ IsClosedImmersion w.left := by
  let Hₕ := (Over.pullback b).obj H
  have hHₕ : IsProper Hₕ.hom := MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback H.hom b) inferInstance
  obtain ⟨B, w, hB, hw⟩ := exists_closedParameter_of_genericTranslate
    (L := L) G P u A i hDim β y hGen
  let e : (Over.pullback t).obj Hₕ ≅ (Over.pullback sL).obj H :=
    ((Over.pullbackComp t b).app H).symm ≪≫
      eqToIso (congrArg (fun g ↦ (Over.pullback g).obj H) hsL)
  let ef := (Over.forget (Spec (.of L))).mapIso e
  have : IsIso e.hom.left := inferInstanceAs (IsIso ef.hom)
  exact ⟨B, w ≫ e.hom, hB,
    inferInstanceAs (IsClosedImmersion (w.left ≫ e.hom.left))⟩

#print axioms exists_closedParameter_of_genericTranslate
#print axioms exists_closedParameter_of_genericTranslate_of_pullback

end
end GonalityDensity
