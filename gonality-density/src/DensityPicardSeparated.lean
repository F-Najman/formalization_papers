import DensityPicardFibreCohomologyLocus
import DensityPicardGeometricTriviality
import DensityPicardAffineRepresentatives
import TauCeti.AlgebraicGeometry.GroupScheme.Separated

/-!
# Separatedness of the relative degree-zero Picard scheme

The topological identity section is closed by upper semicontinuity of
`H⁰` on affine fppf representatives. Its preimmersion therefore is a
closed immersion, and the group scheme is separated.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry Scheme Scheme.Modules
open Module (finrank)
open scoped Obj

namespace GonalityDensity

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]
  [HasPicardComponent (C ↘ Spec (.of R)) 0]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "P" => picardComponent f 0
local notation "e₁" => η[P]
local notation "Pr" => (picardComponentRepresentableBy f 0)
local notation "PicF" => (relativePicardFppfSheaf f)

include π in
omit [IsNoetherianRing R] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
private theorem isOpen_preimage_picardOne_compl_of_affine_lineBundle
    {A : Type u} [CommRing A] [IsNoetherianRing A] (s : Spec (.of A) ⟶ S)
    (p : Over.mk s ⟶ P) (L : InvertibleSheaf (pullback s f))
    (hL : ((Pr).homEquiv p).val = lineBundlePicardClass f L) :
    IsOpen {t : Spec (.of A) | p.left t ∉ Set.range (e₁).left} := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective s
  let : Algebra R A := a.hom.toAlgebra
  let s := Spec.algebraMap R A
  let Y := pullback s f
  let : Y.Over (Spec (.of A)) := ⟨pullback.fst s f⟩
  let q := Y ↘ Spec (.of A)
  have hq : IsPullback (pullback.snd s f) q f s := (IsPullback.of_hasPullback s f).flip
  have : IsProper q := MorphismProperty.of_isPullback hq inferInstance
  have : Flat q := MorphismProperty.of_isPullback hq inferInstance
  obtain ⟨π', hπ', hover⟩ := exists_finite_to_projectiveLine_of_affine_baseChange hq π
  have hSemi := upperSemicontinuous_fiberCohomologyFinrank_of_finite_to_projectiveLine π' L 0
  have hopen := hSemi.isOpen_preimage 1
  convert hopen using 1
  ext t
  let K := AlgebraicClosure ((Spec (.of A)).residueField t)
  let a := (Spec (.of A)).fromSpecAlgebraicClosure t
  let B := Over.mk (a ≫ s)
  let g : B ⟶ Over.mk s := Over.homMk a rfl
  let Z := pullback B.hom f
  let m : Z ⟶ Y := ((Over.pullback f).map g).left
  let : Z.Over (Spec (.of K)) := ⟨pullback.fst B.hom f⟩
  let L' : InvertibleSheaf Z := (InvertibleSheaf.pullback m).obj L
  have hpb : IsPullback m (Z ↘ Spec (.of K)) q a := Over.isPullback_pullback_map_left f g
  have hclass : ((Pr).homEquiv (g ≫ p)).val = lineBundlePicardClass f (T := B) L' := by
    rw [(Pr).homEquiv_comp]
    change (PicF).obj.map g.op ((Pr).homEquiv p).val = _
    rw [hL, lineBundlePicardClass_map]
  have hd : lineBundlePicardClass f (T := B) L' ∈ (relativePicardDegreeFppfSubfunctor f 0).obj (op B) :=
    hclass ▸ ((Pr).homEquiv (g ≫ p)).property
  have hd₀ : lineBundlePicardClass f (T := B) L' = 0 ↔
      0 < finrank K (Cohomology L'.obj 0) :=
    lineBundlePicardClass_eq_zero_iff_finrank_cohomology_zero_pos f B.hom L' hd
  have ha : a (default : Spec (.of K)) = t := (Spec (.of A)).fromSpecAlgebraicClosure_apply t _
  have hm : fiberCohomologyFinrank L.obj q 0 t = finrank K (Cohomology L'.obj 0) := by
    calc
      _ = fiberCohomologyFinrank L.obj q 0 (a (default : Spec (.of K))) :=
        congrArg (fiberCohomologyFinrank L.obj q 0) ha.symm
      _ = _ := fiberCohomologyFinrank_eq_of_field_pullback hpb L.obj 0 (default : Spec (.of K))
  have he := mem_range_picardComponent_one_iff f (s := B.hom) (g ≫ p)
  change p.left (a (default : Spec (.of K))) ∈ Set.range (e₁).left ↔
    ((Pr).homEquiv (g ≫ p)).val = 0 at he
  rw [ha, hclass, hd₀, ← hm] at he
  change (p.left t ∉ Set.range (e₁).left) ↔ fiberCohomologyFinrank L.obj q 0 t < 1
  exact (not_congr he).trans (by omega)

include π in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The identity section of any locally finite type degree-zero Picard
representative is a closed immersion. -/
theorem isClosedImmersion_picardComponent_one_of_finite_to_projectiveLine
    [LocallyOfFiniteType (P).hom] : IsClosedImmersion (e₁).left := by
  have heq : (e₁).left ≫ (P).hom = 𝟙 S := Over.w (e₁)
  have : IsPreimmersion (e₁).left := isPreimmersion_of_section (P).hom _ heq
  apply IsClosedImmersion.of_isPreimmersion
  rw [← isOpen_compl_iff]
  let U : Set (P).left := (Set.range (e₁).left)ᶜ
  change IsOpen U
  refine isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
  let z : (PicF).obj.obj (op P) := ((Pr).homEquiv (𝟙 P)).val
  obtain ⟨A, _, s, p, hpF, hp, L, ⟨x, hx⟩, hL⟩ :=
    exists_affine_fppf_picard_representative_over_point f z y
  have : IsLocallyNoetherian (P).left := LocallyOfFiniteType.isLocallyNoetherian (P).hom
  have hNoether : IsLocallyNoetherian (Spec (.of A)) :=
    LocallyOfFiniteType.isLocallyNoetherian p.left
  have : IsNoetherianRing A := by simpa using hNoether
  have hLp : ((Pr).homEquiv p).val = lineBundlePicardClass f L := by
    rw [(Pr).homEquiv_eq p]
    exact hL
  have hpU : IsOpen (p.left ⁻¹' U) :=
    isOpen_preimage_picardOne_compl_of_affine_lineBundle π s p L hLp
  have hV : IsOpen (p.left '' (p.left ⁻¹' U)) := p.left.isOpenMap _ hpU
  have hmem : y ∈ p.left '' (p.left ⁻¹' U) := ⟨x, by change p.left x ∈ U; rwa [hx], hx⟩
  exact Filter.mem_of_superset (hV.mem_nhds hmem) (Set.image_preimage_subset _ _)

include π in
set_option backward.isDefEq.respectTransparency false in
/-- Any locally finite type degree-zero Picard representative of the
smooth proper family is separated over the base. -/
theorem isSeparated_picardComponent_zero_of_finite_to_projectiveLine
    [LocallyOfFiniteType (P).hom] : IsSeparated (P).hom := by
  have : IsClosedImmersion (e₁).left :=
    isClosedImmersion_picardComponent_one_of_finite_to_projectiveLine π
  exact TauCeti.AlgebraicGeometry.isSeparated_of_isClosedImmersion_one (P)

#print axioms isClosedImmersion_picardComponent_one_of_finite_to_projectiveLine
#print axioms isSeparated_picardComponent_zero_of_finite_to_projectiveLine

end
end GonalityDensity
