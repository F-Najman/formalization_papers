import DensityPicardHenselianFiniteAtlas
import DensityPicardStrictHenselFiniteStage

/-!
# The actual relative Picard functor at an étale stage

Descending a finite cover by translated Abel charts gives the
representing scheme together with its universal class. The functor
represented at the stage is the restriction of Picard on the original
arithmetic base.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry Scheme IsLocalRing

namespace GonalityDensity

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]
  {d : ℕ} {H : Over (Spec (.of R))}
  (r : (relativeEffectiveCartierDegreeSubfunctor (C ↘ Spec (.of R)) d).toFunctor.RepresentableBy H)

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "Pic" => relativePicardFppfSheaf f
local notation "F" => Subfunctor.toFunctor (relativePicardDegreeFppfSubfunctor f 0)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The finite translated atlas on the divisor scheme gives the actual
degree-zero Picard representative over the new base. -/
theorem exists_smooth_picardZeroRestriction_of_finite_translated_atlas
    {B : Scheme.{u}} (b : B ⟶ S) {ι : Type u}
    (hd : ∀ x : S, residueFibreGenus f x = d)
    (s : ∀ _ : Option ι, Over.mk b ⟶ H)
    (hs : translatedAtlasCoverOpen π r hd (Over.mk b) s = ⊤) :
    ∃ (A : Over B) (_ : ((Over.map b).op ⋙ F).RepresentableBy A), Smooth A.hom := by
  let J := (Over.pullback b).obj H
  let T := Over.mk b
  let jE := pullbackSymmetry H.hom b
  let j : (Over.map b).obj J ⟶ atlasDivisorTest H T :=
    Over.homMk jE.hom (by
      change jE.hom ≫ pullback.snd b H.hom ≫ H.hom = pullback.snd H.hom b ≫ b
      rw [← Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.condition])
  let a : (Over.map b).obj J ⟶ H := (Over.mapPullbackAdj b).counit.app H
  have hja : j ≫ atlasDivisorProjection H T = a :=
    Over.OverMorphism.ext (pullbackSymmetry_hom_comp_snd H.hom b)
  have hjb : j ≫ atlasBaseProjection H T = relativeTestToBase b J :=
    Over.OverMorphism.ext (pullbackSymmetry_hom_comp_fst H.hom b)
  let D := r.homEquiv (s none)
  let E (i : ι) := r.homEquiv (s (some i))
  have hbase (i : Option ι) :
      atlasDivisorClass r (relativeTestToBase b J ≫ s i) =
        divisorBasePicardClass b (r.homEquiv (s i)) J :=
    (atlasDivisorClass_map r (relativeTestToBase b J) (s i)).symm
  have hc (i : ι) : (Pic).obj.map j.op (translatedAtlasTestClass r T (s none) (s (some i))) =
      picardDegreeClassVal (translatedUniversalDivisorClass r b D) + divisorBasePicardClass b (E i) J := by
    rw [translatedAtlasTestClass, map_add, map_sub, atlasDivisorClass_map, atlasDivisorClass_map,
      atlasDivisorClass_map, ← Category.assoc, ← Category.assoc, hja, hjb, hbase, hbase]
    rfl
  apply exists_smooth_picardZeroRestriction_of_translatedNonspecial_cover π r b hd D E
  calc
    _ = j.left ⁻¹ᵁ translatedAtlasCoverOpen π r hd T s := by
      rw [translatedAtlasCoverOpen, Scheme.Hom.preimage_iSup]
      congr 1
      funext i
      rw [← nonspecialPicardClassOpen_preimage, hc]
    _ = ⊤ := by rw [hs, Scheme.Hom.preimage_top]

section StrictHensel

variable (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] [IsLocalRing R]
  [IsLocalHom (algebraMap R Ω)]
  [Algebra (ResidueField R) Ω] [IsScalarTower R (ResidueField R) Ω]
  [Algebra.IsSeparable (ResidueField R) Ω]

include π r Ω in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A smooth representative of the actual restricted degree-zero Picard
functor, including its universal Picard class, exists over a surjective
affine étale neighbourhood of the original local base. -/
theorem exists_smooth_picardZeroRestriction_at_strictHenselization_etaleStage
    (hd : ∀ x : S, residueFibreGenus f x = d) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (_ : Surjective (Spec.algebraMap R B))
      (_ : B →ₐ[R] StrictHenselization.algebra R Ω)
      (A : Over (Spec (.of B)))
      (_ : ((Over.map (Spec.algebraMap R B)).op ⋙ F).RepresentableBy A)
      (_ : Smooth A.hom) (u : Spec (.of B) ⟶ C), u ≫ f = Spec.algebraMap R B := by
  let Bsh := StrictHenselization.algebra R Ω
  let v := Spec.algebraMap R Bsh
  have : IsAlgClosed (ResidueField Bsh) :=
    IsAlgClosed.of_ringEquiv _ _ (StrictHenselization.residueFieldEquiv R Ω).toRingEquiv.symm
  obtain ⟨ι, _, t, ht⟩ := exists_finite_translatedNonspecial_cover_of_henselian π r v hd
  let c := CommRingCat.localClosedPoint (.of Bsh)
  let q := pullback.fst v f
  have : Surjective f := inferInstance
  obtain ⟨u₀, hu₀⟩ := ((f).exists_comp_eq_iff_mem_range (c ≫ v)).mpr ((f).surjective _)
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : Smooth q := inferInstanceAs (Smooth (pullback.fst v f))
  let y := pullback.lift c u₀ hu₀.symm
  have hy : y ≫ q = c := pullback.lift_fst _ _ _
  obtain ⟨a, ha, _⟩ := exists_lift_localClosedPoint_of_smooth (.of Bsh) q y hy
  have hals : (a ≫ pullback.snd v f) ≫ f = v := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, ha, Category.id_comp]
  have : IsProper H.hom := isProper_singleDegreeDivisorRepresentative f d r
  let X : Option ι ⊕ Unit → Over S := Sum.elim (fun _ ↦ H) (fun _ ↦ Over.mk f)
  have (i : Option ι ⊕ Unit) : LocallyOfFinitePresentation (X i).hom := by
    cases i with
    | inl i =>
      change LocallyOfFinitePresentation H.hom
      infer_instance
    | inr i =>
      change LocallyOfFinitePresentation f
      infer_instance
  let s (i : Option ι ⊕ Unit) : Over.mk v ⟶ X i :=
    match i with
    | .inl j => t j
    | .inr _ => Over.homMk (a ≫ pullback.snd v f) hals
  let U (T : Over S) (g : ∀ i, T ⟶ X i) :=
    translatedAtlasCoverOpen π r hd T (fun i ↦ g (.inl i))
  obtain ⟨B, _, _, hEt, g, s, hs, hcover⟩ :=
    exists_etaleStage_of_finite_sections_and_cover R Ω X H.hom U
      (fun m g ↦ translatedAtlasCoverOpen_preimage π r hd m (fun i ↦ g (.inl i))) s ht
  let w := Spec.map (CommRingCat.ofHom g.toRingHom)
  have hw : w ≫ Spec.algebraMap R B = v := by
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact g.commutes a
  have : Module.FaithfullyFlat R Bsh := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : Surjective v := inferInstanceAs (Surjective (Spec.algebraMap R Bsh))
  have : Surjective (w ≫ Spec.algebraMap R B) := hw.symm ▸ ‹Surjective v›
  have hsurj : Surjective (Spec.algebraMap R B) := Surjective.of_comp w (Spec.algebraMap R B)
  obtain ⟨A, rA, hA⟩ := exists_smooth_picardZeroRestriction_of_finite_translated_atlas π r
    (Spec.algebraMap R B) hd (fun i ↦ s (.inl i)) hcover
  exact ⟨B, inferInstance, inferInstance, hEt, hsurj, g, A, rA, hA, (s (.inr ())).left,
    Over.w (s (.inr ()))⟩

end StrictHensel

#print axioms exists_smooth_picardZeroRestriction_of_finite_translated_atlas
#print axioms exists_smooth_picardZeroRestriction_at_strictHenselization_etaleStage

end
end GonalityDensity
