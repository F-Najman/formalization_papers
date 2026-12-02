import DensityMordellLangQuotientReduction
import DensityMordellLangGeometricStabilizerDescent
import DensityMordellLangStabilizerImage

/-!
# Reduction to quotients by abelian subvarieties

Construct the descended stabilizer, take its abelian identity component, then
use a quotient by that component. Finiteness of the stabilizer on the image
follows from the finitely many connected components before quotienting.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace GonalityDensity

universe u

noncomputable section

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

local notation "Bk" => Spec (CommRingCat.of k)
local notation "Bl" => Spec (CommRingCat.of L)
local notation "Ul" => 𝟙_ (Over Bl)
local notation "g" => Spec.algebraMap k L
local notation "GE[" J "]" => GroupScheme.baseChangePointMulEquiv
  (Spec.algebraMap k L) (Grp.mk (AbelianVariety.toOver J)) Ul

/-- The quotient existence input for an abelian variety by an abelian
subvariety. The geometric section kernel description suffices. -/
def AbelianSubvarietyQuotients (k : Type u) [Field k] {L : Type u} [Field L] [Algebra k L] : Prop :=
  ∀ (J C : AbelianVariety k) (i : C.toOver ⟶ J.toOver),
    IsMonHom i → IsClosedImmersion i.left →
    ∃ (A : AbelianVariety k) (q : J.toOver ⟶ A.toOver) (_ : IsMonHom q),
      Surjective q.left ∧ i ≫ q = 1 ∧
        ∀ t : 𝟙_ (Over (Spec (CommRingCat.of L))) ⟶ (J.baseChange L).toOver,
          GroupScheme.baseChangePointMulEquiv (Spec.algebraMap k L) (Grp.mk J.toOver)
            (𝟙_ (Over (Spec (CommRingCat.of L)))) t ≫ q = 1 →
          evaluateSection t ∈ Set.range ((Over.pullback (Spec.algebraMap k L)).map i).left

set_option backward.isDefEq.respectTransparency false in
private theorem baseChange_closedImage {J A : AbelianVariety k} (q : J.toOver ⟶ A.toOver)
    (Z : Set J.toScheme) (hZ : IsClosed Z) :
    abelianBaseChangeProjection (L := L) A ⁻¹' (q.left '' Z) =
      ((Over.pullback (g)).map q).left '' (abelianBaseChangeProjection (L := L) J ⁻¹' Z) := by
  let I := Scheme.IdealSheafData.vanishingIdeal (X := J.toScheme) ⟨Z, hZ⟩
  let X : Over Bk := Over.mk (I.subschemeι ≫ J.toOver.hom)
  let i : X ⟶ J.toOver := Over.homMk I.subschemeι rfl
  let F := Over.pullback (g)
  have hRange : Set.range i.left = Z := by
    change Set.range I.subschemeι = _
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hi : Set.range (F.map i).left = abelianBaseChangeProjection (L := L) J ⁻¹' Z := by
    rw [← hRange]
    exact Scheme.Pullback.range_fst_of_isPullback (Over.isPullback_pullback_map_left _ i)
  have hiq : Set.range (F.map (i ≫ q)).left = abelianBaseChangeProjection (L := L) A ⁻¹'
      Set.range (i ≫ q).left :=
    Scheme.Pullback.range_fst_of_isPullback (Over.isPullback_pullback_map_left _ (i ≫ q))
  have hiq' : Set.range (i ≫ q).left = q.left '' Z := by
    rw [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hRange]
  rw [← hiq', ← hiq, ← hi, F.map_comp, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem baseChangePointMulEquiv_comp {J A : AbelianVariety k} (q : J.toOver ⟶ A.toOver)
    (t : Ul ⟶ (J.baseChange L).toOver) :
    GE[A] (t ≫ (Over.pullback (g)).map q) = GE[J] t ≫ q := by
  rw [GroupScheme.baseChangePointMulEquiv_apply, GroupScheme.baseChangePointMulEquiv_apply]
  exact (Over.mapPullbackAdj (g)).homEquiv_naturality_right_symm t q

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Abelian subvariety quotients supply the complete geometric stabilizer
quotient input to the rational coset-cover argument. -/
theorem mordellLangGeometricStabilizerQuotient_of_abelianSubvarietyQuotients [PerfectField k]
    [IsAlgClosed L] (hQuotients : AbelianSubvarietyQuotients (L := L) k) :
    MordellLangGeometricStabilizerQuotient (L := L) k := by
  intro J Z hZ _ hDense _
  let C := groundTranslationScheme J Z hZ
  let j := groundTranslationInclusion J Z hZ
  let F := Over.pullback (g)
  let ZL := abelianBaseChangeProjection (L := L) J ⁻¹' Z
  let S := translationStabilizerLocus (J.baseChange L) ZL
  have hZL : IsClosed ZL := hZ.preimage (abelianBaseChangeProjection (L := L) J).continuous
  obtain ⟨H, D, i, hJ, hI, hSmooth, hProper, hClosedI, _, hiL⟩ :=
    exists_abelian_identityComponent_groundTranslationScheme L J Z hZ hDense
  let _ : GrpObj C := H
  let _ : GrpObj (F.obj C) := Functor.grpObjObj (F := F)
  have hMon : IsMonHom (i ≫ j) := inferInstance
  have hCI : IsClosedImmersion (i ≫ j).left := by rw [Over.comp_left]; infer_instance
  obtain ⟨A, q, hq, hSurj, hKill, hKernel⟩ := hQuotients J D (i ≫ j) hMon hCI
  let qL : (J.baseChange L).toOver ⟶ (A.baseChange L).toOver := F.map q
  have hMonQ : IsMonHom qL := inferInstanceAs (IsMonHom (F.map q))
  have hSurjL : Surjective qL.left :=
    MorphismProperty.of_isPullback (P := @Surjective) (Over.isPullback_pullback_map_left _ q).flip hSurj
  have hjL : Set.range (F.map j).left = S := by
    calc
      _ = abelianBaseChangeProjection (L := L) J ⁻¹' Set.range j.left :=
        Scheme.Pullback.range_fst_of_isPullback (Over.isPullback_pullback_map_left _ j)
      _ = _ := by rw [range_groundTranslationInclusion,
        preimage_groundTranslationLocus_eq_geometric J Z hZ hDense]
  have hKer (t : Ul ⟶ (J.baseChange L).toOver) (ht : GE[J] t ≫ q = 1) :
      t ∈ rationalTranslationStabilizer (J.baseChange L) ZL := by
    apply (eval_mem_translationStabilizerLocus_iff _ _ hZL
      (closure_inter_rationalPointSet_eq_of_isAlgClosed _ _ hZL) t).mp
    change evaluateSection t ∈ S
    have h := hKernel t ht
    rw [F.map_comp, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp] at h
    rw [← hjL]
    exact Set.image_subset_range _ _ h
  have hKerL (t : Ul ⟶ (J.baseChange L).toOver) (ht : t ≫ qL = 1) :
      t ∈ rationalTranslationStabilizer (J.baseChange L) ZL := by
    apply hKer t
    rw [← baseChangePointMulEquiv_comp q t]
    change GE[A] (t ≫ qL) = 1
    rw [ht, map_one]
  refine ⟨A, q, hq, hKer, ?_⟩
  rw [baseChange_closedImage q Z hZ]
  change (translationStabilizerLocus (A.baseChange L) (qL.left '' ZL)).Finite
  rw [translationStabilizerLocus_image_eq_of_geometric_kernel_le qL ZL hZL hKerL]
  change (qL.left '' S).Finite
  let p : F.obj C ⟶ (A.baseChange L).toOver := F.map j ≫ qL
  have hpR : Set.range p.left = qL.left '' S := by
    rw [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hjL]
    rfl
  rw [← hpR]
  have hProperL : IsProper (F.obj C).hom := inferInstanceAs (IsProper (pullback.snd C.hom (g)))
  have : IsLocallyNoetherian (F.obj C).left := LocallyOfFiniteType.isLocallyNoetherian (F.obj C).hom
  have : CompactSpace (F.obj C).left := QuasiCompact.compactSpace_of_compactSpace (F.obj C).hom
  have : IsNoetherian (F.obj C).left := ⟨⟩
  have hKillL : F.map i ≫ p = 1 := by
    calc
      _ = F.map ((i ≫ j) ≫ q) := by simp [p, qL, Category.assoc]
      _ = _ := by rw [hKill, F.map_one]
  exact finite_range_of_kills_abelian_identityComponent (C := D.baseChange L) (F.map i) hiL p hKillL

/-- The arithmetic coset cover follows from finite-stabilizer non-density and
quotients by abelian subvarieties. -/
theorem mordellLangRationalCosetCover_of_abelianSubvarietyQuotients [PerfectField k] [IsAlgClosed L]
    (hNonDensity : MordellLangFiniteStabilizerNonDensity (L := L) k)
    (hQuotients : AbelianSubvarietyQuotients (L := L) k) (J : AbelianVariety k) :
    MordellLangRationalCosetCover J :=
  mordellLangRationalCosetCover_of_geometricStabilizerQuotient hNonDensity
    (mordellLangGeometricStabilizerQuotient_of_abelianSubvarietyQuotients hQuotients) J

/-- Existence of ordinary abelian-subvariety quotients with the kernel expressed
by the scheme-theoretic fibre over the identity. -/
def AbelianSubvarietySchemeQuotients (k : Type u) [Field k] : Prop :=
  ∀ (J C : AbelianVariety k) (i : C.toOver ⟶ J.toOver),
    IsMonHom i → IsClosedImmersion i.left →
    ∃ (A : AbelianVariety k) (q : J.toOver ⟶ A.toOver) (_ : IsMonHom q),
      Surjective q.left ∧ IsPullback i (toUnit C.toOver) q η[A.toOver]

set_option backward.isDefEq.respectTransparency false in
/-- The scheme-theoretic quotient fibre gives the geometric kernel on sections
after every field extension. -/
theorem abelianSubvarietyQuotients_of_schemeQuotients
    (hQuotients : AbelianSubvarietySchemeQuotients k) : AbelianSubvarietyQuotients (L := L) k := by
  intro J C i hi hClosed
  obtain ⟨A, q, hq, hSurj, hPullback⟩ := hQuotients J C i hi hClosed
  refine ⟨A, q, hq, hSurj, ?_, ?_⟩
  · rw [CategoryTheory.Hom.one_def]
    exact hPullback.w
  · intro t ht
    let F := Over.pullback (g)
    let X := Functor.obj (Over.map (g)) Ul
    let E : (Ul ⟶ (C.baseChange L).toOver) ≃* (X ⟶ C.toOver) := GE[C]
    have ht' : (GE[J] t) ≫ q = toUnit X ≫ η[A.toOver] := ht
    let x : X ⟶ C.toOver := hPullback.lift (GE[J] t) (toUnit X) ht'
    have hx : x ≫ i = GE[J] t := hPullback.lift_fst _ _ _
    let xL := E.symm x
    have hxL : xL ≫ F.map i = t := by
      apply (GE[J]).injective
      rw [baseChangePointMulEquiv_comp i xL]
      change E (E.symm x) ≫ i = GE[J] t
      rw [MulEquiv.apply_symm_apply, hx]
    exact ⟨evaluateSection xL, (evaluateSection_comp xL (F.map i)).symm.trans
      (congrArg evaluateSection hxL)⟩

/-- Arithmetic non-density and ordinary scheme-theoretic abelian-subvariety
quotients suffice for the rational Mordell–Lang coset cover. -/
theorem mordellLangRationalCosetCover_of_abelianSubvarietySchemeQuotients
    [PerfectField k] [IsAlgClosed L]
    (hNonDensity : MordellLangFiniteStabilizerNonDensity (L := L) k)
    (hQuotients : AbelianSubvarietySchemeQuotients k) (J : AbelianVariety k) :
    MordellLangRationalCosetCover J :=
  mordellLangRationalCosetCover_of_abelianSubvarietyQuotients hNonDensity
    (abelianSubvarietyQuotients_of_schemeQuotients hQuotients) J

end
end GonalityDensity

#print axioms GonalityDensity.mordellLangGeometricStabilizerQuotient_of_abelianSubvarietyQuotients
#print axioms GonalityDensity.mordellLangRationalCosetCover_of_abelianSubvarietyQuotients

#print axioms GonalityDensity.abelianSubvarietyQuotients_of_schemeQuotients
#print axioms GonalityDensity.mordellLangRationalCosetCover_of_abelianSubvarietySchemeQuotients
