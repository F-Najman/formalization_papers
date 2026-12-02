import DensityPicardEvaluationFppf
import DensityHilbertFpqcDescent
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Effective descent of the canonical Abel ideal

A local representative of a relative fppf Picard point over a single fpqc base
change gives a canonical evaluation ideal on the original family, provided
its direct image is invertible on the covering base.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData Scheme.Modules

namespace GonalityDensity

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S)

private theorem image_picardClass_pullback {U V : Over S} (a : U ⟶ V)
    (L : InvertibleSheaf (pullback V.hom f)) :
    (relativePicardFppfSheaf f).obj.map a.op
        ((relativePicardToFppfSheaf f).app (op V) (relativePicardAddPresheafMk f (op V)
          (LineBundleClass.mk L))) =
      (relativePicardToFppfSheaf f).app (op U) (relativePicardAddPresheafMk f (op U)
        (LineBundleClass.mk ((InvertibleSheaf.pullback ((Over.pullback f).map a).left).obj L))) := by
  have h := ConcreteCategory.congr_hom ((relativePicardToFppfSheaf f).naturality a.op)
    (relativePicardAddPresheafMk f (op V) (LineBundleClass.mk L))
  simpa only [ConcreteCategory.comp_apply, relativePicardAddPresheaf_map_mk,
    Quiver.Hom.unop_op, LineBundleClass.pullback_mk] using h.symm

set_option backward.isDefEq.respectTransparency false in
/-- The canonical evaluation ideals agree on two flat restrictions which
lie over the same morphism to the base of the original Picard point. -/
theorem abelEvaluationZeroIdeal_comap_eq_of_picard_cover
    {U V T : Over S} (p : V ⟶ T) (a b : U ⟶ V) (w : a ≫ p = b ≫ p)
    [Flat a.left] [Flat b.left] [QuasiCompact (pullback.fst V.hom f)]
    [QuasiSeparated (pullback.fst V.hom f)] [QuasiCompact (pullback.fst U.hom f)]
    [QuasiSeparated (pullback.fst U.hom f)]
    (c : (relativePicardFppfSheaf f).obj.obj (op T)) (L : InvertibleSheaf (pullback V.hom f))
    (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V.left
      ((pushforward (pullback.fst V.hom f)).obj L.obj))
    (hc : (relativePicardFppfSheaf f).obj.map p.op c =
      (relativePicardToFppfSheaf f).app (op V) (relativePicardAddPresheafMk f (op V)
        (LineBundleClass.mk L))) :
    (abelEvaluationZeroIdeal (pullback.fst V.hom f) L hL).comap ((Over.pullback f).map a).left =
      (abelEvaluationZeroIdeal (pullback.fst V.hom f) L hL).comap ((Over.pullback f).map b).left := by
  let F := (relativePicardFppfSheaf f).obj
  have hp : F.map a.op (F.map p.op c) = F.map b.op (F.map p.op c) := by
    have ha := ConcreteCategory.congr_hom (F.map_comp p.op a.op) c
    have hb := ConcreteCategory.congr_hom (F.map_comp p.op b.op) c
    change _ = F.map a.op (F.map p.op c) at ha
    change _ = F.map b.op (F.map p.op c) at hb
    exact ha.symm.trans ((congrArg (fun t : U ⟶ T ↦ F.map t.op c) w).trans hb)
  change (relativePicardFppfSheaf f).obj.map a.op ((relativePicardFppfSheaf f).obj.map p.op c) =
    (relativePicardFppfSheaf f).obj.map b.op ((relativePicardFppfSheaf f).obj.map p.op c) at hp
  rw [hc, image_picardClass_pullback, image_picardClass_pullback] at hp
  let ga := ((Over.pullback f).map a).left
  let gb := ((Over.pullback f).map b).left
  let wa := Over.isPullback_pullback_map_left f a
  let wb := Over.isPullback_pullback_map_left f b
  let La := (InvertibleSheaf.pullback ga).obj L
  let Lb := (InvertibleSheaf.pullback gb).obj L
  let hLa := isInvertible_pushforward_pullback_of_flat wa L hL
  let hLb := isInvertible_pushforward_pullback_of_flat wb L hL
  exact (abelEvaluationZeroIdeal_comap_of_flat wa L hL hLa).trans
    ((abelEvaluationZeroIdeal_eq_of_fppfPicard_class f U La Lb hLa hLb hp).trans
      (abelEvaluationZeroIdeal_comap_of_flat wb L hL hLb).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical evaluation ideal of a local Picard representative agrees
on the two projections of the overlap of a flat base change. -/
theorem abelEvaluationZeroIdeal_fpqc_compatible
    {V T : Over S} (p : V ⟶ T) [Flat p.left]
    [QuasiCompact (pullback.fst T.hom f)] [QuasiSeparated (pullback.fst T.hom f)]
    (c : (relativePicardFppfSheaf f).obj.obj (op T)) (L : InvertibleSheaf (pullback V.hom f))
    (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V.left
      ((pushforward (pullback.fst V.hom f)).obj L.obj))
    (hc : (relativePicardFppfSheaf f).obj.map p.op c =
      (relativePicardToFppfSheaf f).app (op V) (relativePicardAddPresheafMk f (op V)
        (LineBundleClass.mk L))) :
    let g := ((Over.pullback f).map p).left
    let I := abelEvaluationZeroIdeal (pullback.fst V.hom f) L hL
    I.comap (pullback.fst g g) = I.comap (pullback.snd g g) := by
  dsimp only
  let g := ((Over.pullback f).map p).left
  let w := Over.isPullback_pullback_map_left f p
  have : QuasiCompact (pullback.fst V.hom f) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) w inferInstance
  have : QuasiSeparated (pullback.fst V.hom f) :=
    MorphismProperty.of_isPullback (P := @QuasiSeparated) w inferInstance
  let U := pullback p p
  let a : U ⟶ V := pullback.fst p p
  let b : U ⟶ V := pullback.snd p p
  let r := IsPullback.of_hasPullback p p
  have hbase : IsPullback a.left b.left p.left p.left := (Over.forget S).map_isPullback r
  have ha : Flat a.left := MorphismProperty.of_isPullback (P := @Flat) hbase.flip inferInstance
  have hb : Flat b.left := MorphismProperty.of_isPullback (P := @Flat) hbase inferInstance
  have hu := Over.isPullback_pullback_map_left f a
  have : QuasiCompact (pullback.fst U.hom f) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hu inferInstance
  have : QuasiSeparated (pullback.fst U.hom f) :=
    MorphismProperty.of_isPullback (P := @QuasiSeparated) hu inferInstance
  let G := Over.pullback f ⋙ Over.forget X
  have hr : IsPullback ((Over.pullback f).map a).left ((Over.pullback f).map b).left g g :=
    G.map_isPullback r
  have h1 : hr.isoPullback.hom ≫ pullback.fst g g = ((Over.pullback f).map a).left := hr.isoPullback_hom_fst
  have h2 : hr.isoPullback.hom ≫ pullback.snd g g = ((Over.pullback f).map b).left := hr.isoPullback_hom_snd
  apply (comap_inj_of_isIso hr.isoPullback.hom).mp
  rw [← comap_comp, ← comap_comp, h1, h2]
  exact abelEvaluationZeroIdeal_comap_eq_of_picard_cover f p a b r.w c L hL hc

set_option backward.isDefEq.respectTransparency false in
/-- The canonical evaluation ideal of a local representative of a relative
fppf Picard point descends uniquely along a single fpqc base change. -/
theorem existsUnique_abelEvaluationZeroIdeal_of_fpqc_picard_rep
    {V T : Over S} (p : V ⟶ T) [Flat p.left] [Surjective p.left] [QuasiCompact p.left]
    [QuasiCompact (pullback.fst T.hom f)] [QuasiSeparated (pullback.fst T.hom f)]
    (c : (relativePicardFppfSheaf f).obj.obj (op T)) (L : InvertibleSheaf (pullback V.hom f))
    (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V.left
      ((pushforward (pullback.fst V.hom f)).obj L.obj))
    (hc : (relativePicardFppfSheaf f).obj.map p.op c =
      (relativePicardToFppfSheaf f).app (op V) (relativePicardAddPresheafMk f (op V)
        (LineBundleClass.mk L))) :
    ∃! I : (pullback T.hom f).IdealSheafData,
      I.comap ((Over.pullback f).map p).left =
        abelEvaluationZeroIdeal (pullback.fst V.hom f) L hL := by
  let g := ((Over.pullback f).map p).left
  let w := Over.isPullback_pullback_map_left f p
  have : Flat g := MorphismProperty.of_isPullback (P := @Flat) w.flip inferInstance
  have : Surjective g := MorphismProperty.of_isPullback (P := @Surjective) w.flip inferInstance
  have : QuasiCompact g := MorphismProperty.of_isPullback (P := @QuasiCompact) w.flip inferInstance
  exact existsUnique_idealOfFpqc g _ (abelEvaluationZeroIdeal_fpqc_compatible f p c L hL hc)

set_option backward.isDefEq.respectTransparency false in
/-- A degree-`d` canonical evaluation divisor of a local Picard representative
descends to an actual relative effective Cartier divisor of degree `d`. -/
theorem exists_effectiveCartier_degree_abelEvaluation_of_fpqc_picard_rep
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
    {V T : Over S} (p : V ⟶ T) [Flat p.left] [Surjective p.left] [QuasiCompact p.left]
    (c : (relativePicardFppfSheaf f).obj.obj (op T)) (L : InvertibleSheaf (pullback V.hom f))
    (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V.left
      ((pushforward (pullback.fst V.hom f)).obj L.obj))
    (hc : (relativePicardFppfSheaf f).obj.map p.op c =
      (relativePicardToFppfSheaf f).app (op V) (relativePicardAddPresheafMk f (op V)
        (LineBundleClass.mk L)))
    (d : ℕ) (hD : let q := pullback.fst V.hom f
      let I := abelEvaluationZeroIdeal q L hL
      I.IsRelativeEffectiveCartier q ∧ (I.subschemeι ≫ q).finrank = fun _ ↦ d) :
    ∃ I : (pullback T.hom f).IdealSheafData,
      I.IsRelativeEffectiveCartier (pullback.fst T.hom f) ∧
      (I.subschemeι ≫ pullback.fst T.hom f).finrank = (fun _ ↦ d) ∧
      I.comap ((Over.pullback f).map p).left =
        abelEvaluationZeroIdeal (pullback.fst V.hom f) L hL := by
  let I := abelEvaluationZeroIdeal (pullback.fst V.hom f) L hL
  let hI := hD.1
  let Z : (finiteFlatHilbertSubfunctor f d).toFunctor.obj (op V) :=
    degreeDivisorEquivFiniteFlatSubscheme f d V ⟨⟨I, hI⟩, hD.2⟩
  obtain ⟨H, hH, _⟩ := existsUnique_hilbertFamilyOfFpqc p Z
    (abelEvaluationZeroIdeal_fpqc_compatible f p c L hL hc)
  obtain ⟨hf, hfl, hp, hd⟩ := H.property
  exact ⟨H.val, isRelativeEffectiveCartier_of_finite_flat (pullback.fst T.hom f) H.val, hd,
    congrArg Subtype.val hH⟩

end

end GonalityDensity

#print axioms GonalityDensity.abelEvaluationZeroIdeal_comap_eq_of_picard_cover
#print axioms GonalityDensity.existsUnique_abelEvaluationZeroIdeal_of_fpqc_picard_rep
#print axioms GonalityDensity.abelEvaluationZeroIdeal_fpqc_compatible
#print axioms GonalityDensity.exists_effectiveCartier_degree_abelEvaluation_of_fpqc_picard_rep
