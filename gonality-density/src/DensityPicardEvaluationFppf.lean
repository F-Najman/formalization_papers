import DensityAbelActualFibres
import DensityPicardEvaluationUniqueness
import TauCeti.AlgebraicGeometry.IdealSheaf.FaithfullyFlat

/-!
# Independence of the canonical Abel divisor on the fppf Picard sheaf

For two actual line bundles representing the same relative fppf Picard point,
use a covering sieve that identifies their classes. Flat base change
identifies the pulled back evaluation ideals, and faithful flatness detects
equality on the original scheme.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData Scheme.Modules

namespace GonalityDensity

universe u

noncomputable section

/-- Equality of ideals is local on a jointly surjective family of flat morphisms. -/
theorem idealSheaf_eq_of_flat_cover {X : Scheme.{u}} {ι : Type u} {Y : ι → Scheme.{u}}
    (g : ∀ i, Y i ⟶ X) (hflat : ∀ i, Flat (g i)) (hsurj : ∀ x : X, ∃ i, x ∈ Set.range (g i))
    {I J : X.IdealSheafData} (h : ∀ i, I.comap (g i) = J.comap (g i)) : I = J := by
  let a := Sigma.desc g
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  have ha : Flat a := IsZariskiLocalAtSource.sigmaDesc (P := @Flat) hflat
  have hsurj' : Surjective a := Surjective.sigmaDesc_of_union_range_eq_univ
    (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (hsurj x))
  apply (comap_inj_of_flat_of_surjective a).mp
  apply ext_of_comap_openCover (sigmaOpenCover Y)
  intro i
  change ι at i
  change (I.comap a).comap (Sigma.ι Y i) = (J.comap a).comap (Sigma.ι Y i)
  rw [← comap_comp, ← comap_comp, show Sigma.ι Y i ≫ a = g i from Sigma.ι_comp_desc g i]
  exact h i

private theorem exists_flat_mem_covering_sieve {S : Scheme.{u}} {T : Over S}
    {Q : Sieve T} (hQ : Q ∈ (Scheme.fppfTopology.over S) T) (t : T.left) :
    ∃ (U : Over S) (a : U ⟶ T), Q a ∧ Flat a.left ∧ t ∈ Set.range a.left := by
  rw [GrothendieckTopology.mem_over_iff] at hQ
  have : Scheme.fppfPrecoverage.HasIsos := ⟨fun f _ ↦ f.singleton_mem_fppfPrecoverage⟩
  change Sieve.overEquiv T Q ∈ Scheme.fppfPrecoverage.toGrothendieck T.left at hQ
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hQ
  obtain ⟨R, hR, hle⟩ := hQ
  obtain ⟨_, _, hp, ht⟩ := hR.1 t
  cases hp with
  | @of U g hg =>
    let a : Over.mk (g ≫ T.hom) ⟶ T := Over.homMk g
    exact ⟨_, a, (Sieve.overEquiv_iff Q g).mp (hle U g hg), (hR.2 hg).1, ht⟩

set_option backward.isDefEq.respectTransparency false in
/-- Canonical evaluation gives the same divisor for representatives of the same
relative fppf Picard point, as soon as their direct images are line bundles. -/
theorem abelEvaluationZeroIdeal_eq_of_fppfPicard_class
    {S X : Scheme.{u}} (f : X ⟶ S) (T : Over S)
    [QuasiCompact (pullback.fst T.hom f)] [QuasiSeparated (pullback.fst T.hom f)]
    (L M : InvertibleSheaf (pullback T.hom f))
    (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T.left
      ((pushforward (pullback.fst T.hom f)).obj L.obj))
    (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T.left
      ((pushforward (pullback.fst T.hom f)).obj M.obj))
    (h : (relativePicardToFppfSheaf f).app (op T)
        (relativePicardAddPresheafMk f (op T) (LineBundleClass.mk L)) =
      (relativePicardToFppfSheaf f).app (op T)
        (relativePicardAddPresheafMk f (op T) (LineBundleClass.mk M))) :
    abelEvaluationZeroIdeal (pullback.fst T.hom f) L hL =
      abelEvaluationZeroIdeal (pullback.fst T.hom f) M hM := by
  let Q := pullbackClassEqualitySieve f (LineBundleClass.mk L) (LineBundleClass.mk M)
  have hQ : Q ∈ (Scheme.fppfTopology.over S) T := exists_fppf_cover_pullback_class_eq f _ _ h
  choose U a ha hflat hsurj using exists_flat_mem_covering_sieve hQ
  let g (t : T.left) := ((Over.pullback f).map (a t)).left
  have w (t : T.left) : IsPullback (g t) (pullback.fst (U t).hom f)
      (pullback.fst T.hom f) (a t).left := Over.isPullback_pullback_map_left f (a t)
  apply idealSheaf_eq_of_flat_cover g
  · intro t
    exact MorphismProperty.of_isPullback (P := @Flat) (w t).flip (hflat t)
  · intro x
    let t := pullback.fst T.hom f x
    obtain ⟨y, hy⟩ := hsurj t
    obtain ⟨z, hzx, -⟩ := Scheme.exists_preimage_of_isPullback (w t) x y hy.symm
    exact ⟨t, z, hzx⟩
  · intro t
    have := hflat t
    let FL := (InvertibleSheaf.pullback (g t)).obj L
    let FM := (InvertibleSheaf.pullback (g t)).obj M
    have hclass : LineBundleClass.mk FL = LineBundleClass.mk FM := by
      have ht := ha t
      change LineBundleClass.pullback (g t) (LineBundleClass.mk L) =
        LineBundleClass.pullback (g t) (LineBundleClass.mk M) at ht
      simpa only [LineBundleClass.pullback_mk] using ht
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hclass
    let hNg (B : InvertibleSheaf (pullback T.hom f))
        (hB : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T.left
          ((pushforward (pullback.fst T.hom f)).obj B.obj)) :
        TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (U t).left
          ((pushforward (pullback.fst (U t).hom f)).obj ((Scheme.Modules.pullback (g t)).obj B.obj)) :=
      isInvertible_pushforward_pullback_of_flat (w t) B hB
    exact (abelEvaluationZeroIdeal_comap_of_flat (w t) L hL (hNg L hL)).trans
      ((abelEvaluationZeroIdeal_eq_of_iso _ FL FM (hNg L hL) (hNg M hM) e).trans
        (abelEvaluationZeroIdeal_comap_of_flat (w t) M hM (hNg M hM)).symm)

end

end GonalityDensity

#print axioms GonalityDensity.idealSheaf_eq_of_flat_cover
#print axioms GonalityDensity.abelEvaluationZeroIdeal_eq_of_fppfPicard_class
