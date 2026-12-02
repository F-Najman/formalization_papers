import DensityDivisorRepresentability
import Mathlib.AlgebraicGeometry.RelativeGluing
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.CategoryTheory.Sites.Over
import TauCeti.AlgebraicGeometry.Cover.Directed
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-!
# Zariski descent for ideal sheaves

Compatible local ideals are glued by gluing their closed subschemes over the
ambient scheme. This works on arbitrary open covers, with the scheme structure
of each closed subscheme retained.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {X : Scheme.{u}}

/-- Equality of the two restrictions on each overlap of an open cover. -/
def OpenCoverIdealCompatible (𝒰 : X.OpenCover) (I : ∀ i, (𝒰.X i).IdealSheafData) : Prop :=
  ∀ i j, (I i).comap (pullback.fst (𝒰.f i) (𝒰.f j)) =
    (I j).comap (pullback.snd (𝒰.f i) (𝒰.f j))

private theorem OpenCoverIdealCompatible.comap_eq {𝒰 : X.OpenCover}
    {I : ∀ i, (𝒰.X i).IdealSheafData} (hI : OpenCoverIdealCompatible 𝒰 I)
    {Y : Scheme.{u}} {i j : 𝒰.I₀} (a : Y ⟶ 𝒰.X i) (b : Y ⟶ 𝒰.X j)
    (h : a ≫ 𝒰.f i = b ≫ 𝒰.f j) :
    (I i).comap a = (I j).comap b := by
  have hh := congrArg (fun J : (pullback (𝒰.f i) (𝒰.f j)).IdealSheafData ↦
    J.comap (pullback.lift a b h)) (hI i j)
  simpa only [← comap_comp, pullback.lift_fst, pullback.lift_snd] using hh

section Directed

variable (𝒰 : X.OpenCover) [Category 𝒰.I₀] [𝒰.LocallyDirected]
  (I : ∀ i, (𝒰.X i).IdealSheafData)
  (hI : ∀ {i j} (a : i ⟶ j), (I j).comap (𝒰.trans a) = I i)

private def idealTransition {i j : 𝒰.I₀} (a : i ⟶ j) :
    (I i).subscheme ⟶ (I j).subscheme :=
  subschemeMap (I i) (I j) (𝒰.trans a) (le_map_iff_comap_le.mpr (hI a).le)

@[reassoc (attr := simp)]
private theorem idealTransition_subschemeι {i j : 𝒰.I₀} (a : i ⟶ j) :
    idealTransition 𝒰 I hI a ≫ (I j).subschemeι = (I i).subschemeι ≫ 𝒰.trans a :=
  subschemeMap_subschemeι _ _ _ _

private def idealGluingFunctor : 𝒰.I₀ ⥤ Scheme.{u} where
  obj i := (I i).subscheme
  map a := idealTransition 𝒰 I hI a
  map_id i := by
    apply (cancel_mono (I i).subschemeι).mp
    simp
  map_comp {i j k} a b := by
    apply (cancel_mono (I k).subschemeι).mp
    simp [Category.assoc]

private def idealGluingNatTrans : idealGluingFunctor 𝒰 I hI ⟶ 𝒰.functorOfLocallyDirected where
  app i := (I i).subschemeι
  naturality _ _ a := idealTransition_subschemeι 𝒰 I hI a

private def idealGluingData : 𝒰.RelativeGluingData where
  functor := idealGluingFunctor 𝒰 I hI
  natTrans := idealGluingNatTrans 𝒰 I hI
  equifibered {i j} a := by
    change IsPullback (idealTransition 𝒰 I hI a) (I i).subschemeι (I j).subschemeι (𝒰.trans a)
    apply IsPullback.flip
    apply isPullback_of_isClosedImmersion
    · exact (idealTransition_subschemeι 𝒰 I hI a).symm
    · rw [ker_subschemeι, ker_subschemeι, hI a]

include hI in
/-- Compatible ideals on a locally directed open cover glue to a unique ideal. -/
theorem existsUnique_idealOfLocallyDirectedOpenCover [Small.{u} 𝒰.I₀] [Quiver.IsThin 𝒰.I₀] :
    ∃! J : X.IdealSheafData, ∀ i, J.comap (𝒰.f i) = I i := by
  let D := idealGluingData 𝒰 I hI
  have hPB (i : 𝒰.I₀) : IsPullback (I i).subschemeι (colimit.ι D.functor i) (𝒰.f i) D.toBase :=
    show IsPullback (D.natTrans.app i) (colimit.ι D.functor i) (𝒰.f i) D.toBase from
      D.isPullback_natTrans_ι_toBase i
  have : IsClosedImmersion D.toBase := by
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) 𝒰]
    intro i
    change IsClosedImmersion (pullback.snd D.toBase (𝒰.f i))
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) (hPB i).flip.isoPullback.hom,
      (hPB i).flip.isoPullback_hom_snd]
    infer_instance
  have hrestrict (i : 𝒰.I₀) : D.toBase.ker.comap (𝒰.f i) = I i :=
    (ker_eq_comap_of_isPullback D.toBase (hPB i)).symm.trans (I i).ker_subschemeι
  refine ⟨D.toBase.ker, hrestrict, fun J hJ ↦ ?_⟩
  exact Scheme.IdealSheafData.ext_of_comap_openCover 𝒰 (fun i ↦ (hJ i).trans (hrestrict i).symm)

end Directed

/-- Compatible ideal sheaves glue uniquely on an arbitrary open cover. -/
theorem existsUnique_idealOfOpenCover (𝒰 : X.OpenCover)
    (I : ∀ i, (𝒰.X i).IdealSheafData) (hI : OpenCoverIdealCompatible 𝒰 I) :
    ∃! J : X.IdealSheafData, ∀ i, J.comap (𝒰.f i) = I i := by
  let 𝒱 := 𝒰.directedRefinement
  let ρ := 𝒰.fromDirectedRefinement
  let K (i : 𝒱.I₀) := (I (ρ.s₀ i)).comap (ρ.h₀ i)
  have hK {i j : 𝒱.I₀} (a : i ⟶ j) : (K j).comap (𝒱.trans a) = K i := by
    change ((I (ρ.s₀ j)).comap (ρ.h₀ j)).comap (𝒱.trans a) = K i
    rw [← comap_comp]
    apply hI.comap_eq
    rw [Category.assoc, ρ.w₀, 𝒱.trans_map, ρ.w₀]
  obtain ⟨J, hJ, _⟩ := existsUnique_idealOfLocallyDirectedOpenCover 𝒱 K hK
  have hrestrict (i : 𝒰.I₀) : J.comap (𝒰.f i) = I i := by
    let v : 𝒱.I₀ := ⟨(𝒰.f i).opensRange, i, le_rfl⟩
    let e := (𝒰.f i).isoOpensRange
    have hv : J.comap (𝒱.f v) = (I i).comap e.inv := by
      rw [hJ v]
      exact hI.comap_eq (ρ.h₀ v) e.inv ((ρ.w₀ v).trans (𝒰.f i).isoOpensRange_inv_comp.symm)
    change J.comap (𝒰.f i).opensRange.ι = (I i).comap e.inv at hv
    rw [← comap_id (I i), ← e.hom_inv_id, comap_comp, ← hv, ← comap_comp,
      show e.hom ≫ (𝒰.f i).opensRange.ι = 𝒰.f i from (𝒰.f i).isoOpensRange_hom_ι]
  refine ⟨J, hrestrict, fun L hL ↦ ?_⟩
  exact Scheme.IdealSheafData.ext_of_comap_openCover 𝒰 fun i ↦ (hL i).trans (hrestrict i).symm

section Hilbert

variable {S : Scheme.{u}} {f : X ⟶ S} {d : ℕ} {T : Over S} (𝒰 : T.left.OpenCover)

/-- A member of an open cover of a test scheme, viewed over the Hilbert base. -/
abbrev hilbertTestOpen (i : 𝒰.I₀) : Over S := Over.mk (𝒰.f i ≫ T.hom)

/-- The restriction map from an open test to the original test. -/
abbrev hilbertTestOpenMap (i : 𝒰.I₀) : hilbertTestOpen 𝒰 i ⟶ T := Over.homMk (𝒰.f i)

private abbrev hilbertAmbientOpenMap (i : 𝒰.I₀) :
    pullback (hilbertTestOpen 𝒰 i).hom f ⟶ pullback T.hom f :=
  ((Over.pullback f).map (hilbertTestOpenMap 𝒰 i)).left

/-- The ambient base change of the open cover of a Hilbert test scheme. -/
def hilbertAmbientOpenCover : (pullback T.hom f).OpenCover where
  I₀ := 𝒰.I₀
  X i := pullback (hilbertTestOpen 𝒰 i).hom f
  f i := hilbertAmbientOpenMap 𝒰 i
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro x
      obtain ⟨i, y, hy⟩ := 𝒰.exists_eq (pullback.fst T.hom f x)
      obtain ⟨z, hz, _⟩ :=
        Scheme.exists_preimage_of_isPullback
          (Over.isPullback_pullback_map_left f (hilbertTestOpenMap 𝒰 i)) x y hy.symm
      exact ⟨i, z, hz⟩
    · intro i
      have : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
      exact MorphismProperty.of_isPullback
        (Over.isPullback_pullback_map_left f (hilbertTestOpenMap 𝒰 i)).flip this

private theorem of_openCover_cartesian
    {Y Z : Scheme.{u}} {p : Z ⟶ Y} (𝒱 : Y.OpenCover)
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    {V : 𝒱.I₀ → Scheme.{u}} (a : ∀ i, V i ⟶ Z) (b : ∀ i, V i ⟶ 𝒱.X i)
    (H : ∀ i, IsPullback (a i) (b i) p (𝒱.f i)) (h : ∀ i, P (b i)) : P p := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := P) 𝒱).mpr
  intro i
  change P (pullback.snd p (𝒱.f i))
  rw [← P.cancel_left_of_respectsIso (H i).isoPullback.hom, (H i).isoPullback_hom_snd]
  exact h i

/-- Compatible finite flat Hilbert families glue uniquely. Compatibility is equality of the
ambient ideal sheaves on overlaps. The glued family is finite, flat, locally finitely presented
and of the same constant rank. -/
theorem existsUnique_hilbertFamilyOfOpenCover
    (Z : ∀ i, (finiteFlatHilbertSubfunctor f d).toFunctor.obj (op (hilbertTestOpen 𝒰 i)))
    (hZ : OpenCoverIdealCompatible (hilbertAmbientOpenCover (f := f) 𝒰) (fun i ↦ (Z i).val)) :
    ∃! H : (finiteFlatHilbertSubfunctor f d).toFunctor.obj (op T),
      ∀ i, (finiteFlatHilbertSubfunctor f d).toFunctor.map (hilbertTestOpenMap 𝒰 i).op H = Z i := by
  obtain ⟨I, hI, hu⟩ := existsUnique_idealOfOpenCover (hilbertAmbientOpenCover (f := f) 𝒰)
    (fun i ↦ (Z i).val) hZ
  let q := pullback.fst T.hom f
  let p := I.subschemeι ≫ q
  let q' (i : 𝒰.I₀) := pullback.fst (hilbertTestOpen 𝒰 i).hom f
  let w (i : 𝒰.I₀) := hilbertAmbientOpenMap (f := f) 𝒰 i
  let L (i : 𝒰.I₀) := I.comap (w i)
  let p' (i : 𝒰.I₀) := (L i).subschemeι ≫ q' i
  have hl (i : 𝒰.I₀) : L i = (Z i).val := hI i
  have hp' (i : 𝒰.I₀) : IsFinite (p' i) ∧ Flat (p' i) ∧
      LocallyOfFinitePresentation (p' i) ∧ (p' i).finrank = fun _ ↦ d := by
    let P (J : (pullback (hilbertTestOpen 𝒰 i).hom f).IdealSheafData) :=
      let a := J.subschemeι ≫ q' i
      IsFinite a ∧ Flat a ∧ LocallyOfFinitePresentation a ∧ a.finrank = fun _ ↦ d
    change P (L i)
    rw [hl i]
    exact (Z i).property
  have Hq (i : 𝒰.I₀) : IsPullback (w i) (q' i) q (𝒰.f i) :=
    Over.isPullback_pullback_map_left f (hilbertTestOpenMap 𝒰 i)
  let a (i : 𝒰.I₀) := subschemeMap (L i) I (w i) (I.le_map_comap (w i))
  have Hp (i : 𝒰.I₀) : IsPullback (a i) (p' i) p (𝒰.f i) :=
    I.isPullback_subschemeMap_comap q (Hq i)
  have hfin : IsFinite p :=
    of_openCover_cartesian 𝒰 _ a p' Hp (fun i ↦ (hp' i).1)
  have : IsZariskiLocalAtTarget @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Flat.{u} (Q := @RingHom.Flat)
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u}
      (Q := @RingHom.FinitePresentation)
  have hflat : Flat p :=
    of_openCover_cartesian 𝒰 _ a p' Hp (fun i ↦ (hp' i).2.1)
  have hpres : LocallyOfFinitePresentation p :=
    of_openCover_cartesian 𝒰 _ a p' Hp (fun i ↦ (hp' i).2.2.1)
  have hrank : p.finrank = fun _ ↦ d := by
    funext x
    obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
    have hr := I.finrank_comap_of_isPullback q (w i) (q' i) (𝒰.f i) (Hq i) y
    exact hr.symm.trans (congrFun (hp' i).2.2.2 y)
  refine ⟨⟨I, hfin, hflat, hpres, hrank⟩, fun i ↦ Subtype.ext (hl i), fun H hH ↦ ?_⟩
  apply Subtype.ext
  apply hu H.val
  intro i
  exact congrArg Subtype.val (hH i)

private theorem hilbertAmbientOpenCompatible_of_arrowsCompatible
    (Z : ∀ i, (finiteFlatHilbertSubfunctor f d).toFunctor.obj (op (hilbertTestOpen 𝒰 i)))
    (h : Presieve.Arrows.Compatible (finiteFlatHilbertSubfunctor f d).toFunctor
      (hilbertTestOpenMap 𝒰) Z) :
    OpenCoverIdealCompatible (hilbertAmbientOpenCover (f := f) 𝒰) (fun i ↦ (Z i).val) := by
  intro i j
  let qi := hilbertAmbientOpenMap (f := f) 𝒰 i
  let qj := hilbertAmbientOpenMap (f := f) 𝒰 j
  let a := pullback.fst qi qj
  let b := pullback.snd qi qj
  let ai := a ≫ pullback.fst (hilbertTestOpen 𝒰 i).hom f
  let bj := b ≫ pullback.fst (hilbertTestOpen 𝒰 j).hom f
  let x := a ≫ pullback.snd (hilbertTestOpen 𝒰 i).hom f
  have hab : a ≫ qi = b ≫ qj := pullback.condition
  have hT : ai ≫ 𝒰.f i = bj ≫ 𝒰.f j := by
    have hc := congrArg (· ≫ pullback.fst T.hom f) hab
    simpa only [ai, bj, qi, qj, Category.assoc, Over.pullback_map_left, pullback.lift_fst,
      hilbertTestOpenMap, Over.homMk_left] using hc
  have hX : x = b ≫ pullback.snd (hilbertTestOpen 𝒰 j).hom f := by
    have hc := congrArg (· ≫ pullback.snd T.hom f) hab
    simpa only [x, qi, qj, Category.assoc, Over.pullback_map_left, pullback.lift_snd] using hc
  let V := Over.mk (ai ≫ (hilbertTestOpen 𝒰 i).hom)
  let α : V ⟶ hilbertTestOpen 𝒰 i := Over.homMk ai
  let β : V ⟶ hilbertTestOpen 𝒰 j := Over.homMk bj (by
    change bj ≫ (𝒰.f j ≫ T.hom) = ai ≫ (𝒰.f i ≫ T.hom)
    simpa only [Category.assoc] using congrArg (· ≫ T.hom) hT.symm)
  have hV : α ≫ hilbertTestOpenMap 𝒰 i = β ≫ hilbertTestOpenMap 𝒰 j :=
    Over.OverMorphism.ext hT
  have hc := congrArg Subtype.val (h i j V α β hV)
  change (Z i).val.comap ((Over.pullback f).map α).left =
    (Z j).val.comap ((Over.pullback f).map β).left at hc
  let l : pullback qi qj ⟶ pullback V.hom f :=
    pullback.lift (𝟙 _) x (by
      change 𝟙 _ ≫ (ai ≫ (hilbertTestOpen 𝒰 i).hom) = x ≫ f
      simp only [Category.id_comp, ai, x, Category.assoc, pullback.condition])
  have hl : l ≫ ((Over.pullback f).map α).left = a := by
    apply pullback.hom_ext
    · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst, α, Over.homMk_left,
        l, pullback.lift_fst_assoc, Category.id_comp, ai]
    · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_snd, l, x]
  have hl' : l ≫ ((Over.pullback f).map β).left = b := by
    apply pullback.hom_ext
    · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst, β, Over.homMk_left,
        l, pullback.lift_fst_assoc, Category.id_comp, bj]
    · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_snd, l, hX]
  have hh := congrArg (fun J : (pullback V.hom f).IdealSheafData ↦ J.comap l) hc
  change (Z i).val.comap a = (Z j).val.comap b
  simpa only [← comap_comp, hl, hl'] using hh

/-- The finite flat rank-`d` Hilbert functor is a sheaf on the relative big Zariski site. -/
theorem finiteFlatHilbert_isSheaf_zariski :
    Presieve.IsSheaf (Scheme.zariskiTopology.over S) (finiteFlatHilbertSubfunctor f d).toFunctor := by
  change Presieve.IsSheaf ((Scheme.precoverage @IsOpenImmersion).toGrothendieck.over S)
    (finiteFlatHilbertSubfunctor f d).toFunctor
  rw [over_toGrothendieck_eq_toGrothendieck_comap_forget,
    Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  intro T P hP
  have hP' : (Presieve.overEquiv T) P ∈ Scheme.precoverage @IsOpenImmersion T.left := hP
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_pretopology hP'
  have hcover : P = Presieve.ofArrows (hilbertTestOpen 𝒰) (hilbertTestOpenMap 𝒰) := by
    apply (Presieve.overEquiv T).injective
    rw [Presieve.overEquiv_apply, Presieve.overEquiv_apply, Presieve.map_ofArrows]
    exact h𝒰
  rw [hcover, Presieve.isSheafFor_arrows_iff]
  intro Z hZ
  exact existsUnique_hilbertFamilyOfOpenCover 𝒰 Z
    (hilbertAmbientOpenCompatible_of_arrowsCompatible 𝒰 Z hZ)

/-- The degree-`d` effective Cartier divisor functor of a smooth proper geometrically
integral relative curve is a Zariski sheaf. -/
theorem degreeDivisor_isSheaf_zariski [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyIntegral f] :
    Presieve.IsSheaf (Scheme.zariskiTopology.over S)
      (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor :=
  Presieve.isSheaf_iso _ (degreeDivisorIsoFiniteFlatHilbert f d).symm finiteFlatHilbert_isSheaf_zariski

end Hilbert

#print axioms existsUnique_idealOfLocallyDirectedOpenCover
#print axioms existsUnique_idealOfOpenCover
#print axioms existsUnique_hilbertFamilyOfOpenCover
#print axioms finiteFlatHilbert_isSheaf_zariski
#print axioms degreeDivisor_isSheaf_zariski

end

end GonalityDensity
