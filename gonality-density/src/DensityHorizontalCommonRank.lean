import DensityCartierCutDimension
import TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.RingTheory.CohenMacaulay.Quotient

/-!
# Common degree of finite horizontal divisors on every curve section
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Order
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

open Scheme

set_option backward.isDefEq.respectTransparency false in
/-- A point on a subscheme finite over the base is closed in the
scheme-theoretic fiber of the ambient family over its image. -/
theorem isClosed_asFiber_of_finite_subscheme {X A : Scheme.{u}} (f : X ⟶ A)
    (I : X.IdealSheafData) [IsFinite (I.subschemeι ≫ f)] (x : I.subscheme) :
    IsClosed ({f.asFiber (I.subschemeι x)} : Set (f.fiber (f (I.subschemeι x)))) := by
  let y := I.subschemeι x
  let a := f y
  let F := f.fiber a
  let j := f.fiberι a
  let p := f.fiberToSpecResidueField a
  let J := I.comap j
  let z := f.asFiber y
  have hy : y ∈ (I.support : Set X) := by
    rw [← I.range_subschemeι]
    exact Set.mem_range_self x
  have hz : z ∈ (J.support : Set F) := by
    change z ∈ ((I.comap j).support : Set F)
    rw [IdealSheafData.support_comap]
    change j z ∈ I.support
    rw [f.fiberι_asFiber]
    exact hy
  obtain ⟨w, hw⟩ : z ∈ Set.range J.subschemeι := by rwa [J.range_subschemeι]
  let r := IdealSheafData.subschemeMap J I j (I.le_map_comap j)
  have hF : IsPullback j p f (A.fromSpecResidueField a) :=
    IsPullback.of_hasPullback f (A.fromSpecResidueField a)
  have hQ : IsPullback (J.subschemeι ≫ p) r (A.fromSpecResidueField a) (I.subschemeι ≫ f) :=
    (I.isPullback_comap_subschemeι j).paste_horiz hF.flip
  have hFin : IsFinite (J.subschemeι ≫ p) :=
    MorphismProperty.of_isPullback (P := @IsFinite) hQ.flip inferInstance
  have hArt : IsLocallyArtinian J.subscheme :=
    IsLocallyArtinian.of_locallyQuasiFinite (J.subschemeι ≫ p)
  have hcw : IsClosed ({w} : Set J.subscheme) := isClosed_discrete _
  have hc := J.subschemeι.isClosedEmbedding.isClosedMap {w} hcw
  simpa only [Set.image_singleton, hw] using hc

set_option backward.isDefEq.respectTransparency false in
private theorem ringKrullDim_stalk_eq_add_one_of_closed_asFiber
    {X A : Scheme.{u}} [IsLocallyNoetherian A] (f : X ⟶ A)
    [SmoothOfRelativeDimension 1 f] (y : X)
    (h : IsClosed ({f.asFiber y} : Set (f.fiber (f y)))) :
    ringKrullDim (X.presheaf.stalk y) = ringKrullDim (A.presheaf.stalk (f y)) + 1 := by
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hNoeth : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hrel : SmoothOfRelativeDimension 1 (pullback.snd f (A.fromSpecResidueField (f y))) :=
    inferInstance
  have hrel' : SmoothOfRelativeDimension 1 (f.fiberToSpecResidueField (f y)) := hrel
  have hclosed := coheight_eq_of_isClosed_of_smoothOfRelativeDimension
    (f.fiberToSpecResidueField (f y)) (n := 1) h
  let e := f.fiberHomeo (f y)
  let e' : f.fiber (f y) ≃o f ⁻¹' {f y} :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro u v
        change f.fiberι (f y) v ⤳ f.fiberι (f y) u ↔ v ⤳ u
        exact (f.fiberι (f y)).isEmbedding.isInducing.specializes_iff }
  have hy : e' (f.asFiber y) = (⟨y, rfl⟩ : f ⁻¹' {f y}) := by
    change e (e.symm (⟨y, rfl⟩ : f ⁻¹' {f y})) = _
    exact e.apply_symm_apply _
  have hco : coheight (⟨y, rfl⟩ : f ⁻¹' {f y}) = 1 := by
    rw [← hy, coheight_orderIso e']
    exact hclosed
  have hdim := f.coheight_eq_coheight_add_coheight_preimage (Flat.generalizingMap f) y
  rw [hco] at hdim
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight]
  exact_mod_cast hdim

set_option backward.isDefEq.respectTransparency false in
/-- A finite effective Cartier divisor in an integral smooth relative curve
over a regular locally Noetherian base is flat over that base. -/
theorem flat_finite_cartier_of_smooth_relative_curve
    {X A : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian A]
    [∀ y : A, IsRegularLocalRing (A.presheaf.stalk y)]
    (f : X ⟶ A) [SmoothOfRelativeDimension 1 f] {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) [IsFinite (I.subschemeι ≫ f)] :
    Flat (I.subschemeι ≫ f) := by
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hNoeth : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hINoeth : IsLocallyNoetherian I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  apply Flat.of_stalkMap
  intro x
  let y := I.subschemeι x
  let R := X.presheaf.stalk y
  let T := I.subscheme.presheaf.stalk x
  let d := I.subschemeι ≫ f
  let : Algebra R T := (I.subschemeι.stalkMap x).hom.toAlgebra
  have hR : IsRegularLocalRing R := isRegularLocalRing_stalk_of_smooth f y
  obtain ⟨U, hyU, a, _, ha⟩ := (IdealSheafData.isEffectiveCartier_iff I).mp hI y
  let g : R := X.presheaf.germ U.val y hyU a
  have hker : RingHom.ker (algebraMap R T) = Ideal.ofList [g] := by
    change RingHom.ker (I.subschemeι.stalkMap x).hom = _
    rw [Scheme.Hom.ker_stalkMap_of_isClosedImmersion, IdealSheafData.ker_subschemeι]
    change I.stalkIdeal y = _
    rw [I.stalkIdeal_eq_map U y hyU, ha, Ideal.map_span, Set.image_singleton]
    simp [Ideal.ofList]
    rfl
  have hdrop := ringKrullDim_cartier_subscheme_stalk_add_one hI x
  have hcm : Module.IsCohenMacaulay T T :=
    Module.IsCohenMacaulay.of_surjective_of_ringKrullDim_add_length_eq
      (IsRegularLocalRing.isCohenMacaulay (R := R)) (I.subschemeι.stalkMap_surjective x)
      [g] hker (by simpa only [List.length_singleton, Nat.cast_one] using hdrop)
  have hAmbient := ringKrullDim_stalk_eq_add_one_of_closed_asFiber f y
    (isClosed_asFiber_of_finite_subscheme f I x)
  have hdm : ringKrullDim T + 1 = ringKrullDim (A.presheaf.stalk (d x)) + 1 :=
    hdrop.trans hAmbient
  have hdm' : ringKrullDim T = ringKrullDim (A.presheaf.stalk (d x)) :=
    le_antisymm ((ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp hdm.le)
      ((ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp hdm.ge)
  exact d.flat_stalkMap_of_isCohenMacaulay_of_quasiFiniteAt (d.quasiFiniteAt x) hcm hdm'

set_option backward.isDefEq.respectTransparency false in
/-- The degree of a finite effective Cartier divisor in a smooth relative curve
over an integral regular base is constant on every Cartesian restriction,
including one whose base is disconnected. -/
theorem finrank_finite_cartier_cartesian_restriction
    {X A Y B : Scheme.{u}} [IsIntegral X] [IsIntegral A] [IsLocallyNoetherian A]
    [∀ y : A, IsRegularLocalRing (A.presheaf.stalk y)]
    (f : X ⟶ A) [SmoothOfRelativeDimension 1 f] {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) [IsFinite (I.subschemeι ≫ f)]
    {j : Y ⟶ X} {g : Y ⟶ B} {i : B ⟶ A} (h : IsPullback j g f i) :
    letI : Flat (I.subschemeι ≫ f) := flat_finite_cartier_of_smooth_relative_curve f hI
    let J := I.comap j
    ∃ (_ : IsFinite (J.subschemeι ≫ g)) (_ : Flat (J.subschemeι ≫ g)),
      ∀ b : B, (J.subschemeι ≫ g).finrank b = (I.subschemeι ≫ f).finrank (genericPoint A) := by
  have hFlat : Flat (I.subschemeι ≫ f) := flat_finite_cartier_of_smooth_relative_curve f hI
  let J := I.comap j
  let l := IdealSheafData.subschemeMap J I j (I.le_map_comap j)
  have hpb : IsPullback l (J.subschemeι ≫ g) (I.subschemeι ≫ f) i :=
    I.isPullback_subschemeMap_comap _ h
  have hfin : IsFinite (J.subschemeι ≫ g) :=
    MorphismProperty.of_isPullback (P := @IsFinite) hpb inferInstance
  have hflat : Flat (J.subschemeι ≫ g) :=
    MorphismProperty.of_isPullback (P := @Flat) hpb inferInstance
  refine ⟨hfin, hflat, fun b ↦ ?_⟩
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb]
  have hfp : LocallyOfFinitePresentation (I.subschemeι ≫ f) :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType).mpr inferInstance
  exact (I.subschemeι ≫ f).isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ _

end

end GonalityDensity

#print axioms GonalityDensity.isClosed_asFiber_of_finite_subscheme
#print axioms GonalityDensity.flat_finite_cartier_of_smooth_relative_curve
#print axioms GonalityDensity.finrank_finite_cartier_cartesian_restriction
