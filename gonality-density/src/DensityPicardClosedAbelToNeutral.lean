import DensityPicardDegreeComponentClosed
import DensityPicardComponentCompatibility
import TauCeti.AlgebraicGeometry.GroupScheme.Separated

/-!
# The Abel immersion in the neutral Picard scheme

The proper neutral component makes the full Picard scheme separated.
Translating the represented degree of the Abel map by a base degree
class then realizes the same closed immersion in the neutral component.
-/

open CategoryTheory AlgebraicGeometry Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

section Separated

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}}
  [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)

variable [HasPicardScheme (C ↘ Spec (.of R))]
  [∀ d : ℤ, HasPicardComponent (C ↘ Spec (.of R)) d]

include π in
set_option backward.isDefEq.respectTransparency false in
/-- If the represented neutral component is proper, the full relative
Picard scheme is separated. -/
theorem isSeparated_picardScheme_of_proper_neutral [IsProper (picardComponent f 0).hom] :
    IsSeparated (picardScheme f).hom := by
  let J := picardComponent f 0
  let e := η[J].left
  have he : e ≫ J.hom = 𝟙 S := Over.w η[J]
  have : IsProper (e ≫ J.hom) := he ▸ inferInstanceAs (IsProper (𝟙 S))
  have : Mono (e ≫ J.hom) := he ▸ inferInstanceAs (Mono (𝟙 S))
  have : IsClosedImmersion e := (IsClosedImmersion.iff_isProper_and_mono _).mpr
    ⟨IsProper.of_comp e J.hom, mono_of_mono e J.hom⟩
  have : IsClosedImmersion (picardComponentι f 0).left :=
    isClosedImmersion_picardComponentι_of_finite_to_projectiveLine π 0
  have hUnit : η[J] ≫ picardComponentι f 0 = η[picardScheme f] :=
    IsMonHom.one_hom (picardComponentι f 0)
  have : IsClosedImmersion η[picardScheme f].left := by
    rw [← hUnit, Over.comp_left]
    exact inferInstanceAs (IsClosedImmersion (e ≫ (picardComponentι f 0).left))
  exact isSeparated_of_isClosedImmersion_one (picardScheme f)

end Separated

section ClosedAbel

variable {S C : Scheme.{u}} (f : C ⟶ S)
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
  [HasPicardScheme f] {d : ℕ} [HasPicardComponent f 0] [HasPicardComponent f (d : ℤ)]
  {H : Over S} (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)

set_option backward.isDefEq.respectTransparency false in
/-- Translation by a specified degree class turns the closed Abel map
into a closed immersion in the neutral Picard scheme. The factorization
recovers the original Abel map by inverse translation. -/
theorem exists_closedAbelToNeutral_of_degreeClass
    (a : (relativePicardDegreeFppfSubfunctor f (d : ℤ)).toFunctor.obj
      (op (Over.mk (𝟙 S))))
    [IsClosedImmersion (effectiveDivisorAbelMorphism f r).left]
    [IsClosedImmersion (picardComponentι f (d : ℤ)).left] :
    ∃ (b : H ⟶ picardComponent f 0) (e : picardComponent f (d : ℤ) ≅ picardComponent f 0),
      IsClosedImmersion b.left ∧
        b ≫ e.inv ≫ picardComponentι f (d : ℤ) = effectiveDivisorAbelMorphism f r := by
  let R := picardComponentRepresentableBy f (d : ℤ)
  let c := effectiveDivisorComponentAbelMorphism f r R
  let u := picardComponentι f (d : ℤ)
  have hc : c ≫ u = effectiveDivisorAbelMorphism f r := by
    apply (picardSchemeRepresentableBy f).homEquiv.injective
    rw [picardSchemeRepresentableBy_homEquiv_comp_picardComponentι]
    have hc' := homEquiv_comp_effectiveDivisorComponentAbelMorphism f r R (𝟙 H)
    have hr := homEquiv_comp_effectiveDivisorAbelMorphism f r (𝟙 H)
    simpa only [Category.id_comp] using hc'.trans hr.symm
  have : IsClosedImmersion (c.left ≫ u.left) := by
    change IsClosedImmersion (c ≫ u).left
    rw [hc]
    infer_instance
  have : IsClosedImmersion c.left := IsClosedImmersion.of_comp_isClosedImmersion c.left u.left
  let e := R.uniqueUpToIso (picardDegreeRepresentableByOfClass f a (picardComponentRepresentableBy f 0))
  have : IsIso e.hom.left := (Over.forget S).map_isIso e.hom
  refine ⟨c ≫ e.hom, e, ?_, ?_⟩
  · exact inferInstanceAs (IsClosedImmersion (c.left ≫ e.hom.left))
  · rw [Category.assoc, Iso.hom_inv_id_assoc, hc]

end ClosedAbel

section BaseChange

open CategoryTheory.Limits

variable {X S U : Scheme.{u}} (f : X ⟶ S) (g : U ⟶ S)
  [IsProper f]
  [HasPicardScheme f] (d : ℤ) [HasPicardComponent f d]
  [HasPicardComponent (pullback.fst g f) d]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical degree-component inclusion stays open and closed on
arbitrary base changes if the original inclusion has both properties. -/
theorem isClopen_picardComponentι_of_baseChange
    [IsClosedImmersion (picardComponentι f d).left]
    [IsOpenImmersion (picardComponentι f d).left] :
    IsClosedImmersion (picardComponentι (pullback.fst g f) d).left ∧
      IsOpenImmersion (picardComponentι (pullback.fst g f) d).left := by
  let e := picardDegreeComponentBaseChangeIso f g d
  let E := picardSchemeBaseChangeIso f g
  let j := (Over.pullback g).map (picardComponentι f d)
  let k := picardComponentι (pullback.fst g f) d
  have he := congrArg Over.Hom.left (picardDegreeComponentBaseChangeIso_hom_comp_ι f g d)
  change e.hom.left ≫ j.left = k.left ≫ E.hom.left at he
  have : IsIso e.hom.left := (Over.forget U).map_isIso e.hom
  have : IsIso E.hom.left := (Over.forget U).map_isIso E.hom
  have hj := (Over.isPullback_pullback_map_left g (picardComponentι f d)).flip
  have : IsClosedImmersion j.left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hj inferInstance
  have : IsOpenImmersion j.left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hj inferInstance
  exact ⟨(MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ E.hom.left).mp
      (he ▸ inferInstanceAs (IsClosedImmersion (e.hom.left ≫ j.left))),
    (MorphismProperty.cancel_right_of_respectsIso (P := @IsOpenImmersion) _ E.hom.left).mp
      (he ▸ inferInstanceAs (IsOpenImmersion (e.hom.left ≫ j.left)))⟩

end BaseChange

#print axioms isSeparated_picardScheme_of_proper_neutral
#print axioms exists_closedAbelToNeutral_of_degreeClass
#print axioms isClopen_picardComponentι_of_baseChange

end
end GonalityDensity
