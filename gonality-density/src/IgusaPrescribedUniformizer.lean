import TauCeti.AlgebraicGeometry.Fibers
import IgusaPrescribedTranslation
import IgusaPrescribedSpecialization
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.RingTheory.DiscreteValuationRing.Etale
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

/-! # The uniformizer of a good-reduction elliptic model at the special fibre -/
open AlgebraicGeometry CategoryTheory IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
namespace IgusaPrescribedPairing
noncomputable section
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (E : WeierstrassCurve R) [E.IsElliptic]
private abbrev κ := ResidueField R
private abbrev W := E.map (residue R)
private abbrev i := E.projModelBaseChange (residue R)
private abbrev η := genericPoint (W E).projModel
private abbrev ξ := i E (η E)
private abbrev A := E.projModel.presheaf.stalk (ξ E)


/-- Inclusion of the base trait in the local ring at the generic point of its special fibre. -/
def projModelVerticalBaseMap : R →+* A E :=
  ((E.projModelOver.stalkMap (ξ E)).hom.comp
    (Spec.stalkIso (.of R) (E.projModelOver (ξ E))).inv.hom).comp
      (algebraMap R (Localization.AtPrime (E.projModelOver (ξ E)).asIdeal))

private theorem stalk_span_over_residue
    {X Y : Scheme.{u}} [IsIntegral Y]
    (b : X ⟶ Spec (.of R)) (i : Y ⟶ X) (c : Y ⟶ Spec (.of (ResidueField R)))
    (H : IsPullback i c b (Spec.map (CommRingCat.ofHom (residue R))))
    (π : R) (hπ : Irreducible π) :
    let y := genericPoint Y
    let x := i y
    let f := ((b.stalkMap x).hom.comp (Spec.stalkIso (.of R) (b x)).inv.hom).comp
      (algebraMap R (Localization.AtPrime (b x).asIdeal))
    maximalIdeal (X.presheaf.stalk x) = Ideal.span {f π} := by
  dsimp only
  let s := Spec.map (CommRingCat.ofHom (residue R))
  let : IsClosedImmersion s := isClosedImmersion_Spec_map_residue R
  let : IsClosedImmersion i := MorphismProperty.of_isPullback H.flip (inferInstanceAs (IsClosedImmersion s))
  let y := genericPoint Y
  let x := i y
  have hk : RingHom.ker (i.stalkMap y).hom = maximalIdeal (X.presheaf.stalk x) :=
    IsLocalRing.ker_eq_maximalIdeal (show X.presheaf.stalk x →+* Y.functionField from
      (i.stalkMap y).hom) (i.stalkMap_surjective y)
  rw [← hk, Scheme.Hom.ker_stalkMap_of_isClosedImmersion,
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback s H, Scheme.IdealSheafData.stalkIdeal_comap]
  dsimp only [s]
  rw [Scheme.Hom.ker_Spec_map, Scheme.IdealSheafData.stalkIdeal_ofIdealTop_map_ΓSpecIso_inv]
  rw [show RingHom.ker (CommRingCat.ofHom (residue R)).hom = maximalIdeal R from IsLocalRing.ker_residue]
  rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
    Ideal.map_span, Set.image_singleton]
  rfl

omit [E.IsElliptic] in
/-- The actual vertical stalk is a DVR and every base uniformizer generates its maximal ideal. -/
theorem projModelVertical_isDVR_uniformizer (π : R) (hπ : Irreducible π) :
    IsDiscreteValuationRing (A E) ∧ Irreducible (projModelVerticalBaseMap E π) := by
  let x := E.projModelOver (ξ E)
  have hinj : Function.Injective (projModelVerticalBaseMap E) :=
    (E.projModelOver.stalkMap_injective_of_isDominant _).comp
      ((ConcreteCategory.bijective_of_isIso (Spec.stalkIso (.of R) x).inv).injective.comp
        (IsLocalization.injective _ x.asIdeal.primeCompl_le_nonZeroDivisors))
  have hn : projModelVerticalBaseMap E π ≠ 0 := (map_ne_zero_iff _ hinj).mpr hπ.ne_zero
  have hm := stalk_span_over_residue E.projModelOver (i E) (W E).projModelOver
    (E.isPullback_projModelBaseChange _) π hπ
  change maximalIdeal (A E) = Ideal.span {projModelVerticalBaseMap E π} at hm
  have hf : ¬ IsField (A E) := fun h => hn (Ideal.span_singleton_eq_bot.mp
    (hm.symm.trans (isField_iff_maximalIdeal_eq.mp h)))
  have hprin : (maximalIdeal (A E)).IsPrincipal := ⟨⟨_, hm⟩⟩
  let : IsDiscreteValuationRing (A E) :=
    ((IsDiscreteValuationRing.TFAE (A E) hf).out 1 5).mpr hprin
  exact ⟨inferInstance,(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hm⟩

#print axioms projModelVertical_isDVR_uniformizer
end
end IgusaPrescribedPairing

