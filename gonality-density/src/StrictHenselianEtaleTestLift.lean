import TauCeti.AlgebraicGeometry.Morphisms.Etale.Henselian
import TauCeti.RingTheory.Henselian.Strict
import TauCeti.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Étale surjections on strictly henselian local tests
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti

namespace NajmanSupersingular.YOneModel

universe u

variable {R : Type u} [CommRing R] [IsStrictlyHenselianLocalRing R]

private noncomputable def closedPointResidueIso :
    (Spec (.of R)).residueField (closedPoint R) ≅ CommRingCat.of (ResidueField R) :=
  Scheme.Spec.residueFieldIso (.of R) (closedPoint R) ≪≫
    (TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv R).toRingEquiv.toCommRingCatIso

set_option backward.isDefEq.respectTransparency false in
private theorem closedPointResidueIso_spec :
    Spec.map (closedPointResidueIso (R := R)).hom ≫
      (Spec (.of R)).fromSpecResidueField (closedPoint R) = CommRingCat.localClosedPoint (.of R) := by
  let p := closedPoint R
  let e := Scheme.Spec.residueFieldIso (.of R) p
  let d := (TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv R).toRingEquiv.toCommRingCatIso
  have h : CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField) ≫ d.hom =
      CommRingCat.ofHom (residue R) := by
    apply CommRingCat.hom_ext
    ext r
    exact TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv_algebraMap R r
  change Spec.map (e.hom ≫ d.hom) ≫ (Spec (.of R)).fromSpecResidueField p = _
  have he : (Scheme.Spec.residueFieldIso (.of R) p).inv ≫ e.hom ≫ d.hom = d.hom :=
    Iso.inv_hom_id_assoc e d.hom
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) p,
    ← Category.assoc, ← Spec.map_comp, he, ← Spec.map_comp, h]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- An étale surjection onto the spectrum of a strictly henselian local ring admits a section. -/
theorem strictlyHenselian_etale_surjective_hasSection {U : Scheme.{u}}
    (f : U ⟶ Spec (.of R)) [Etale f] [Surjective f] : ∃ s, s ≫ f = 𝟙 _ := by
  obtain ⟨x, hx⟩ := f.surjective (closedPoint R)
  let d := (Spec (.of R)).residueFieldCongr hx
  let e := d ≪≫ closedPointResidueIso (R := R)
  have : IsSepClosed (ResidueField R) :=
    IsStrictlyHenselianLocalRing.isSepClosed_residueField (S := R)
  have : IsSepClosed ((Spec (.of R)).residueField (f x)) :=
    IsSepClosed.of_ringEquiv e.commRingCatIsoToRingEquiv.symm
  let := (f.residueFieldMap x).hom.toAlgebra
  have hh : IsIso (f.residueFieldMap x) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (IsSepClosed.algebraMap_bijective _ _)
  let q := Spec.map (inv (f.residueFieldMap x)) ≫ U.fromSpecResidueField x
  have hq : q ≫ f = (Spec (.of R)).fromSpecResidueField (f x) := by
    dsimp only [q]
    rw [Category.assoc, ← f.SpecMap_residueFieldMap_fromSpecResidueField, ← Spec.map_comp_assoc,
      IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  let s := Spec.map e.hom ≫ q
  have hs : s ≫ f = CommRingCat.localClosedPoint (.of R) := by
    change (Spec.map (d.hom ≫ (closedPointResidueIso (R := R)).hom) ≫ q) ≫ f = _
    have hd : Spec.map d.hom ≫ (Spec (.of R)).fromSpecResidueField (f x) =
        (Spec (.of R)).fromSpecResidueField (closedPoint R) :=
      Scheme.residueFieldCongr_fromSpecResidueField hx
    rw [Category.assoc, hq, Spec.map_comp, Category.assoc, hd]
    exact closedPointResidueIso_spec
  obtain ⟨v, ⟨hv, _⟩, _⟩ := CommRingCat.existsUnique_lift_localClosedPoint (.of R) f s hs
  exact ⟨v, hv⟩

/-- A local test from a strictly henselian ring lifts along any étale surjection. -/
theorem strictlyHenselian_etale_surjective_lift {U X : Scheme.{u}} (f : U ⟶ X)
    [Etale f] [Surjective f] (a : Spec (.of R) ⟶ X) :
    ∃ s : Spec (.of R) ⟶ U, s ≫ f = a := by
  obtain ⟨s, hs⟩ := strictlyHenselian_etale_surjective_hasSection (pullback.snd f a)
  refine ⟨s ≫ pullback.fst f a, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]

#print axioms strictlyHenselian_etale_surjective_lift

end NajmanSupersingular.YOneModel
