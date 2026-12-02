import DensityMordellLangFiniteLiftingField
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

/-! # Residue fields of geometric points inside their field of values -/

open CategoryTheory Limits AlgebraicGeometry
open TauCeti

namespace GonalityDensity

universe u

noncomputable section

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
variable {X Y : Scheme.{u}}

/-- The smallest subfield containing the base field and the image of the residue
field picked out by a geometric point. -/
def geometricPointField (t : Spec (CommRingCat.of Ω) ⟶ X) : IntermediateField k Ω :=
  IntermediateField.adjoin k (Set.range (X.SpecToEquivOfField Ω t).2)

set_option backward.isDefEq.respectTransparency false in
/-- A morphism preserving the residue field also preserves its image in the overfield. -/
theorem geometricPointField_comp_of_surjective_residueFieldMap
    (t : Spec (CommRingCat.of Ω) ⟶ X) (g : X ⟶ Y)
    (hg : Function.Surjective (g.residueFieldMap (t (IsLocalRing.closedPoint Ω)))) :
    geometricPointField (k := k) (t ≫ g) = geometricPointField (k := k) t := by
  unfold geometricPointField
  congr 1
  simp only [Scheme.SpecToEquivOfField_apply_snd, Scheme.descResidueField_stalkClosedPointTo_comp]
  apply Set.Subset.antisymm
  · rintro z ⟨a, rfl⟩
    exact ⟨_, rfl⟩
  · rintro z ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ := hg a
    exact ⟨b, rfl⟩

theorem geometricPointField_comp_of_surjectiveOnStalks
    (t : Spec (CommRingCat.of Ω) ⟶ X) (g : X ⟶ Y) [SurjectiveOnStalks g] :
    geometricPointField (k := k) (t ≫ g) = geometricPointField (k := k) t :=
  geometricPointField_comp_of_surjective_residueFieldMap t g
    (ConcreteCategory.bijective_of_isIso (g.residueFieldMap _)).surjective

set_option backward.isDefEq.respectTransparency false in
/-- A geometric point over the base descends to its residue-field image. -/
theorem geometricPointField_lifts (f : X ⟶ Spec (CommRingCat.of k))
    (t : Spec (CommRingCat.of Ω) ⟶ X) (ht : t ≫ f = Spec.algebraMap k Ω) :
    (f.residueDegree (t (IsLocalRing.closedPoint Ω)) =
      Module.finrank k (geometricPointField (k := k) t)) ∧
      (∃ s : Spec (CommRingCat.of (geometricPointField (k := k) t)) ⟶ X,
        s ≫ f = Spec.algebraMap k _ ∧ Spec.algebraMap _ Ω ≫ s = t) := by
  obtain ⟨⟨y, φ⟩, rfl⟩ := (X.SpecToEquivOfField Ω).symm.surjective t
  have hfield : geometricPointField (k := k) ((X.SpecToEquivOfField Ω).symm ⟨y, φ⟩) =
      IntermediateField.adjoin k (Set.range φ) := by
    unfold geometricPointField
    rw [Equiv.apply_symm_apply]
  rw [hfield]
  simp only [Scheme.SpecToEquivOfField_symm_apply, Scheme.Hom.comp_apply,
    Scheme.fromSpecResidueField_apply] at ht ⊢
  have := (f y).isPrime
  let ψ : k →+* (Spec (CommRingCat.of k)).residueField (f y) :=
    (Scheme.Spec.residueFieldIso (CommRingCat.of k) (f y)).inv.hom.comp
      (algebraMap k (f y).asIdeal.ResidueField)
  have hψ : Function.Surjective ψ := by
    rw [RingHom.coe_comp]
    exact (ConcreteCategory.bijective_of_isIso
      (Scheme.Spec.residueFieldIso (CommRingCat.of k) (f y)).inv).surjective.comp
        (f y).asIdeal.algebraMap_residueField_surjective
  have h : CommRingCat.ofHom (algebraMap k (f y).asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso (CommRingCat.of k) (f y)).inv ≫ f.residueFieldMap y ≫ φ =
        CommRingCat.ofHom (algebraMap k Ω) := by
    apply Spec.map_injective
    change (Spec.map φ ≫ X.fromSpecResidueField y) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k Ω)) at ht
    rw [← ht]
    simp only [Spec.map_comp, Category.assoc]
    rw [Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have hφ (c : k) : φ ((f.residueFieldMap y) (ψ c)) = algebraMap k Ω c := by
    simpa only [ψ, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] using congr($h c)
  algebraize [ψ, (f.residueFieldMap y).hom, (f.residueFieldMap y).hom.comp ψ]
  let φ' : X.residueField y →ₐ[k] Ω := { φ.hom with commutes' := hφ }
  have hRange : IntermediateField.adjoin k (Set.range φ) = φ'.fieldRange := by
    apply le_antisymm
    · exact IntermediateField.adjoin_le_iff.mpr (fun _ hx ↦ hx)
    · exact IntermediateField.subset_adjoin k _
  rw [hRange]
  let L := φ'.fieldRange
  let γ : X.residueField y →ₐ[k] L := φ'.equivFieldRange.toAlgHom
  let s := Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ X.fromSpecResidueField y
  have hComp : Spec.algebraMap L Ω ≫ s = Spec.map φ ≫ X.fromSpecResidueField y := by
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
  refine ⟨?_, s, ?_, hComp⟩
  · have hDeg : Module.finrank k ((Spec (CommRingCat.of k)).residueField (f y)) = 1 :=
      Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr ⟨ψ.injective, hψ⟩
    calc
      f.residueDegree y = Module.finrank k (X.residueField y) := by
        rw [← Module.finrank_mul_finrank k ((Spec (CommRingCat.of k)).residueField (f y)),
          hDeg, one_mul]
        rfl
      _ = Module.finrank k L := φ'.equivFieldRange.toLinearEquiv.finrank_eq
  · have hEpi : Epi (Spec.algebraMap L Ω) := Flat.epi_of_flat_of_surjective _
    apply (cancel_epi (Spec.algebraMap L Ω)).mp
    rw [← Category.assoc, hComp, ht, Spec.algebraMap_comp_algebraMap]

set_option backward.isDefEq.respectTransparency false in
/-- For an affine scheme the coordinate values generate the geometric point's field. -/
theorem geometricPointField_specMap {B : CommRingCat.{u}}
    (φ : B ⟶ CommRingCat.of Ω) :
    geometricPointField (k := k) (Spec.map φ) = IntermediateField.adjoin k (Set.range φ) := by
  let z := (Spec.map φ) (IsLocalRing.closedPoint Ω)
  let d := (Spec B).descResidueField (Scheme.stalkClosedPointTo (Spec.map φ))
  let a := (Scheme.ΓSpecIso B).inv ≫ (Spec B).Γevaluation z
  have hφ : φ = a ≫ d := by
    symm
    rw [show a ≫ d = (Scheme.ΓSpecIso B).inv ≫
        ((Spec B).presheaf.germ ⊤ z trivial ≫ (Spec B).residue z) ≫ d from rfl]
    have hd : (Spec B).residue z ≫ d = Scheme.stalkClosedPointTo (Spec.map φ) :=
      Scheme.residue_descResidueField _
    simp only [Category.assoc, hd]
    rw [Scheme.germ_stalkClosedPointTo_Spec, Iso.inv_hom_id_assoc]
  have hRange := congrArg (fun g : B ⟶ CommRingCat.of Ω ↦ Set.range g) hφ
  have hclosure : Subfield.closure (Set.range φ) = d.hom.fieldRange := by
    rw [hRange, ConcreteCategory.coe_comp, Set.range_comp,
      ← RingHom.map_field_closure d.hom, Scheme.Spec.closure_range_Γevaluation_eq_top,
      Subfield.map_top]
  change IntermediateField.adjoin k (Set.range d) = _
  apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff]
  · intro x hx
    have hsub : Subfield.closure (Set.range φ) ≤ (IntermediateField.adjoin k (Set.range φ)).toSubfield :=
      Subfield.closure_le.mpr (IntermediateField.subset_adjoin _ _)
    exact hsub (hclosure.symm ▸ (show x ∈ d.hom.fieldRange from hx))
  · rw [hRange, ConcreteCategory.coe_comp]
    rintro x ⟨y, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨a y, rfl⟩

#print axioms geometricPointField_specMap

#print axioms geometricPointField_comp_of_surjectiveOnStalks
#print axioms geometricPointField_lifts

end
end GonalityDensity
