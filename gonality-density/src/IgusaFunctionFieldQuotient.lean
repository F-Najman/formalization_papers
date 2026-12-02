import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Degree
import TauCeti.FieldTheory.Galois.FixedField
import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-! # Function-field quotients of the geometric Igusa covers

For an integral finite flat cover, a faithful group of deck transformations
whose order equals the degree gives the full Galois group. Its invariant
rational functions are precisely pullbacks from the base. We use inverse
pullback so the map from deck transformations is a group homomorphism.
-/

open CategoryTheory AlgebraicGeometry
namespace IgusaFunctionFieldQuotient
noncomputable section
universe u v
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
variable (f : X ⟶ Y) [IsDominant f]

/-- Pullbacks of rational functions from the base, as a subfield of the cover. -/
abbrev baseField := f.functionFieldMap.hom.fieldRange

private def deckSchemeIso (a : Aut (Over.mk f)) : X ≅ X := (Over.forget Y).mapIso a.asIso

private theorem commutes (a : Aut (Over.mk f)) (x : Y.functionField) :
    (deckSchemeIso f a).inv.functionFieldEquiv (f.functionFieldMap.hom x) =
      f.functionFieldMap.hom x := by
  rw [Scheme.Hom.functionFieldEquiv_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp]
  have h : (deckSchemeIso f a).inv ≫ f = f := Over.w a.asIso.inv
  simp only [h]

/-- The deck group acts on the rational function field fixing the pullbacks pointwise. -/
def deckOnField : Aut (Over.mk f) →* (X.functionField ≃ₐ[baseField f] X.functionField) where
  toFun a := {
    __ := (deckSchemeIso f a).inv.functionFieldEquiv
    commutes' := fun c => by
      obtain ⟨x,hx⟩ := RingHom.mem_fieldRange.mp c.property
      change (deckSchemeIso f a).inv.functionFieldEquiv (c : X.functionField) = c
      rw [← hx]
      exact commutes f a x }
  map_one' := by
    ext x
    change Scheme.Hom.functionFieldEquiv (𝟙 X) x = x
    simp
  map_mul' a b := by
    ext x
    change ((deckSchemeIso f a).inv ≫ (deckSchemeIso f b).inv).functionFieldEquiv x =
      (deckSchemeIso f a).inv.functionFieldEquiv ((deckSchemeIso f b).inv.functionFieldEquiv x)
    rw [Scheme.Hom.functionFieldEquiv_comp]
    rfl

/-- Faithfulness on the scheme implies faithfulness on its function field. -/
theorem deckOnField_injective [IsSeparated f] : Function.Injective (deckOnField f) := by
  intro a b h
  have he : (deckSchemeIso f a).inv.functionFieldMap = (deckSchemeIso f b).inv.functionFieldMap := by
    ext x
    exact congrArg (fun σ : X.functionField ≃ₐ[baseField f] X.functionField => σ x) h
  have ht := ext_of_isDominant_of_isSeparated f
    (show (deckSchemeIso f a).inv ≫ f = (deckSchemeIso f b).inv ≫ f from
      (Over.w a.asIso.inv).trans (Over.w b.asIso.inv).symm)
    (X.fromSpecStalk (genericPoint X))
    (by rw [← Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk, he,
      Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk])
  apply inv_injective (G := Aut (Over.mk f))
  exact Aut.ext (Iso.ext (Over.OverMorphism.ext ht))

section Group
variable {G : Type v} [Group G] [Finite G] [IsFinite f] [Flat f]
variable (ρ : G →* Aut (Over.mk f)) (hinj : Function.Injective ρ)
variable (y : Y) (hdegree : f.finrank y = Nat.card G)

include hdegree in
omit [Group G] [Finite G] in
private theorem field_degree : Module.finrank (baseField f) X.functionField = Nat.card G :=
  (f.finrank_eq_finrank_fieldRange_functionFieldMap y).symm.trans hdegree

include hdegree hinj

/-- A faithful deck action with as many elements as the degree is the full group. -/
theorem fieldAction_bijective : Function.Bijective ((deckOnField f).comp ρ) := by
  let L := X.functionField
  let F := baseField f
  have hd := field_degree f y hdegree
  let : FiniteDimensional F L := Module.finite_of_finrank_pos (hd.trans_gt Nat.card_pos)
  have hc : Nat.card (L ≃ₐ[F] L) ≤ Module.finrank F L := by
    calc
      _ ≤ Nat.card (L →ₐ[F] L) := Nat.card_le_card_of_injective AlgEquiv.toAlgHom (fun a b hab =>
        AlgEquiv.ext fun x => DFunLike.congr_fun hab x)
      _ ≤ _ := card_algHom_le_finrank F L L
  exact ((deckOnField_injective f).comp hinj).bijective_of_nat_card_le (hc.trans_eq hd)

def galoisEquiv : G ≃* (X.functionField ≃ₐ[baseField f] X.functionField) :=
  MulEquiv.ofBijective ((deckOnField f).comp ρ) (fieldAction_bijective f ρ hinj y hdegree)

theorem isGalois : IsGalois (baseField f) X.functionField := by
  have hd := field_degree f y hdegree
  let : FiniteDimensional (baseField f) X.functionField :=
    Module.finite_of_finrank_pos (hd.trans_gt Nat.card_pos)
  apply IsGalois.of_card_aut_eq_finrank
  exact (Nat.card_congr (galoisEquiv f ρ hinj y hdegree).toEquiv).symm.trans hd.symm

/-- A rational function is invariant under the deck group precisely when it is a
pullback of a rational function on the lower level. -/
theorem fixed_iff_pullback (x : X.functionField) :
    (∀ a, deckOnField f (ρ a) x = x) ↔ ∃ z : Y.functionField, f.functionFieldMap.hom z = x := by
  let : IsGalois (baseField f) X.functionField := isGalois f ρ hinj y hdegree
  have hd := field_degree f y hdegree
  let : FiniteDimensional (baseField f) X.functionField :=
    Module.finite_of_finrank_pos (hd.trans_gt Nat.card_pos)
  constructor
  · intro hx
    have H : x ∈ IntermediateField.fixedField (⊤ : Subgroup (X.functionField ≃ₐ[baseField f] X.functionField)) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ _
      obtain ⟨a,rfl⟩ := (fieldAction_bijective f ρ hinj y hdegree).surjective σ
      exact hx a
    rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at H
    obtain ⟨c,rfl⟩ := H
    exact RingHom.mem_fieldRange.mp c.property
  · rintro ⟨z,rfl⟩ a
    exact commutes f (ρ a) z

end Group
end
end IgusaFunctionFieldQuotient
