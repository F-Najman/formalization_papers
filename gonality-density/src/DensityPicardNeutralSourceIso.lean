import DensityAbelTranslateCurveIso

/-! # Natural comparison of connected neutral Picard schemes -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open scoped Obj

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

private theorem isMonHom_picardSchemeSourceIso_inv {S : Scheme.{u}} {X Y : Over S}
    (e : X ≅ Y) [HasPicardScheme X.hom] [HasPicardScheme Y.hom] :
    IsMonHom (picardSchemeSourceIso e).inv := by
  let E := picardSchemeSourceIso e
  have h := isMonHom_picardSchemeSourceIso_hom e
  constructor
  · apply (cancel_mono E.hom).mp
    rw [Category.assoc, E.inv_hom_id, Category.comp_id, h.one_hom]
  · apply (cancel_mono E.hom).mp
    rw [Category.assoc, E.inv_hom_id, Category.comp_id, Category.assoc, h.mul_hom,
      ← Category.assoc, tensorHom_comp_tensorHom, E.inv_hom_id, id_tensorHom_id, Category.id_comp]

/-- The canonical full Picard comparison of isomorphic curves restricts to an isomorphism
of their connected neutral Picard schemes, compatibly with both group structures. -/
theorem exists_picardComponentZeroSourceIso
    {S : Scheme.{u}} [Nonempty S] {X Y : Over S} (e : X ≅ Y)
    [IsProper X.hom] [IsProper Y.hom]
    [SmoothOfRelativeDimension 1 X.hom] [SmoothOfRelativeDimension 1 Y.hom]
    [GeometricallyConnected X.hom] [GeometricallyConnected Y.hom]
    [HasPicardScheme X.hom] [HasPicardScheme Y.hom]
    [HasPicardComponent X.hom 0] [HasPicardComponent Y.hom 0]
    [ConnectedSpace (picardComponent X.hom 0).left]
    [ConnectedSpace (picardComponent Y.hom 0).left]
    [IsOpenImmersion (picardComponentι X.hom 0).left]
    [IsOpenImmersion (picardComponentι Y.hom 0).left]
    [IsClosedImmersion (picardComponentι X.hom 0).left]
    [IsClosedImmersion (picardComponentι Y.hom 0).left] :
    ∃ E : picardComponent Y.hom 0 ≅ picardComponent X.hom 0,
      E.hom ≫ picardComponentι X.hom 0 = picardComponentι Y.hom 0 ≫ (picardSchemeSourceIso e).hom ∧
      E.inv ≫ picardComponentι Y.hom 0 = picardComponentι X.hom 0 ≫ (picardSchemeSourceIso e).inv ∧
      IsMonHom E.hom ∧ IsMonHom E.inv := by
  let P := picardSchemeSourceIso e
  let jₓ := picardComponentι X.hom 0
  let jᵧ := picardComponentι Y.hom 0
  have hP : IsMonHom P.hom := isMonHom_picardSchemeSourceIso_hom e
  have hP' : IsMonHom P.inv := isMonHom_picardSchemeSourceIso_inv e
  have hᵧ : IsClosedImmersion (jᵧ ≫ P.hom).left := by
    change IsClosedImmersion (jᵧ.left ≫ P.hom.left)
    have : IsIso P.hom.left := (Over.forget S).map_isIso P.hom
    infer_instance
  have hₓ : IsClosedImmersion (jₓ ≫ P.inv).left := by
    change IsClosedImmersion (jₓ.left ≫ P.inv.left)
    have : IsIso P.inv.left := (Over.forget S).map_isIso P.inv
    infer_instance
  obtain ⟨a, ha, haMon, _⟩ := exists_lift_connected_closedSubgroup (jᵧ ≫ P.hom) jₓ
  obtain ⟨b, hb, hbMon, _⟩ := exists_lift_connected_closedSubgroup (jₓ ≫ P.inv) jᵧ
  have hab : a ≫ b = 𝟙 _ := by
    apply (cancel_mono jᵧ).mp
    rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, P.hom_inv_id,
      Category.comp_id, Category.id_comp]
  have hba : b ≫ a = 𝟙 _ := by
    apply (cancel_mono jₓ).mp
    rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, P.inv_hom_id,
      Category.comp_id, Category.id_comp]
  exact ⟨⟨a, b, hab, hba⟩, ha, hb, haMon, hbMon⟩

#print axioms exists_picardComponentZeroSourceIso

end
end GonalityDensity
