import Theorem12CongruenceIndexGeometric

/-! # The agreement estimate on a single principal-level component -/
open AlgebraicGeometry CategoryTheory IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open IgusaMarkedTower IgusaFullLevelUniversal IgusaPrincipalMass
open scoped MatrixGroups

namespace Theorem12
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N] [Fact p.Prime] [CharP K p]
    (T : Mark K p N)

/-- The supersingular center on the component, before inclusion in the whole full-level scheme. -/
abbrev center (x : T.SupersingularPointsOn) : T.base := ⟨x.val,x.property.1⟩

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
private theorem center_closed (x : T.SupersingularPointsOn) : IsClosed ({center T x} : Set T.base) := by
  obtain ⟨s,α,h⟩ := x.property.2
  have hm : classifyFullLevel α ≫ (fullLevelSchemeOver K N T.tame T.fine).hom = 𝟙 _ :=
    classifyFullLevel_comp_structure T.tame T.fine α
  have hc : IsClosed ({x.val} : Set (fullLevelScheme K N)) := h ▸ isClosed_singleton_of_section hm
  have he : T.inclusion ⁻¹' ({x.val} : Set (fullLevelScheme K N)) = {center T x} := by
    ext z
    exact ⟨fun hz ↦ Subtype.ext hz, fun hz ↦ congrArg Subtype.val hz⟩
  rw [← he]
  exact hc.preimage T.inclusion.continuous

/-- Lemma 3.1 applied to all supersingular centers on the specified component. -/
theorem principal_component_bound_of_agreement
    (F : T.base ⟶ T.base) [IsDominant F] [F.IsOver (Spec (.of K))]
    (D : T.base ≅ T.base) [D.hom.IsOver (Spec (.of K))]
    (hf : Module.finrank (F.functionFieldAlgHom K).fieldRange T.base.functionField = p^2)
    (ha : ∀ x : T.SupersingularPointsOn, F (center T x) = D.hom (center T x)) :
    (p-1)*modularIndex (CongruenceSubgroup.Gamma N) ≤
      12*(p^2+1)*gonality K T.base.functionField := by
  classical
  have : SmoothOfRelativeDimension 1 (T.base ↘ Spec (.of K)) := component_smooth K N T.tame T.fine T.point
  have : SmoothOfRelativeDimension 1 T.baseMap := component_smooth K N T.tame T.fine T.point
  have : Smooth (T.base ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : IsAffine T.base := component_affine K N T.tame T.fine T.point
  have (y : CodimensionOnePoint T.base) : IsDiscreteValuationRing (T.base.presheaf.stalk (y : T.base)) :=
    isDiscreteValuationRing_stalk_of_smooth K y
  let : Finite T.SupersingularPointsOn := T.finite_points
  let : Fintype T.SupersingularPointsOn := Fintype.ofFinite _
  let J : T.SupersingularPointsOn ↪ CodimensionOnePoint T.base :=
    ⟨fun x ↦ ⟨center T x, coheight_eq_of_isClosed_of_smoothOfRelativeDimension T.baseMap (center_closed T x)⟩,
      fun a b h ↦ Subtype.ext (congrArg (fun y : CodimensionOnePoint T.base ↦ T.inclusion y.val) h)⟩
  have hc (x : T.SupersingularPointsOn) : IsClosed ({D.hom (center T x)} : Set T.base) := by
    simpa only [Set.image_singleton] using D.hom.isClosedMap _ (center_closed T x)
  let image (x : T.SupersingularPointsOn) : CodimensionOnePoint T.base :=
    ⟨D.hom (center T x), coheight_eq_of_isClosed_of_smoothOfRelativeDimension T.baseMap (hc x)⟩
  have hp := (Fact.out : p.Prime).one_lt
  have h := NajmanSupersingular.card_le_mul_gonality_of_scheme_agreement T.base T.base_oneVariable
    (p^2) (by nlinarith) F D hf J image image ha (fun _ ↦ rfl) rfl
  change _ ≤ (p^2+1)*gonality K T.base.functionField at h
  rw [← Nat.card_eq_fintype_card] at h
  rw [modularIndex_eq_withCenter]
  exact (IgusaAllTame.componentMass T).trans ((Nat.mul_le_mul_left 12 h).trans_eq (by ring))

#print axioms principal_component_bound_of_agreement

end
end Theorem12
