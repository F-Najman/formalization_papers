import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
import TauCeti.AlgebraicGeometry.SpecialFiber.Components
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity

/-! # A partial extension meeting the closed fibre of a trait -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace Lemma42

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A map from the function field to a proper target extends near any point
whose local ring is a valuation ring. -/
theorem exists_partialMap_of_valuationStalk {S X Y : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ S) (q : Y ⟶ S) [IsProper q]
    (φ : Spec X.functionField ⟶ Y)
    (hφ : φ ≫ q = X.fromSpecStalk (genericPoint X) ≫ p)
    (x : X) [ValuationRing (X.presheaf.stalk x)] :
    ∃ a : X.PartialMap Y, x ∈ a.domain ∧ a.hom ≫ q = a.domain.ι ≫ p ∧
      a.fromFunctionField = φ := by
  let ν : ValuativeCommSq q :=
    { R := X.presheaf.stalk x
      K := X.functionField
      valuationRing := inferInstance
      i₁ := φ
      i₂ := X.fromSpecStalk x ≫ p
      commSq := ⟨by
        rw [hφ, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc (genericPoint_specializes x)]
        rfl⟩ }
  have hcl : UniversallyClosed q := inferInstance
  let L := ((UniversallyClosed.eq_valuativeCriterion.le _ _ q hcl).1 ν).exists_lift.some
  let a := Scheme.PartialMap.ofFromSpecStalk p q L.l L.fac_right
  have hx : x ∈ a.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk p q L.l L.fac_right
  refine ⟨a, hx, Scheme.PartialMap.ofFromSpecStalk_comp p q L.l L.fac_right, ?_⟩
  rw [← Scheme.PartialMap.SpecMap_stalkSpecializes_fromSpecStalkOfMem a hx]
  change Spec.map _ ≫ (Scheme.PartialMap.ofFromSpecStalk p q L.l L.fac_right).fromSpecStalkOfMem
    (Scheme.PartialMap.mem_domain_ofFromSpecStalk p q L.l L.fac_right) = φ
  rw [Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk]
  exact L.fac_left

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

set_option backward.isDefEq.respectTransparency false in
/-- A rational map into a proper scheme over a DVR extends on an open domain meeting
the special fibre whenever the source is normal, integral, proper and flat. -/
theorem exists_partialMap_meeting_specialFibre {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormalScheme X]
    (p : X ⟶ Spec (.of R)) [Flat p] [IsProper p]
    (q : Y ⟶ Spec (.of R)) [IsProper q]
    (φ : Spec X.functionField ⟶ Y)
    (hφ : φ ≫ q = X.fromSpecStalk (genericPoint X) ≫ p) :
    ∃ (a : X.PartialMap Y), (∃ x ∈ a.domain, p x = IsLocalRing.closedPoint R) ∧
      a.hom ≫ q = a.domain.ι ≫ p ∧ a.fromFunctionField = φ := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hm : IsLocalRing.maximalIdeal R ≠ ⊥ := by
    intro h
    have hπm := (IsLocalRing.mem_maximalIdeal π).2 hπ.not_isUnit
    exact hπ.ne_zero (by simpa only [h, Ideal.mem_bot] using hπm)
  obtain ⟨x, hx⟩ := p.nonempty_setOf_base_eq_closedPoint (p.base_genericPoint_ne_closedPoint hm)
  have : IsDiscreteValuationRing (X.presheaf.stalk x.val) :=
    IsNormalScheme.isDiscreteValuationRing_stalk x.val x.property
  obtain ⟨a, hxa, ha, hr⟩ := exists_partialMap_of_valuationStalk p q φ hφ x.val
  exact ⟨a, ⟨x.val, hxa, hx⟩, ha, hr⟩

#print axioms exists_partialMap_of_valuationStalk
#print axioms exists_partialMap_meeting_specialFibre

end
end Lemma42
