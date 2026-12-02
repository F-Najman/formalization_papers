import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Stable opens for an étale equivalence relation

If the first projection is finite over an open, the locus of points
whose whole orbit stays in that open is again open and stable. A generic
point lies in the stable locus when the two projections are étale.
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {X R : Scheme.{u}} (p₁ p₂ : R ⟶ X)

set_option backward.isDefEq.respectTransparency false in
/-- The orbit-stable interior of an open over which the first projection is finite. -/
def relationStableInterior (U : X.Opens) [IsFinite (p₁ ∣_ U)] : X.Opens :=
  let g := (p₁ ⁻¹ᵁ U).ι ≫ p₂
  U.ι ''ᵁ ⟨((p₁ ∣_ U) '' (g ⁻¹' (U : Set X)ᶜ))ᶜ,
    ((p₁ ∣_ U).isClosedMap _ (U.isOpen.isClosed_compl.preimage g.continuous)).isOpen_compl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A point lies in the stable interior precisely when it and all points related
to it lie in the original open. -/
theorem mem_relationStableInterior_iff (U : X.Opens) [IsFinite (p₁ ∣_ U)] (x : X) :
    x ∈ relationStableInterior p₁ p₂ U ↔
      x ∈ U ∧ ∀ r : R, p₁ r = x → p₂ r ∈ U := by
  constructor
  · rintro ⟨x', hx', rfl⟩
    change x'.val ∈ U ∧ _
    refine ⟨x'.property, ?_⟩
    intro r hr
    by_contra hBad
    have hrU : r ∈ p₁ ⁻¹ᵁ U := p₁.mem_preimage.2 (hr ▸ x'.property)
    let r' : p₁ ⁻¹ᵁ U := ⟨r, hrU⟩
    have hr' : (p₁ ∣_ U) r' = x' :=
      Subtype.ext ((morphismRestrict_base_coe p₁ U r').trans hr)
    exact hx' ⟨r', hBad, hr'⟩
  · rintro ⟨hx, hGood⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    rintro ⟨r, hBad, hr⟩
    have hEq : p₁ r.val = x :=
      (morphismRestrict_base_coe p₁ U r).symm.trans (congrArg Subtype.val hr)
    exact hBad (hGood r.val hEq)

set_option backward.isDefEq.respectTransparency false in
/-- The scheme relation induces an ordinary equivalence relation on its underlying points. -/
theorem equivalence_pointwise_of_scheme_equivalenceRelation
    (h : IsEquivalenceRelation p₁ p₂) :
    Equivalence (fun x y : X ↦ ∃ r : R, p₁ r = x ∧ p₂ r = y) where
  refl x := ⟨h.refl x, by rw [← Scheme.Hom.comp_apply, h.reflexivity₁]; rfl,
    by rw [← Scheme.Hom.comp_apply, h.reflexivity₂]; rfl⟩
  symm := by
    rintro x y ⟨r, rfl, rfl⟩
    exact ⟨h.symm r, by rw [← Scheme.Hom.comp_apply, h.symmetry₁],
      by rw [← Scheme.Hom.comp_apply, h.symmetry₂]⟩
  trans := by
    rintro x y z ⟨r, rfl, h₁⟩ ⟨r', h₂, rfl⟩
    obtain ⟨s, hs, hs'⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback p₂ p₁) r r' (h₁.trans h₂.symm)
    refine ⟨h.trans s, ?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply, h.transitivity₁, Scheme.Hom.comp_apply, hs]
    · rw [← Scheme.Hom.comp_apply, h.transitivity₂, Scheme.Hom.comp_apply, hs']

set_option backward.isDefEq.respectTransparency false in
/-- Membership in the stable interior agrees under both projections. -/
theorem preimage_relationStableInterior_eq
    (h : IsEquivalenceRelation p₁ p₂) (U : X.Opens) [IsFinite (p₁ ∣_ U)] :
    p₁ ⁻¹ᵁ relationStableInterior p₁ p₂ U =
      p₂ ⁻¹ᵁ relationStableInterior p₁ p₂ U := by
  let e := equivalence_pointwise_of_scheme_equivalenceRelation p₁ p₂ h
  have hMove {x y : X} (hxy : ∃ r : R, p₁ r = x ∧ p₂ r = y)
      (hx : x ∈ relationStableInterior p₁ p₂ U) :
      y ∈ relationStableInterior p₁ p₂ U := by
    rw [mem_relationStableInterior_iff] at hx ⊢
    obtain ⟨r, hr₁, hr₂⟩ := hxy
    refine ⟨hr₂ ▸ hx.2 r hr₁, ?_⟩
    intro r' hr'
    obtain ⟨s, hs₁, hs₂⟩ := e.trans (show ∃ z : R, p₁ z = x ∧ p₂ z = y from ⟨r, hr₁, hr₂⟩)
      (show ∃ z : R, p₁ z = y ∧ p₂ z = p₂ r' from ⟨r', hr', rfl⟩)
    exact hs₂ ▸ hx.2 s hs₁
  ext r
  change p₁ r ∈ relationStableInterior p₁ p₂ U ↔ p₂ r ∈ relationStableInterior p₁ p₂ U
  have hr : ∃ z : R, p₁ z = p₁ r ∧ p₂ z = p₂ r := ⟨r, rfl, rfl⟩
  exact ⟨hMove hr, hMove (e.symm hr)⟩

set_option backward.isDefEq.respectTransparency false in
/-- A point over the generic point for a locally quasi-finite projection projects
to the generic point under any flat second projection to the same integral scheme. -/
theorem eq_genericPoint_right_of_left [IsIntegral X]
    [LocallyQuasiFinite p₁] [Flat p₂] (r : R) (hr : p₁ r = genericPoint X) :
    p₂ r = genericPoint X := by
  obtain ⟨s, hs, hsp⟩ := Flat.generalizingMap p₂ (genericPoint_specializes (p₂ r))
  have hp : p₁ s ⤳ p₁ r := hs.map p₁.continuous
  have hEq : p₁ s = p₁ r := (hp.antisymm (hr ▸ genericPoint_specializes (p₁ s))).eq
  have hsr : s = r := (p₁.isDiscrete_preimage_singleton (p₁ r)).eq_of_specializes hs hEq rfl
  exact hsr ▸ hsp

/-- The stable interior of a generic open of an integral scheme remains generic. -/
theorem genericPoint_mem_relationStableInterior [IsIntegral X]
    [LocallyQuasiFinite p₁] [Flat p₂] (U : X.Opens) [IsFinite (p₁ ∣_ U)]
    (hU : genericPoint X ∈ U) : genericPoint X ∈ relationStableInterior p₁ p₂ U := by
  exact (mem_relationStableInterior_iff p₁ p₂ U _).mpr
    ⟨hU, fun r hr ↦ (eq_genericPoint_right_of_left p₁ p₂ r hr).symm ▸ hU⟩

#print axioms equivalence_pointwise_of_scheme_equivalenceRelation
#print axioms preimage_relationStableInterior_eq
#print axioms genericPoint_mem_relationStableInterior

end
end GonalityDensity
