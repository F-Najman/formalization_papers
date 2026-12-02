import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Extending étale coordinates from a closed smooth subscheme
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Étale coordinates on a smooth closed subscheme can be lifted to
regular functions on an affine open of the ambient scheme meeting the given point. -/
theorem exists_affineOpen_lift_etale_coordinates_of_closedImmersion
    {C J S : Scheme.{u}} (i : C ⟶ J) [IsClosedImmersion i] (f : J ⟶ S)
    [Smooth (i ≫ f)] (x : C) :
    ∃ (U : J.Opens) (n : ℕ) (g : U.toScheme ⟶ 𝔸(ULift.{u} (Fin n); S)),
      IsAffineOpen U ∧ i x ∈ U ∧ g ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S = U.ι ≫ f ∧
      Etale ((i ∣_ U) ≫ g) := by
  obtain ⟨V, hVa, hxV, n, v, hEt, hv⟩ := Smooth.exists_etale_affineSpace (i ≫ f) x
  let W : J.Opens := ⟨(i '' (V : Set C)ᶜ)ᶜ,
    (i.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl⟩
  have hxW : i x ∈ W := by
    intro h
    obtain ⟨y, hy, hyx⟩ := h
    exact hy ((i.isClosedEmbedding.injective hyx).symm ▸ hxV)
  obtain ⟨U, hUa, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset hxW
  have hUV : i ⁻¹ᵁ U ≤ V := by
    intro y hy
    by_contra hBad
    exact hUW (show i y ∈ U from hy) ⟨y, hBad, rfl⟩
  let q := i ∣_ U
  let a := C.homOfLE hUV ≫ v
  let I := ULift.{u} (Fin n)
  have : IsAffine U := hUa
  have : IsClosedImmersion q := inferInstanceAs (IsClosedImmersion (i ∣_ U))
  choose z hz using fun j : I ↦ (IsClosedImmersion.isAffine_surjective_of_isAffine q).2
    (a.appTop (AffineSpace.coord S j))
  let g := AffineSpace.homOfVector (U.ι ≫ f) z
  have hG : q ≫ g = a := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, Category.assoc]
      change q ≫ g ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S =
        C.homOfLE hUV ≫ v ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S
      rw [show g ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S = U.ι ≫ f from
        AffineSpace.homOfVector_over _ _, hv, Scheme.homOfLE_ι_assoc]
      exact morphismRestrict_ι_assoc i U f
    · intro j
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord]
      exact hz j
  refine ⟨U, n, g, hUa, hxU, AffineSpace.homOfVector_over _ _, ?_⟩
  change Etale (q ≫ g)
  rw [hG]
  exact inferInstanceAs (Etale (C.homOfLE hUV ≫ v))

#print axioms exists_affineOpen_lift_etale_coordinates_of_closedImmersion

end
end GonalityDensity
