import DensityCubeVerticalDivisorSupport
import TauCeti.AlgebraicGeometry.CartierDivisor.Excision

/-! # Descent of line-bundle classes trivial over a nonempty base open -/

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  [IsNoetherian X] [IsLocallyNoetherian Y]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
  (g : X ⟶ Y) [GeometricallyIntegral g] [Flat g] [UniversallyOpen g]

/-- A line-bundle class trivial above one nonempty base open descends to the base, provided
both schemes are locally factorial and the map is flat with geometrically integral fibres. -/
theorem exists_pullback_lineBundleClass_of_trivial_on_preimage
    {U : Y.Opens} (hU : (U : Set Y).Nonempty) {a : LineBundleClass X}
    (ha : pullback (g ⁻¹ᵁ U).ι a = 1) :
    ∃ c : LineBundleClass Y, pullback g c = a := by
  let j := (g ⁻¹ᵁ U).ι
  let B : Subgroup (LineBundleClass X) := (LineBundleClass.pullbackHom g).range
  let S : Set (LineBundleClass X) :=
    {primeDivisorClass η | (η : CodimensionOnePoint X) (_ : (η : X) ∉ Set.range j)}
  have hS : S ⊆ B := by
    rintro b ⟨η, hη, rfl⟩
    have hVert : g η.val ≠ genericPoint Y := by
      intro he
      have hGen : genericPoint Y ∈ U := (genericPoint_spec Y).mem_open_set_iff U.isOpen |>.mpr
        (by obtain ⟨y, hy⟩ := hU; exact ⟨y, trivial, hy⟩)
      have hm : η.val ∈ g ⁻¹ᵁ U := by
        change g η.val ∈ U
        rwa [he]
      apply hη
      rwa [Scheme.Opens.range_ι]
    have hCodim : coheight (g η.val) = 1 := (coheightOne_vertical_fibre g η.val η.property hVert).1
    let ξ : CodimensionOnePoint Y := ⟨g η.val, hCodim⟩
    refine ⟨primeDivisorClass ξ, ?_⟩
    change pullback g (primeDivisorClass ξ) = primeDivisorClass η
    have hξ := isEffectiveCartier_vanishingIdeal_closure_singleton hCodim
    have hη' := isEffectiveCartier_vanishingIdeal_closure_singleton η.property
    rw [primeDivisorClass_def, primeDivisorClass_def, pullback_inv,
      hξ.pullback_mk_toInvertibleSheaf (hξ.comap g)]
    exact congrArg Inv.inv (mk_toInvertibleSheaf_congr _ hη'
      (comap_vanishingIdeal_vertical_coheightOne g η.val η.property hVert))
  exact ((Subgroup.closure_le B).mpr hS)
    ((pullback_eq_one_iff_mem_closure_of_isOpenImmersion j).mp ha)

#print axioms exists_pullback_lineBundleClass_of_trivial_on_preimage

end
end GonalityDensity
