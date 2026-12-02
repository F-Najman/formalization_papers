import DensityCubeFiniteCartierImage
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! # Vertical prime divisors over a base with integral fibres -/

open AlgebraicGeometry CategoryTheory Limits Order TopologicalSpace Topology
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {X Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  (g : X ⟶ Y) [GeometricallyIntegral g] [Flat g] (x : X)

/-- A codimension-one point off the generic fibre lies over a base point of codimension one,
and is the generic point in its fibre. -/
theorem coheightOne_vertical_fibre (hx : coheight x = 1) (hVert : g x ≠ genericPoint Y) :
    coheight (g x) = 1 ∧
      g.asFiber x = genericPoint (g.fiber (g x)) := by
  let z : g ⁻¹' {g x} := ⟨x, rfl⟩
  have hsum : 1 = coheight (g x) + coheight z :=
    hx ▸ g.coheight_eq_coheight_add_coheight_preimage (Flat.generalizingMap g) x
  have hBase0 : coheight (g x) ≠ 0 := fun he ↦
    hVert (TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (coheight_eq_zero.mp he))
  have hBase1 : coheight (g x) = 1 := le_antisymm
    (hsum.symm ▸ le_add_right (le_refl (coheight (g x)))) (Order.one_le_iff_ne_zero.mpr hBase0)
  refine ⟨hBase1, ?_⟩
  have hZ0 : coheight z = 0 := ENat.add_right_injective_of_ne_top (by simp : (1 : ℕ∞) ≠ ⊤) <| by
    rw [hBase1] at hsum
    simpa only [add_zero] using hsum.symm
  have hzmax : IsMax z := coheight_eq_zero.mp hZ0
  let e := g.fiberHomeo (g x)
  have hGen : e (genericPoint (g.fiber (g x))) ⤳ z := by
    have h := (genericPoint_specializes (e.symm z)).map e.continuous
    rwa [e.apply_symm_apply] at h
  have hBack : z ⤳ e (genericPoint (g.fiber (g x))) := by
    apply (subtype_specializes_iff _ _).mpr
    exact hzmax ((subtype_specializes_iff _ _).mp hGen)
  have he : z = e (genericPoint (g.fiber (g x))) := (hBack.antisymm hGen).eq
  apply e.injective
  change e (e.symm z) = e (genericPoint (g.fiber (g x)))
  rw [e.apply_symm_apply, he]

/-- For an open flat morphism with geometrically integral fibres, the closure of a vertical
codimension-one point is the inverse image of the closure of its image. -/
theorem closure_vertical_coheightOne [UniversallyOpen g]
    (hx : coheight x = 1) (hVert : g x ≠ genericPoint Y) :
    closure ({x} : Set X) = g ⁻¹' closure ({g x} : Set Y) := by
  obtain ⟨-, hGeneric⟩ := coheightOne_vertical_fibre g x hx hVert
  rw [g.isOpenMap.preimage_closure_eq_closure_preimage g.continuous]
  refine Set.Subset.antisymm (closure_mono (Set.singleton_subset_iff.mpr rfl))
    (closure_minimal (fun y hy ↦ ?_) isClosed_closure)
  let e := g.fiberHomeo (g x)
  have hz : g.asFiber x ⤳ e.symm ⟨y, hy⟩ := hGeneric ▸ genericPoint_specializes _
  have hze := hz.map e.continuous
  change e (e.symm ⟨x, rfl⟩) ⤳ e (e.symm ⟨y, hy⟩) at hze
  rw [e.apply_symm_apply, e.apply_symm_apply] at hze
  exact (hze.map continuous_subtypeVal).mem_closure

/-- The reduced vertical divisor over a codimension-one point is the scheme-theoretic
pullback of the reduced base divisor. -/
theorem comap_vanishingIdeal_vertical_coheightOne [UniversallyOpen g]
    (hx : coheight x = 1) (hVert : g x ≠ genericPoint Y) :
    (AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal
        ⟨closure {g x}, isClosed_closure⟩).comap g =
      AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩ := by
  let D : Y.IdealSheafData := AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal
    ⟨closure {g x}, isClosed_closure⟩
  have : IsReduced D.subscheme := by dsimp [D]; infer_instance
  have : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  have hD' : IsReduced (pullback g D.subschemeι) := inferInstance
  have hD : IsReduced (D.comap g).subscheme := isReduced_of_isOpenImmersion (D.comapIso g).hom
  have hSupp : (D.comap g).support = ⟨closure {x}, isClosed_closure⟩ := by
    apply Closeds.ext
    rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage,
      Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk, Closeds.coe_mk,
      closure_vertical_coheightOne g x hx hVert]
  change D.comap g = _
  rw [← (Scheme.IdealSheafData.isReduced_subscheme_iff_radical_eq _).mp hD,
    ← Scheme.IdealSheafData.vanishingIdeal_support, hSupp]

#print axioms coheightOne_vertical_fibre
#print axioms closure_vertical_coheightOne
#print axioms comap_vanishingIdeal_vertical_coheightOne

end
end GonalityDensity
