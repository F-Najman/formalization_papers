import DensityCartierProperPullback
import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
import TauCeti.Topology.Irreducible
import Lemma43Intersection
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Ambient properness from the numerical degrees of divisor components

For equidimensional Cartier divisors sharing no component, the restricted
intersection is Cartier on the first divisor when it is Cohen–Macaulay.
The change of ratio of the two positive component degrees gives the
needed disjointness even when the pullback has multiplicities.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

open Scheme Scheme.IdealSheafData

/-- Use the ambient closed subsets underlying the irreducible components. -/
noncomputable def ambientDivisorComponents {X : Scheme.{u}} (I : X.IdealSheafData) : Set (Set X) :=
  (I.subschemeι '' ·) '' irreducibleComponents I.subscheme

/-- The component criterion gives Cartier properness for equidimensional
divisors of the same finite dimension. -/
theorem isEffectiveCartier_comap_of_disjoint_equidimensional_components
    {X : Scheme.{u}} {I J : X.IdealSheafData} [I.subscheme.IsCohenMacaulay]
    (hJ : J.IsEffectiveCartier) (n : ℕ)
    (hI_dim : ∀ W ∈ ambientDivisorComponents I, topologicalKrullDim W = n)
    (hJ_dim : ∀ W ∈ ambientDivisorComponents J, topologicalKrullDim W = n)
    (hDisj : Disjoint (ambientDivisorComponents I) (ambientDivisorComponents J)) :
    (J.comap I.subschemeι).IsEffectiveCartier := by
  apply hJ.comap_of_avoids_irreducibleComponents
  intro W hW
  obtain ⟨z, hz, rfl⟩ := TauCeti.bijOn_closure_singleton_genericPoints.surjOn hW
  let U := I.subschemeι '' closure {z}
  have hU : U ∈ ambientDivisorComponents I := ⟨_, hW, rfl⟩
  refine ⟨z, subset_closure (Set.mem_singleton _), fun hzJ ↦ ?_⟩
  change I.subschemeι z ∈ (J.support : Set X) at hzJ
  rw [← J.range_subschemeι] at hzJ
  obtain ⟨y, hy⟩ := hzJ
  let V' := irreducibleComponent y
  let V := J.subschemeι '' V'
  have hV' : V' ∈ irreducibleComponents J.subscheme :=
    irreducibleComponent_mem_irreducibleComponents y
  have hV : V ∈ ambientDivisorComponents J := ⟨_, hV', rfl⟩
  have hVc : IsClosed V := J.subschemeι.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hV')
  have hVi : IsIrreducible V := hV'.1.image _ J.subschemeι.continuous.continuousOn
  have hUc : IsClosed U := I.subschemeι.isClosedMap _ isClosed_closure
  have hSub : U ⊆ V := by
    apply Set.image_subset_iff.mpr
    apply closure_minimal _ (hVc.preimage I.subschemeι.continuous)
    rw [Set.singleton_subset_iff]
    exact ⟨y, mem_irreducibleComponent, hy⟩
  have hEq : U = V := by
    by_contra hNe
    have hStrict : U ⊂ V := ⟨hSub, fun hBack ↦ hNe (hSub.antisymm hBack)⟩
    have hDim := hVi.topologicalKrullDim_lt hUc hStrict (by
      rw [hI_dim U hU]
      exact fun h ↦ ENat.natCast_ne_top n (WithBot.coe_injective h))
    rw [hI_dim U hU, hJ_dim V hV] at hDim
    exact (lt_irrefl _ hDim)
  exact Set.disjoint_left.mp hDisj hU (hEq ▸ hV)

/-- The Section 4 numerical comparison supplies actual Cartier properness
once the component degree equalities and the component pullback are known. -/
theorem isEffectiveCartier_comap_of_scaled_component_degrees
    {X : Scheme.{u}} {I J : X.IdealSheafData} [I.subscheme.IsCohenMacaulay]
    (hJ : J.IsEffectiveCartier) (n : ℕ)
    (hI_dim : ∀ W ∈ ambientDivisorComponents I, topologicalKrullDim W = n)
    (hJ_dim : ∀ W ∈ ambientDivisorComponents J, topologicalKrullDim W = n)
    (pullComponent : Set X → Set X)
    (hComp : ambientDivisorComponents J = pullComponent '' ambientDivisorComponents I)
    (degree₁ degree₂ multiplicity : Set X → ℝ) {b h q : ℝ}
    (hb : 0 < b) (hh : 0 < h) (hq : 1 < q)
    (hdegree₁ : ∀ W ∈ ambientDivisorComponents I, degree₁ W = b)
    (hdegree₂ : ∀ W ∈ ambientDivisorComponents I, degree₂ W = h)
    (hpull₁ : ∀ W ∈ ambientDivisorComponents I,
      multiplicity W * degree₁ (pullComponent W) = degree₁ W)
    (hpull₂ : ∀ W ∈ ambientDivisorComponents I,
      multiplicity W * degree₂ (pullComponent W) = q * degree₂ W) :
    (J.comap I.subschemeι).IsEffectiveCartier := by
  apply isEffectiveCartier_comap_of_disjoint_equidimensional_components hJ n hI_dim hJ_dim
  rw [hComp]
  exact disjoint_image_of_scaled_degrees _ pullComponent degree₁ degree₂ multiplicity
    hb hh hq hdegree₁ hdegree₂ hpull₁ hpull₂

set_option backward.isDefEq.respectTransparency false in
/-- A universal homeomorphism pulls back the component sets of the actual
scheme-theoretic inverse-image divisor by inverse image on the ambient space. -/
theorem ambientDivisorComponents_comap_universalHomeomorphism
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsUniversalHomeomorphism f] (I : Y.IdealSheafData) :
    ambientDivisorComponents (I.comap f) = (f ⁻¹' ·) '' ambientDivisorComponents I := by
  let J := I.comap f
  let g := subschemeMap J I f (I.le_map_comap f)
  have hPB : IsPullback J.subschemeι g f I.subschemeι := I.isPullback_comap_subschemeι f
  have : IsUniversalHomeomorphism g := MorphismProperty.of_isPullback hPB inferInstance
  let e := (IsUniversalHomeomorphism.isHomeomorph g).homeomorph g
  have hComp (y : J.subscheme) : f (J.subschemeι y) = I.subschemeι (e y) := by
    change (J.subschemeι ≫ f) y = (g ≫ I.subschemeι) y
    rw [hPB.w]
  have hSet (W : Set I.subscheme) :
      J.subschemeι '' (e.symm '' W) = f ⁻¹' (I.subschemeι '' W) := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, by rw [hComp, e.apply_symm_apply]⟩
    · rintro ⟨z, hz, heq⟩
      have hx : x ∈ (J.support : Set X) := by
        rw [show J = I.comap f from rfl, support_comap]
        change f x ∈ (I.support : Set Y)
        rw [← heq, ← I.range_subschemeι]
        exact Set.mem_range_self z
      rw [← J.range_subschemeι] at hx
      obtain ⟨y, rfl⟩ := hx
      have hy : e y = z := I.subschemeι.injective ((hComp y).symm.trans heq.symm)
      exact ⟨y, ⟨z, hz, hy ▸ e.symm_apply_apply y⟩, rfl⟩
  ext Z
  constructor
  · rintro ⟨W, hW, rfl⟩
    let C := e.irreducibleComponentsEquiv ⟨W, hW⟩
    refine ⟨I.subschemeι '' C.val, ⟨C.val, C.property, rfl⟩, ?_⟩
    change f ⁻¹' (I.subschemeι '' C.val) = J.subschemeι '' W
    rw [← hSet]
    congr 1
    rw [← Homeomorph.coe_irreducibleComponentsEquiv_symm_apply]
    exact congrArg Subtype.val (e.irreducibleComponentsEquiv.symm_apply_apply ⟨W, hW⟩)
  · rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩
    let C := e.irreducibleComponentsEquiv.symm ⟨W, hW⟩
    refine ⟨C.val, C.property, ?_⟩
    change J.subschemeι '' C.val = _
    rw [Homeomorph.coe_irreducibleComponentsEquiv_symm_apply]
    exact hSet W

/-- A flat universal homeomorphism meets the horizontal divisor properly
when the numerical degree ratio changes on every pulled-back component. -/
theorem isEffectiveCartier_comap_universalHomeomorphism_of_scaled_degrees
    {X : Scheme.{u}} {I : X.IdealSheafData} [I.subscheme.IsCohenMacaulay]
    (hI : I.IsEffectiveCartier) (f : X ⟶ X) [Flat f] [IsUniversalHomeomorphism f]
    (n : ℕ) (hDim : ∀ W ∈ ambientDivisorComponents I, topologicalKrullDim W = n)
    (degree₁ degree₂ multiplicity : Set X → ℝ) {b h q : ℝ}
    (hb : 0 < b) (hh : 0 < h) (hq : 1 < q)
    (hdegree₁ : ∀ W ∈ ambientDivisorComponents I, degree₁ W = b)
    (hdegree₂ : ∀ W ∈ ambientDivisorComponents I, degree₂ W = h)
    (hpull₁ : ∀ W ∈ ambientDivisorComponents I,
      multiplicity W * degree₁ (f ⁻¹' W) = degree₁ W)
    (hpull₂ : ∀ W ∈ ambientDivisorComponents I,
      multiplicity W * degree₂ (f ⁻¹' W) = q * degree₂ W) :
    ((I.comap f).comap I.subschemeι).IsEffectiveCartier := by
  have hComp := ambientDivisorComponents_comap_universalHomeomorphism f I
  let e := (IsUniversalHomeomorphism.isHomeomorph f).homeomorph f
  have hDim' (W : Set X) (hW : W ∈ ambientDivisorComponents (I.comap f)) :
      topologicalKrullDim W = n := by
    rw [hComp] at hW
    obtain ⟨U, hU, rfl⟩ := hW
    have heq : e.symm '' U = f ⁻¹' U := congrFun e.image_symm U
    change topologicalKrullDim (f ⁻¹' U) = n
    rw [← heq]
    exact (e.symm.image U).isHomeomorph.topologicalKrullDim_eq.symm.trans (hDim U hU)
  exact isEffectiveCartier_comap_of_scaled_component_degrees (hI.comap f) n hDim hDim'
    _ hComp _ _ _ hb hh hq hdegree₁ hdegree₂ hpull₁ hpull₂

#print axioms isEffectiveCartier_comap_universalHomeomorphism_of_scaled_degrees

#print axioms ambientDivisorComponents_comap_universalHomeomorphism

#print axioms isEffectiveCartier_comap_of_disjoint_equidimensional_components
#print axioms isEffectiveCartier_comap_of_scaled_component_degrees

end GonalityDensity
