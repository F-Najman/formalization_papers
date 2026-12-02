import DensityAtThreeIntersection
import DensityCartierProperPullback
import TauCeti.AlgebraicGeometry.Morphisms.NoetherianAlteration
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# A horizontal finite divisor cannot contain a whole curve fibre

If an entire fibre is contained in the divisor, its generic point lies
above the generic point of the parameter. Finiteness makes it a
component-generic point of the divisor. Its component is then mapped to
a single point of the curve, contrary to horizontality.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

open Scheme Scheme.IdealSheafData

variable {k : Type u} [Field k] {C A : Scheme.{u}}
  (c : C ⟶ Spec (.of k)) (a : A ⟶ Spec (.of k))
  [IsSeparated c] [IsIntegral A] [Nontrivial C]

local notation "X" => (pullback c a : Scheme)
local notation "p" => pullback.fst c a
local notation "q" => pullback.snd c a

set_option backward.isDefEq.respectTransparency false in
/-- If every component of a finite divisor dominates the first curve, each
rational fibre over that curve contains a point outside the divisor. -/
theorem exists_productFiber_point_notMem_support_of_horizontal
    (I : (X).IdealSheafData) [IsFinite (I.subschemeι ≫ q)]
    (hHorizontal : ∀ z ∈ genericPoints I.subscheme,
      Dense ((I.subschemeι ≫ p) '' closure {z}))
    (x : Spec (.of k) ⟶ C) (hx : x ≫ c = 𝟙 _) :
    ∃ y : A, productFiber c a x hx y ∉ I.support := by
  let F := productFiber c a x hx
  have : IsClosedImmersion F := productFiber_isClosedImmersion c a x hx
  by_contra! h
  have hRange : Set.range F ⊆ (I.support : Set X) := by
    rintro _ ⟨y, rfl⟩
    exact h y
  have hker : I.subschemeι.ker ≤ F.ker := by
    rw [I.ker_subschemeι]
    exact (le_support_iff_le_vanishingIdeal.mp le_rfl).trans
      (vanishingIdeal_le_ker_of_range_subset F hRange)
  let l := IsClosedImmersion.lift I.subschemeι F hker
  have hl : l ≫ I.subschemeι = F := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (l ≫ I.subschemeι) := hl.symm ▸ inferInstanceAs (IsClosedImmersion F)
  have : IsClosedImmersion l := IsClosedImmersion.of_comp_isClosedImmersion l I.subschemeι
  let r := I.subschemeι ≫ q
  have hr : l ≫ r = 𝟙 A := by
    rw [← Category.assoc, hl]
    simp [F, productFiber]
  let z := l (genericPoint A)
  have hzr : r z = genericPoint A := by
    change (l ≫ r) (genericPoint A) = _
    rw [hr]
    rfl
  have hgA : genericPoint A ∈ genericPoints A := by
    refine TauCeti.mem_genericPoints_iff.mpr fun y hy ↦ ?_
    exact (hy.antisymm (genericPoint_specializes y)).eq
  have hz : z ∈ genericPoints I.subscheme :=
    (r.isFiniteOverGenericPoints_of_isFinite).mem_genericPoints (hzr ▸ hgA)
  have hzRange : closure ({z} : Set I.subscheme) ⊆ Set.range l :=
    l.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr ⟨genericPoint A, rfl⟩)
  have hClosed : IsClosed (Set.range x) := by
    have : IsClosedImmersion x := x.isClosedImmersion_of_comp_eq_id hx
    exact x.isClosedEmbedding.isClosed_range
  have hIncl : (I.subschemeι ≫ p) '' closure ({z} : Set I.subscheme) ⊆ Set.range x := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨v, rfl⟩ := hzRange hy
    have hcomp : l ≫ I.subschemeι ≫ p = a ≫ x := by
      rw [← Category.assoc, hl]
      simp [F, productFiber]
    exact ⟨a v, (congrArg (fun f : A ⟶ C ↦ f v) hcomp).symm⟩
  have hall : Set.univ ⊆ Set.range x := by
    rw [← (hHorizontal z hz).closure_eq]
    exact closure_minimal hIncl hClosed
  have hs : Function.Surjective x := fun y ↦ hall (Set.mem_univ y)
  exact (not_nontrivial_iff_subsingleton.mpr hs.subsingleton) inferInstance

set_option backward.isDefEq.respectTransparency false in
omit [IsIntegral A] in
/-- Horizontality also forces proper intersection of the divisor with each
rational fibre over the first curve. -/
theorem isEffectiveCartier_productFiber_on_horizontal
    [SmoothOfRelativeDimension 1 c] [Flat a]
    {I : (X).IdealSheafData} [I.subscheme.IsCohenMacaulay]
    (hHorizontal : ∀ z ∈ genericPoints I.subscheme,
      Dense ((I.subschemeι ≫ p) '' closure {z}))
    (x : Spec (.of k) ⟶ C) (hx : x ≫ c = 𝟙 _) :
    ((productFiber c a x hx).ker.comap I.subschemeι).IsEffectiveCartier := by
  let F := productFiber c a x hx
  have hFr : IsClosedImmersion F := productFiber_isClosedImmersion c a x hx
  apply (isEffectiveCartier_ker_productFiber c a x hx).comap_of_avoids_irreducibleComponents
  intro W hW
  obtain ⟨z, hz, rfl⟩ := TauCeti.bijOn_closure_singleton_genericPoints.surjOn hW
  have hs : Set.range F = p ⁻¹' Set.range x :=
    Scheme.Pullback.range_fst_of_isPullback (isPullback_productFiber c a x hx)
  have hxclosed : IsClosed (Set.range x) := by
    have : IsClosedImmersion x := x.isClosedImmersion_of_comp_eq_id hx
    exact x.isClosedEmbedding.isClosed_range
  by_contra! h
  have hIncl : (I.subschemeι ≫ p) '' closure ({z} : Set I.subscheme) ⊆ Set.range x := by
    rintro _ ⟨y, hy, rfl⟩
    have hb := h y hy
    change I.subschemeι y ∈ (F.ker.support : Set X) at hb
    rwa [Scheme.Hom.support_ker, F.isClosedEmbedding.isClosed_range.closure_eq, hs] at hb
  have hall : Set.univ ⊆ Set.range x := by
    rw [← (hHorizontal z hz).closure_eq]
    exact closure_minimal hIncl hxclosed
  have hsurj : Function.Surjective x := fun y ↦ hall (Set.mem_univ y)
  exact (not_nontrivial_iff_subsingleton.mpr hsurj.subsingleton) inferInstance

end
end GonalityDensity

#print axioms GonalityDensity.exists_productFiber_point_notMem_support_of_horizontal
#print axioms GonalityDensity.isEffectiveCartier_productFiber_on_horizontal
