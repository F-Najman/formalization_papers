import TauCeti.AlgebraicGeometry.Scheme.ZeroLocusComponents
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.Topology.Sober

/-! # Reduced components of an effective Cartier divisor -/

open CategoryTheory AlgebraicGeometry TopologicalSpace Order
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

namespace GonalityDensity

universe u

set_option backward.isDefEq.respectTransparency.types false in
/-- A component-generic point of an effective Cartier divisor in an integral
locally Noetherian scheme has codimension one in the ambient scheme. -/
theorem coheight_component_of_effectiveCartier {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    {x : I.subscheme} (hx : x ∈ genericPoints ↥I.subscheme) :
    coheight (I.subschemeι x) = 1 := by
  obtain ⟨Y, hY, j, hj, ⟨y, hy⟩, a, ha, heq⟩ :=
    (isEffectiveCartier_iff_exists_isOpenImmersion I).mp hI (I.subschemeι x)
  have : Nonempty Y := ⟨y⟩
  have : IsIntegral Y := isIntegral_of_isOpenImmersion j
  have : IsLocallyNoetherian Y := isLocallyNoetherian_of_isOpenImmersion j
  have ha' : a ≠ 0 := by
    intro h
    exact zero_ne_one (ha (show a • (0 : Γ(Y, ⊤)) = a • 1 by simp [h]))
  have hmem (z : Y) : z ∈ Y.zeroLocus {a} ↔ j z ∈ I.support := by
    have he := congrArg (fun J : Y.IdealSheafData ↦ (J.support : Set Y)) heq
    rw [support_comap, Closeds.coe_preimage, coe_support_ofIdealTop, Scheme.zeroLocus_span] at he
    exact (Set.ext_iff.mp he z).symm
  have hmax : Maximal (· ∈ Y.zeroLocus {a}) y := by
    refine ⟨(hmem y).mpr ?_, fun z hz (hzy : z ⤳ y) ↦ ?_⟩
    · rw [hy]
      exact x.property
    · have hz' : j z ∈ Set.range I.subschemeι := by
        rw [I.range_subschemeι]
        exact (hmem z).mp hz
      obtain ⟨z', hz'⟩ := hz'
      have hs := hzy.map j.continuous
      rw [hy, ← hz'] at hs
      have hs' := I.subschemeι.isClosedEmbedding.isInducing.specializes_iff.mp hs
      have hz'x := TauCeti.mem_genericPoints_iff.mp hx z' hs'
      have hyz : j z = j y := by rw [hy, ← hz', hz'x]
      exact (j.isOpenEmbedding.injective hyz).le
  rw [← hy, coheight_eq_of_isOpenImmersion j]
  exact TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_of_maximal_mem_zeroLocus ha' hmax

/-- The reduced closure of each component of a Cartier divisor is again
Cartier in a locally factorial ambient scheme. -/
theorem reduced_component_of_effectiveCartier {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [∀ y : X, UniqueFactorizationMonoid (X.presheaf.stalk y)]
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    {x : I.subscheme} (hx : x ∈ genericPoints ↥I.subscheme) :
    (vanishingIdeal ⟨closure {I.subschemeι x}, isClosed_closure⟩).IsEffectiveCartier :=
  isEffectiveCartier_vanishingIdeal_closure_singleton
    (coheight_component_of_effectiveCartier I hI hx)

set_option backward.isDefEq.respectTransparency.types false in
/-- A reduced closed subscheme supported on one component of an effective
Cartier divisor is itself Cartier in a locally factorial ambient scheme. -/
theorem isEffectiveCartier_ker_comp_of_component {X Z : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [∀ y : X, UniqueFactorizationMonoid (X.presheaf.stalk y)]
    [IsReduced Z] (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (i : Z ⟶ I.subscheme) [IsClosedImmersion i] {x : I.subscheme}
    (hx : x ∈ genericPoints ↥I.subscheme) (hi : Set.range i = closure {x}) :
    (i ≫ I.subschemeι).ker.IsEffectiveCartier := by
  let S : Closeds X := ⟨closure {I.subschemeι x}, isClosed_closure⟩
  have h : Set.range (i ≫ I.subschemeι) = (S : Set X) := by
    change Set.range (I.subschemeι ∘ i) = closure {I.subschemeι x}
    rw [Set.range_comp, hi, ← Set.image_singleton]
    exact (I.subschemeι.isClosedMap.closure_image_eq_of_continuous I.subschemeι.continuous {x}).symm
  let e := IsClosedImmersion.lift (vanishingIdeal S).subschemeι (i ≫ I.subschemeι)
    (by simpa using vanishingIdeal_le_ker_of_range_subset (i ≫ I.subschemeι) h.le)
  have : IsIso e := (i ≫ I.subschemeι).isIso_lift_subschemeι_vanishingIdeal h
  have he : e ≫ (vanishingIdeal S).subschemeι = i ≫ I.subschemeι :=
    IsClosedImmersion.lift_fac _ _ _
  rw [← he, Scheme.Hom.ker_comp_of_isIso, ker_subschemeι]
  exact reduced_component_of_effectiveCartier I hI hx

#print axioms coheight_component_of_effectiveCartier
#print axioms reduced_component_of_effectiveCartier
#print axioms isEffectiveCartier_ker_comp_of_component

end GonalityDensity
