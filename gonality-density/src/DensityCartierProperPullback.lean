import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.Scheme.CohenMacaulay
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.Sober
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic

/-!
# Proper pullback of effective Cartier divisors

A dense open avoiding an effective Cartier divisor suffices for its pullback
to be Cartier on a Cohen–Macaulay scheme, even if that scheme is nonreduced.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- A locally principal ideal with dense open complement is Cartier on a
Cohen–Macaulay scheme. -/
theorem isEffectiveCartier_of_locallyPrincipal_of_dense_support_compl
    [X.IsCohenMacaulay] (J : X.IdealSheafData)
    (hPrincipal : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
      ∃ a : Γ(X, U), J.ideal U = Ideal.span {a})
    (hDense : Dense ((J.support : Set X)ᶜ)) :
    J.IsEffectiveCartier := by
  intro x
  obtain ⟨U, hx, a, ha⟩ := hPrincipal x
  let R := Γ(X, U)
  have hCM : TauCeti.Ring.IsCohenMacaulay R := U.property.isCohenMacaulay
  have hNoeth : IsNoetherianRing R := inferInstance
  have hS : Module.SatisfiesSerreS 1 R R :=
    (TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp hCM) 1
  have hminimal : associatedPrimes R R = minimalPrimes R := by
    have hann : Module.annihilator R R = ⊥ := Module.annihilator_eq_bot.2 inferInstance
    simpa only [hann] using Module.satisfiesSerreS_one_iff.mp hS
  have hOpen : (U.property.fromSpec ⁻¹' (J.support : Set X))ᶜ =
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) := by
    ext p
    have hp : U.property.fromSpec p ∈ U.val := by
      change U.property.fromSpec p ∈ (U.val : Set X)
      rw [← U.property.range_fromSpec]
      exact Set.mem_range_self p
    change ¬ U.property.fromSpec p ∈ J.support ↔ p ∈ PrimeSpectrum.basicOpen a
    rw [← mem_supportSet_iff_mem_support, mem_supportSet_iff_of_mem hp, ha]
    change ¬ p ∈ U.property.fromSpec ⁻¹' X.zeroLocus _ ↔ _
    rw [U.property.fromSpec_preimage_zeroLocus, PrimeSpectrum.zeroLocus_span]
    change p ∈ (PrimeSpectrum.zeroLocus {a})ᶜ ↔ _
    rw [← PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
    rfl
  have hDense' : Dense (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) := by
    rw [← hOpen, ← Set.preimage_compl]
    have : IsOpenImmersion U.property.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec _
    exact hDense.preimage U.property.fromSpec.isOpenEmbedding.isOpenMap
  have hRegular : a ∈ nonZeroDivisors R := by
    by_contra hn
    have he : a ∈ ⋃ p ∈ associatedPrimes R R, (p : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors]
      exact hn
    obtain ⟨p, hp, hap⟩ := Set.mem_iUnion₂.mp he
    have hmin : p ∈ minimalPrimes R := hminimal ▸ hp
    have hAvoid := PrimeSpectrum.mem_of_isOpen_of_dense_of_mem_minimalPrimes
      (minimalPrimes.finite_of_isNoetherianRing R) (PrimeSpectrum.basicOpen a).isOpen
      hDense' (p := ⟨p, hmin.1.1⟩) hmin
    exact (PrimeSpectrum.mem_basicOpen a _).mp hAvoid hap
  exact ⟨U, hx, a,
    IsSMulRegular.of_right_eq_zero_of_smul (mem_nonZeroDivisors_iff_left.mp hRegular), ha⟩

/-- An effective Cartier divisor can be pulled back along a morphism from a
Cohen–Macaulay scheme if a dense open of the source avoids its support. -/
theorem IsEffectiveCartier.comap_of_dense_support_compl
    [X.IsCohenMacaulay] {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier)
    (f : X ⟶ Y) (hd : Dense (f ⁻¹' (I.support : Set Y)ᶜ)) :
    (I.comap f).IsEffectiveCartier := by
  apply isEffectiveCartier_of_locallyPrincipal_of_dense_support_compl
  · intro x
    obtain ⟨U, hxU, a, hUa⟩ := hI.locallyPrincipal (f x)
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxU (f ⁻¹ᵁ U.val).isOpen
    refine ⟨⟨V, hV⟩, hxV, f.appLE U.val V hVU a, ?_⟩
    rw [ideal_comap_of_le I f U ⟨V, hV⟩ hVU, hUa, Ideal.map_span, Set.image_singleton]
  · simpa only [support_comap, Closeds.coe_preimage, ← Set.preimage_compl] using hd

/-- An effective Cartier divisor pulls back to a Cartier divisor if each
irreducible component of the Cohen–Macaulay source meets its complement. -/
theorem IsEffectiveCartier.comap_of_avoids_irreducibleComponents
    [X.IsCohenMacaulay] {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier)
    (f : X ⟶ Y) (h : ∀ K ∈ irreducibleComponents X, ∃ x ∈ K, f x ∉ I.support) :
    (I.comap f).IsEffectiveCartier := by
  apply hI.comap_of_dense_support_compl f
  apply (dense_iff_closure_eq.mpr genericPoints.closure).mono
  intro x hx
  have hK : closure {x} ∈ irreducibleComponents X :=
    TauCeti.bijOn_closure_singleton_genericPoints.mapsTo hx
  obtain ⟨y, hyK, hy⟩ := h _ hK
  exact (specializes_iff_mem_closure.mpr hyK).mem_open
    (I.support.isClosed.isOpen_compl.preimage f.continuous) hy

end AlgebraicGeometry.Scheme.IdealSheafData

#print axioms AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.comap_of_dense_support_compl

#print axioms AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.comap_of_avoids_irreducibleComponents
