import SectionFiveThreeTorsionChart
import SectionFiveAffineJDescent
import ModularCanonicalGoodReduction

/-! # The entire finite j-chart of X₁(N) when three divides the level -/

open AlgebraicGeometry CategoryTheory Limits Polynomial
open TauCeti TauCeti.AlgebraicGeometry NajmanSupersingular.YOneModel
namespace SectionFive.ThreeTorsionChart
noncomputable section

variable (N : ℕ) [NeZero N]
local notation "B" => PrimeToLevelRing N

/-- Finiteness of the actual fine modular j-map at every level divisible by three. -/
theorem modularAffine_finite (hN : 4 ≤ N) (h3 : 3 ∣ N) : IsFinite (primeToLevelModularAffineJMap N) := by
  have hunit : IsUnit (N : B) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := B) (N : ℤ)
  obtain ⟨m, hm⟩ := h3
  have h3' : IsUnit (3 : B) := isUnit_of_dvd_unit
    (by refine ⟨(m : B), ?_⟩; rw [hm, Nat.cast_mul, Nat.cast_ofNat]) hunit
  have : IsDomain B := IsLocalization.Away.isDomain (S := B) (by exact_mod_cast NeZero.ne N : (N : ℤ) ≠ 0)
  have := elliptic B h3'
  let W := equation B
  let E : EllObj (levelInvertBase N) :=
    { base := Spec (.of (Chart B)), structureMap := Spec.algebraMap B (Chart B),
      curve := W.toEllipticCurveGeom }
  let l : E.base ⟶ Spec (.of B[X]) := Spec.map (CommRingCat.ofHom (weierstrassAffineJRingHom N W))
  obtain ⟨hf,hs⟩ := j_map_finite_surjective B
  have : IsFinite l := hf
  have : Surjective l := hs
  exact primeToLevelModularAffineJMap_isFinite_of_family N hN E l (ellipticFamilyJMap_weierstrass_eq N W)

theorem boundary_above_infinity (hN : 4 ≤ N) (h3 : 3 ∣ N) (K : Type) [Field K]
    (hK : (N : K) ≠ 0) (x : modularJLineFiber N K hK)
    (hx : x ∉ Set.range (openToModularJLineFiber N K hK)) :
    modularJLineFiberJMap N K hK x ∈ Set.range (projectiveLine.infinitySection K) := by
  have := modularAffine_finite N hN h3
  exact modularJLineFiber_boundary_above_infinity_of_finite N K hK x hx

#print axioms modularAffine_finite
#print axioms boundary_above_infinity

end
end SectionFive.ThreeTorsionChart
