import IgusaTameCuspComponents
import IgusaTameCuspInertia
import IgusaTameConnectedYOne
import IgusaLevelThreeBounds

/-! # Lemma 7.3 and Corollary 7.4 at every tame level

The index `n` denotes a map from positive Igusa level p^(n+1).
At n=0 its immediate predecessor is the tame curve. -/

open AlgebraicGeometry CategoryTheory IsLocalRing TauCeti TauCeti.AlgebraicGeometry
open IgusaTameComponents IgusaTameCuspInertia IgusaPrincipalMass IgusaMarkedTower IgusaGonality
open scoped IntermediateField

namespace IgusaAllTame
noncomputable section
variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N] [Fact p.Prime] [CharP K p]

include p in
/-- At every level at least four, diagonal changes of the second vector of the
Tate marking meet all components of the actual fine modular scheme. -/
theorem exists_diagonalOrbit (hN : (N : K) ≠ 0) (h4 : 4 ≤ N) :
    ∃ c : fullLevelScheme K N, DiagonalOrbit hN (by omega) c := by
  let : NeZero (N : K) := ⟨hN⟩
  have hpN := (not_congr (CharP.cast_eq_zero_iff K p N)).mp hN
  let : IsIntegral (NajmanSupersingular.YOneModel.geometricCurve N K) :=
    IgusaTameConnected.yOne_integral K p N h4 hpN
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  let η := hζ.toRootsOfUnity
  have hη : IsPrimitiveRoot ((η : Kˣ) : K) N := by
    change IsPrimitiveRoot (((hζ.toRootsOfUnity : rootsOfUnity N K) : Kˣ) : K) N
    rwa [hζ.val_toRootsOfUnity_coe]
  let c := cuspMarkPoint K N η hη hN
  exact ⟨c, diagonalOrbit_of_unipotent_fixed hN h4 c (cuspMarkPoint_fixed_upper K N η hη hN (by omega))⟩

/-- Each component carries at least the mass required by the degree estimates. -/
theorem componentMass (T : Mark K p N) :
    (p - 1) * principalIndex N ≤ 12 * T.supersingularCount := by
  classical
  by_cases h : N = 3
  · subst N
    exact IgusaLevelThreeGonality.numericalMass T
  have h4 : 4 ≤ N := by have := T.fine; omega
  obtain ⟨c,hc⟩ := exists_diagonalOrbit (p := p) T.tame h4
  exact mass_of_diagonalOrbit T hc

/-- The project’s tower through a supersingular marking exists on every
geometric component for each permissible tame level. -/
theorem exists_mark_on_component (hN : (N : K) ≠ 0) (h3 : 3 ≤ N) (x : fullLevelScheme K N) :
    ∃ T : Mark K p N, connectedComponent T.point = connectedComponent x := by
  classical
  by_cases h : N = 3
  · subst N
    exact IgusaLevelThreeGonality.exists_mark_on_component hN x
  have h4 : 4 ≤ N := by omega
  obtain ⟨c,hc⟩ := exists_diagonalOrbit (p := p) hN h4
  exact exists_mark_of_diagonalOrbit hN h3 hc x

/-- The subfield of functions pulled back from the immediately preceding level,
expressed as a set in the function field of the upper curve. -/
def previousPullbacks (T : Mark K p N) : (n : ℕ) → Set (T.positive n).functionField
  | 0 => Set.range (T.projection 0).functionFieldMap.hom
  | n+1 => Set.range (T.forget n).functionFieldMap.hom

/-- **Lemma 7.3** on every geometric component for all N ≥ 3 prime to p.
Here r=n+1, and 2n=2r−2. -/
theorem lemma_7_3 (T : Mark K p N) (n : ℕ) (z : (T.positive n).functionField)
    (hz : z ∉ previousPullbacks T n) :
    (p-1) * principalIndex N * p^(2*n) ≤ 24 * Module.finrank K⟮z⟯ (T.positive n).functionField := by
  cases n with
  | zero => simpa only [Nat.mul_zero, pow_zero, Nat.mul_one] using T.first_of_count (componentMass T) hz
  | succ n => exact T.wild_of_count (componentMass T) n hz

/-- **Corollary 7.4** on every geometric component for all N ≥ 3 prime to p.
A function below the strict degree threshold is pulled back from the tame curve. -/
theorem corollary_7_4 (T : Mark K p N) (n : ℕ) (z : (T.positive n).functionField)
    (hdeg : 24 * Module.finrank K⟮z⟯ (T.positive n).functionField <
      (p^(n+1)).totient * principalIndex N) :
    z ∈ Set.range (T.projection n).functionFieldMap.hom :=
  T.descent_of_count (componentMass T) n hdeg

#print axioms exists_diagonalOrbit
#print axioms exists_mark_on_component
#print axioms componentMass
#print axioms lemma_7_3
#print axioms corollary_7_4

end
end IgusaAllTame
