import DensityMordellLangWeightedPolarization
import DensityMordellLangWeightedLineBundle

/-!
# The weighted product line as a single external product

The line at each endpoint occurs once. In the interior it occurs
twice, with the square scale from multiplication on the abelian
variety in either case.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] {J : AbelianVariety k} {n : ℕ}

local notation "B" => Spec (CommRingCat.of k)
local notation "G" => J.toOver

/-- Number of adjacent pairs in which the factor appears. -/
def adjacentFactorMultiplicity (i : Fin (n + 1)) : ℕ :=
  (if 0 < i.val then 1 else 0) + (if i.val < n then 1 else 0)

theorem adjacentFactorMultiplicity_pos (hn : 0 < n) (i : Fin (n + 1)) :
    0 < adjacentFactorMultiplicity i := by
  by_cases hi : 0 < i.val
  · simp [adjacentFactorMultiplicity, hi]
  · have h : i.val < n := by omega
    simp [adjacentFactorMultiplicity, hi, h]

theorem adjacentFactorMultiplicity_le_two (i : Fin (n + 1)) :
    adjacentFactorMultiplicity i ≤ 2 := by
  unfold adjacentFactorMultiplicity
  split <;> split <;> omega

private theorem prod_adjacent_eq {M : Type*} [CommMonoid M] (f : Fin (n + 1) → M) :
    (∏ i : Fin n, f i.succ * f i.castSucc) = ∏ i, f i ^ adjacentFactorMultiplicity i := by
  have h₁ : (∏ i : Fin (n + 1), f i ^ (if 0 < i.val then 1 else 0)) = ∏ i : Fin n, f i.succ := by
    rw [Fin.prod_univ_succ]
    simp
  have h₂ : (∏ i : Fin (n + 1), f i ^ (if i.val < n then 1 else 0)) = ∏ i : Fin n, f i.castSucc := by
    rw [Fin.prod_univ_castSucc]
    simp
  simp only [adjacentFactorMultiplicity, pow_add, Finset.prod_mul_distrib, h₁, h₂]

/-- The actual Rémond product polarization has one factor of exponent
equal to the square weight times the adjacent multiplicity on each
coordinate scheme. -/
theorem weightedFactorClass_eq_external {X : Fin (n + 1) → Over B}
    (e : ∀ i, X i ⟶ G) (w : Fin (n + 1) → ℕ) (L : LineBundleClass J.toScheme)
    (hSym : LineBundleClass.pullback (ι[G]).left L = L) (hCube : CubicalLineBundleClass J L) :
    weightedFactorClass e w L = ∏ i : Fin (n + 1), LineBundleClass.pullback (Pi.π X i).left
      ((LineBundleClass.pullback (e i).left L) ^ (w i ^ 2 * adjacentFactorMultiplicity i)) := by
  let f (i : Fin (n + 1)) := LineBundleClass.pullback (Pi.π X i).left
    ((LineBundleClass.pullback (e i).left L) ^ (w i ^ 2))
  have hIndividual (i : Fin (n + 1)) :
      LineBundleClass.pullback (((Pi.π X i ≫ e i) ^ w i).left) L = f i := by
    rw [abelianPullbackClass_natPow J L hSym hCube, Over.comp_left, ← LineBundleClass.pullback_comp]
    exact ((LineBundleClass.pullbackHom (Pi.π X i).left).map_pow _ _).symm
  change (∏ i : Fin n, LineBundleClass.pullback (((Pi.π X i.succ ≫ e i.succ) ^ w i.succ).left) L *
    LineBundleClass.pullback (((Pi.π X i.castSucc ≫ e i.castSucc) ^ w i.castSucc).left) L) = _
  simp only [hIndividual]
  rw [prod_adjacent_eq]
  apply Finset.prod_congr rfl
  intro i _
  change (LineBundleClass.pullbackHom (Pi.π X i).left
    (LineBundleClass.pullback (e i).left L ^ (w i ^ 2))) ^ adjacentFactorMultiplicity i = _
  rw [← map_pow, ← pow_mul]
  rfl

end
end GonalityDensity

#print axioms GonalityDensity.weightedFactorClass_eq_external
