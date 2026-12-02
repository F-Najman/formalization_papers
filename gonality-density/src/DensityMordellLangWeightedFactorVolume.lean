import DensityMordellLangWeightedFactorExternal
import DensityMordellLangExternalSectionVolume

/-!
# Leading coefficient of Rémond's external weighted line

The actual weighted line has its section polynomial determined by
the individual factor polynomials. The bound on the adjacency
multiplicities gives the uniform upper leading coefficient.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Finset
open scoped MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] {J : AbelianVariety k} {n : ℕ}

local notation "B" => Spec (CommRingCat.of k)
local notation "G" => J.toOver

/-- The leading coefficient of the actual weighted factor bundle is the
product of the individual coefficients with the square and edge weights. -/
theorem coeff_weightedFactor_sectionPolynomial {X : Fin (n + 1) → Over B}
    (hX : ∀ i, letI : (X i).left.Over B := ⟨(X i).hom⟩; (X i).left.IsProjectiveOver k)
    (hn : 0 < n) (e : ∀ i, X i ⟶ G) (w : Fin (n + 1) → ℕ) (hw : ∀ i, 0 < w i)
    (L : LineBundleClass J.toScheme) (hSym : LineBundleClass.pullback (ι[G]).left L = L)
    (hCube : CubicalLineBundleClass J L)
    (P : Fin (n + 1) → Polynomial ℝ) (Q : Polynomial ℝ) (d : Fin (n + 1) → ℕ)
    (hdeg : ∀ i, (P i).natDegree ≤ d i)
    (hP : ∀ i, ∃ n₀ : ℕ, ∀ m ≥ n₀, (overLineBundleSectionFinrank (X i)
      ((LineBundleClass.pullback (e i).left L) ^ m) : ℝ) = (P i).eval (m : ℝ))
    (hQ : ∃ n₀ : ℕ, ∀ m ≥ n₀, (overLineBundleSectionFinrank (∏ᶜ X)
      ((weightedFactorClass e w L) ^ m) : ℝ) = Q.eval (m : ℝ)) :
    Q.coeff (∑ i, d i) = ∏ i, ((w i ^ 2 * adjacentFactorMultiplicity i : ℕ) : ℝ) ^ d i *
      (P i).coeff (d i) := by
  rw [weightedFactorClass_eq_external e w L hSym hCube] at hQ
  exact coeff_sectionPolynomial_external_prod X hX (fun i => LineBundleClass.pullback (e i).left L)
    (fun i => w i ^ 2 * adjacentFactorMultiplicity i)
    (fun i => Nat.mul_pos (pow_pos (hw i) _) (adjacentFactorMultiplicity_pos hn i))
    P Q d hdeg hP hQ

/-- The numerical estimate used for the external weighted leading
coefficient. Its constants depend on the separate factors and dimensions. -/
theorem weightedFactor_coefficientProduct_le (w d : Fin (n + 1) → ℕ)
    (a b : Fin (n + 1) → ℝ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) :
    (∏ i, ((w i ^ 2 * adjacentFactorMultiplicity i : ℕ) : ℝ) ^ d i * a i) ≤
      2 ^ (∑ i, d i) * (∏ i, b i) * ∏ i, (w i : ℝ) ^ (2 * d i) := by
  have hTerm (i : Fin (n + 1)) :
      ((w i ^ 2 * adjacentFactorMultiplicity i : ℕ) : ℝ) ^ d i * a i ≤
        ((2 : ℝ) ^ d i * b i) * (w i : ℝ) ^ (2 * d i) := by
    have hw : 0 ≤ (w i : ℝ) ^ (2 * d i) := pow_nonneg (Nat.cast_nonneg _) _
    have hη (i : Fin (n + 1)) : (adjacentFactorMultiplicity i : ℝ) ≤ 2 := by
      exact_mod_cast adjacentFactorMultiplicity_le_two i
    have h : ((adjacentFactorMultiplicity i : ℕ) : ℝ) ^ d i ≤ (2 : ℝ) ^ d i :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hη i) _
    rw [Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul]
    calc
      _ = ((adjacentFactorMultiplicity i : ℝ) ^ d i * a i) * (w i : ℝ) ^ (2 * d i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h (hab i) (ha i) (by positivity)) hw
  have h := prod_le_prod₀ (s := Finset.univ) (fun i _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (ha i))
    (fun i _ => hTerm i)
  calc
    _ ≤ ∏ i, (((2 : ℝ) ^ d i * b i) * (w i : ℝ) ^ (2 * d i)) := h
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_pow_eq_pow_sum]

end
end GonalityDensity

#print axioms GonalityDensity.coeff_weightedFactor_sectionPolynomial
#print axioms GonalityDensity.weightedFactor_coefficientProduct_le
