import DensityMordellLangFiniteProductSections
import DensityMordellLangProductPolynomial

/-!
# Leading section coefficient of an external product

The actual external tensor powers have multiplicative section counts.
Their leading coefficient is therefore the product of the scaled
leading coefficients of the factor section polynomials.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] {n : ℕ}

local notation "B" => Spec (CommRingCat.of k)

/-- The section polynomial of an external weighted line is the product
of the scaled section polynomials of its actual factors. -/
theorem sectionPolynomial_external_prod (X : Fin n → Over B)
    (hX : ∀ i, letI : (X i).left.Over B := ⟨(X i).hom⟩; (X i).left.IsProjectiveOver k)
    (a : ∀ i, LineBundleClass (X i).left) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (P : Fin n → Polynomial ℝ) (Q : Polynomial ℝ)
    (hP : ∀ i, ∃ n₀ : ℕ, ∀ m ≥ n₀,
      (overLineBundleSectionFinrank (X i) (a i ^ m) : ℝ) = (P i).eval (m : ℝ))
    (hQ : ∃ n₀ : ℕ, ∀ m ≥ n₀,
      (overLineBundleSectionFinrank (∏ᶜ X)
        ((∏ i, LineBundleClass.pullback (Pi.π X i).left (a i ^ w i)) ^ m) : ℝ) = Q.eval (m : ℝ)) :
    Q = ∏ i, scaledArgumentPolynomial (P i) (w i : ℝ) := by
  classical
  choose t ht using hP
  obtain ⟨n₀, hN⟩ := hQ
  let T := max n₀ (∑ i, t i)
  apply polynomial_eq_of_eventually_eval_nat_eq _ _ T
  intro m hm
  have hNm : n₀ ≤ m := (le_max_left _ _).trans hm
  have hTm (i : Fin n) : t i ≤ w i * m := by
    refine (Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ?_
    exact ((le_max_right _ _).trans hm).trans (Nat.le_mul_of_pos_left _ (hw i))
  have hPow :
      ((∏ i, LineBundleClass.pullback (Pi.π X i).left (a i ^ w i)) ^ m) =
         ∏ i, LineBundleClass.pullback (Pi.π X i).left (a i ^ (w i * m)) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_mul]
    exact ((LineBundleClass.pullbackHom (Pi.π X i).left).map_pow _ _).symm
  rw [← hN m hNm, hPow, overLineBundleSectionFinrank_external_prod X hX, Nat.cast_prod]
  change _ = Polynomial.evalRingHom (m : ℝ) (∏ i, scaledArgumentPolynomial (P i) (w i : ℝ))
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  change _ = (scaledArgumentPolynomial (P i) (w i : ℝ)).eval (m : ℝ)
  rw [eval_scaledArgumentPolynomial, ← Nat.cast_mul]
  exact ht i _ (hTm i)

/-- The exact top coefficient on the actual product, at the sum of the
factor dimensions. -/
theorem coeff_sectionPolynomial_external_prod (X : Fin n → Over B)
    (hX : ∀ i, letI : (X i).left.Over B := ⟨(X i).hom⟩; (X i).left.IsProjectiveOver k)
    (a : ∀ i, LineBundleClass (X i).left) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (P : Fin n → Polynomial ℝ) (Q : Polynomial ℝ) (d : Fin n → ℕ)
    (hdeg : ∀ i, (P i).natDegree ≤ d i)
    (hP : ∀ i, ∃ n₀ : ℕ, ∀ m ≥ n₀,
      (overLineBundleSectionFinrank (X i) (a i ^ m) : ℝ) = (P i).eval (m : ℝ))
    (hQ : ∃ n₀ : ℕ, ∀ m ≥ n₀,
      (overLineBundleSectionFinrank (∏ᶜ X)
        ((∏ i, LineBundleClass.pullback (Pi.π X i).left (a i ^ w i)) ^ m) : ℝ) = Q.eval (m : ℝ)) :
    Q.coeff (∑ i, d i) = ∏ i, (w i : ℝ) ^ d i * (P i).coeff (d i) := by
  rw [sectionPolynomial_external_prod X hX a w hw P Q hP hQ]
  exact coeff_prod_scaledArgumentPolynomial Finset.univ P (fun i => (w i : ℝ)) d fun i _ => hdeg i

end
end GonalityDensity

#print axioms GonalityDensity.sectionPolynomial_external_prod
#print axioms GonalityDensity.coeff_sectionPolynomial_external_prod
