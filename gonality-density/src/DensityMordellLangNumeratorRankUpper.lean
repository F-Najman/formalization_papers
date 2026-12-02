import DensityMordellLangCartierDegreeWitness
import DensityMordellLangWeightedAuxiliaryFrame
import DensityMordellLangPolynomialGrowth

/-! # A uniform bound on the number of independent auxiliary numerator columns -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry Finset

namespace GonalityDensity

universe u

variable {k : Type u} [Field k] [Infinite k] {n : ℕ}

local notation "S" => Spec (CommRingCat.of k)

/-- Euler degree budgets on the factors control the actual numerator
section rank. The leading constant and the threshold are uniform in the
positive weights; the threshold may depend on the embedded factors. -/
theorem exists_weighted_external_numerator_rank_upper
    (X : Fin (n+1) → Over S) (L : ∀ i, LineBundleClass (X i).left)
    (d : Fin (n+1) → ℕ) (β : Fin (n+1) → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (hn : 0 < n) (hDim : ∀ i, topologicalKrullDim (X i).left ≤ (d i : WithBot ℕ∞))
    (hA : ∀ i, (L i).IsAmple) (hG : ∀ i, globallyGeneratedClass (L i))
    (hCap : ∀ i, HasFactorEulerDegreeBound (X i) (L i) (d i) (β i)) :
    ∃ s₀ : ℕ, ∀ (s t : ℕ), s₀ ≤ s → t ≤ s → ∀ w : Fin (n+1) → ℕ, (∀ i, 0 < w i) →
      (overLineBundleSectionFinrank (∏ᶜ X)
        (∏ i, LineBundleClass.pullback (Pi.π X i).left (L i ^ weightedAuxiliaryMultidegree w s t i)) : ℝ) ≤
          ((4:ℝ)^(∑ i, d i) * ∏ i, (β i + 1)) * (∏ i, (w i:ℝ)^(2*d i)) * (s:ℝ)^(∑ i, d i) := by
  classical
  have H (i) := exists_factorSectionPolynomial_of_eulerDegreeBound (X i) (L i) (d i) (β i)
    (hDim i) (hA i) (hG i) (hCap i)
  choose P hP using fun i ↦ (H i).2
  choose z hz using fun i ↦ (hP i).2.2
  choose u hu using fun i ↦ eventually_abs_eval_sub_coeff_pow_le (P i) (d i) (hP i).1 1 zero_lt_one
  refine ⟨∑ i, max (z i) (u i),?_⟩
  intro s t hs ht w hw
  let m := weightedAuxiliaryMultidegree w s t
  have hsm (i) : s ≤ m i := by
    have := Nat.mul_pos (pow_pos (hw i) 2) (adjacentFactorMultiplicity_pos hn i)
    exact (show s ≤ 2*s-t by omega).trans (Nat.le_mul_of_pos_right _ this)
  have htop (i) : max (z i) (u i) ≤ m i :=
    (single_le_sum (f := fun i ↦ max (z i) (u i)) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans
      (hs.trans (hsm i))
  have hbd (i) : m i ≤ 4*s*(w i)^2 := by
    calc m i ≤ (2*s) * (w i^2 * 2) :=
          Nat.mul_le_mul (Nat.sub_le _ _) (Nat.mul_le_mul_left _ (adjacentFactorMultiplicity_le_two i))
         _ = _ := by ring
  have hf (i) : (overLineBundleSectionFinrank (X i) (L i^m i) : ℝ) ≤
      ((β i+1)*((4:ℝ)^d i)) * ((w i:ℝ)^(2*d i)) * (s:ℝ)^d i := by
    rw [hz i _ ((le_max_left _ _).trans (htop i))]
    have h₁ := (abs_le.mp (hu i (m i) (by exact_mod_cast (le_max_right _ _).trans (htop i)))).2
    have h₂ := mul_le_mul_of_nonneg_right (hP i).2.1 (pow_nonneg (Nat.cast_nonneg (m i)) (d i))
    calc (P i).eval (m i : ℝ) ≤ (β i+1)*(m i:ℝ)^(d i) := by linarith
         _ ≤ (β i+1)*(4*s*(w i:ℝ)^2)^(d i) := by
           apply mul_le_mul_of_nonneg_left _ (by have := hβ i; positivity)
           exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hbd i) _
         _ = _ := by rw [pow_mul]; simp only [mul_pow]; ring
  rw [overLineBundleSectionFinrank_external_prod X (fun i ↦ (H i).1),Nat.cast_prod]
  apply (prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) (fun i _ ↦ hf i)).trans_eq
  simp only [prod_mul_distrib,prod_pow_eq_pow_sum]
  ring

/-- On the same ray the determinant exponent for Siegel's lemma is
controlled solely by the dimension, frame count and degree budgets. -/
theorem numerator_rank_le_auxiliary_rank_mul {u r D ν : ℕ} {β W : ℝ}
    (hUpper : (u:ℝ) ≤ ν*(4^D*β)*W)
    (hLower : W/(8*(D.factorial:ℝ)) ≤ r) (hβ : 0 ≤ β) :
    (u:ℝ) ≤ (ν * 4^D * β * (8*(D.factorial:ℝ))) * r := by
  have hD : 0 < 8*(D.factorial:ℝ) := by positivity
  have hW := (div_le_iff₀ hD).mp hLower
  calc (u:ℝ) ≤ ν*(4^D*β)*W := hUpper
       _ ≤ ν*(4^D*β)*(r*(8*(D.factorial:ℝ))) := mul_le_mul_of_nonneg_left hW (by positivity)
       _ = _ := by ring

end GonalityDensity

#print axioms GonalityDensity.exists_weighted_external_numerator_rank_upper
#print axioms GonalityDensity.numerator_rank_le_auxiliary_rank_mul
