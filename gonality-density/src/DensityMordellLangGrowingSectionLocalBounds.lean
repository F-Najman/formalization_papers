import DensityMordellLangFormalProductCoefficientBounds
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Local Taylor estimates for a polynomial section in fixed functions -/

open Finset MvPolynomial
open Finset.HasAntidiagonal

namespace GonalityDensity

variable {F σ η κ : Type*} [Field F] [Fintype κ]

/-- The factor slots of an exponent, with each variable repeated to its exponent. -/
abbrev FormalMonomialSlots (m : η →₀ ℕ) := Σ i : m.support, Fin (m i.val)

/-- The number of terms in the formal Leibniz expansion of the indicated jet. -/
noncomputable def formalMonomialJetCount (m : η →₀ ℕ) (d : σ →₀ ℕ) : ℕ := by
  classical
  exact (finsuppAntidiag (Finset.univ : Finset (FormalMonomialSlots m)) d).card

/-- Count all terms in the coefficient expansion of a polynomial section. -/
noncomputable def formalPolynomialJetCount (P : MvPolynomial η F) (d : σ →₀ ℕ) : ℕ :=
  ∑ m ∈ P.support, formalMonomialJetCount m d

/-- Total degree in one block of a monomial. -/
noncomputable def monomialBlockDegree (b : η → κ) (m : η →₀ ℕ) (i : κ) : ℕ := by
  classical
  exact ∑ j ∈ m.support.filter (fun j => b j = i), m j

private theorem prod_formalMonomialSlots {T : Type*} [CommMonoid T] (x : η → T) (m : η →₀ ℕ) :
    (∏ i : FormalMonomialSlots m, x i.1.val) = ∏ j ∈ m.support, x j ^ m j := by
  classical
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Finset.prod_attach m.support (fun j => x j ^ m j)

private theorem prod_formalMonomialSlots_scale_le (b : η → κ) (m : η →₀ ℕ)
    (M : κ → ℝ) (R : κ → ℕ) (hM : ∀ i, 1 ≤ M i)
    (hdeg : ∀ i, monomialBlockDegree b m i ≤ R i) :
    (∏ i : FormalMonomialSlots m, M (b i.1.val)) ≤ ∏ i, M i ^ R i := by
  classical
  rw [prod_formalMonomialSlots (fun j => M (b j)) m]
  rw [← Finset.prod_fiberwise m.support b (fun j => M (b j) ^ m j)]
  apply Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg (fun j _ => pow_nonneg (zero_le_one.trans (hM (b j))) _))
  intro i _
  calc
    _ = M i ^ monomialBlockDegree b m i := by
      unfold monomialBlockDegree
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    _ ≤ _ := pow_le_pow_right₀ (hM i) (hdeg i)

omit [Fintype κ] in
private theorem abv_coeff_aeval_expansion (z : η → MvPowerSeries σ F) (P : MvPolynomial η F)
    (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (aeval z P) =
      ∑ m ∈ P.support, P.coeff m *
        MvPowerSeries.coeff d (∏ i : FormalMonomialSlots m, z i.1.val) := by
  conv_lhs => rw [P.as_sum]
  simp only [map_sum, aeval_monomial, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C_mul]
  exact Finset.sum_congr rfl fun m _ => by rw [prod_formalMonomialSlots]; rfl

/-- At each place the growth in the section degrees occurs only in the
powers of the block coordinate bounds. The derivative radius has power
equal to the requested order of differentiation. -/
theorem abv_coeff_formal_polynomial_section_profile_le
    (v : AbsoluteValue F ℝ) (z : η → MvPowerSeries σ F) (P : MvPolynomial η F)
    (b : η → κ) (M : κ → ℝ) (R : κ → ℕ) (hM : ∀ i, 1 ≤ M i)
    (ρ : (σ →₀ ℕ) →+ Additive ℝ) (C : ℝ)
    (hρ : ∀ e, 0 ≤ Additive.toMul (ρ e)) (hC : 0 ≤ C)
    (hz : ∀ i e, v (MvPowerSeries.coeff e (z i)) ≤ M (b i) * Additive.toMul (ρ e))
    (hc : ∀ m ∈ P.support, v (P.coeff m) ≤ C)
    (hdeg : ∀ m ∈ P.support, ∀ i, monomialBlockDegree b m i ≤ R i)
    (d : σ →₀ ℕ) :
    v (MvPowerSeries.coeff d (aeval z P)) ≤
      (formalPolynomialJetCount P d : ℝ) * (C * ((∏ i, M i ^ R i) * Additive.toMul (ρ d))) := by
  classical
  rw [abv_coeff_aeval_expansion]
  refine (v.sum_le _ _).trans ?_
  unfold formalPolynomialJetCount
  rw [Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m hm
  rw [map_mul]
  have h := abv_coeff_formal_prod_profile_le v (Finset.univ : Finset (FormalMonomialSlots m))
    (fun i => z i.1.val) (fun i => M (b i.1.val) ) ρ (fun i _ => hz i.1.val) d
  change _ ≤ (formalMonomialJetCount m d : ℝ) * _ at h
  have hm' := prod_formalMonomialSlots_scale_le b m M R hM (hdeg m hm)
  calc
    _ ≤ C * ((formalMonomialJetCount m d : ℝ) * ((∏ i, M i ^ R i) * Additive.toMul (ρ d))) := by
      refine mul_le_mul (hc m hm) (h.trans ?_) (v.nonneg _) hC
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm' (hρ d))
        (Nat.cast_nonneg _)
    _ = _ := by ring

/-- At a finite place, the same polynomial-section estimate has no
archimedean counting term. -/
theorem abv_coeff_formal_polynomial_section_profile_le_of_isNonarchimedean
    (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) (z : η → MvPowerSeries σ F)
    (P : MvPolynomial η F) (b : η → κ) (M : κ → ℝ) (R : κ → ℕ) (hM : ∀ i, 1 ≤ M i)
    (ρ : (σ →₀ ℕ) →+ Additive ℝ) (C : ℝ)
    (hρ : ∀ e, 0 ≤ Additive.toMul (ρ e)) (hC : 0 ≤ C)
    (hz : ∀ i e, v (MvPowerSeries.coeff e (z i)) ≤ M (b i) * Additive.toMul (ρ e))
    (hc : ∀ m ∈ P.support, v (P.coeff m) ≤ C)
    (hdeg : ∀ m ∈ P.support, ∀ i, monomialBlockDegree b m i ≤ R i)
    (d : σ →₀ ℕ) :
    v (MvPowerSeries.coeff d (aeval z P)) ≤ C * ((∏ i, M i ^ R i) * Additive.toMul (ρ d)) := by
  classical
  rw [abv_coeff_aeval_expansion]
  have hM₀ i := zero_le_one.trans (hM i)
  refine abv_nonarchimedean_sum_le_const v hv _ _
    (mul_nonneg hC (mul_nonneg (Finset.prod_nonneg (fun j _ => pow_nonneg (hM₀ j) _))
      (hρ d))) ?_
  intro m hm
  rw [map_mul]
  have h := abv_coeff_formal_prod_profile_le_of_isNonarchimedean v hv
    (Finset.univ : Finset (FormalMonomialSlots m)) (fun i => z i.1.val)
    (fun i => M (b i.1.val) ) ρ (fun i _ => hM₀ _) hρ (fun i _ => hz i.1.val) d
  refine mul_le_mul (hc m hm) (h.trans ?_) (v.nonneg _) hC
  exact mul_le_mul_of_nonneg_right (prod_formalMonomialSlots_scale_le b m M R hM (hdeg m hm))
    (hρ d)

/-- At each place the growth in the section degrees occurs only in the
powers of the block coordinate bounds. The derivative radius has power
equal to the requested order of differentiation. -/
theorem abv_coeff_formal_polynomial_section_le
    (v : AbsoluteValue F ℝ) (z : η → MvPowerSeries σ F) (P : MvPolynomial η F)
    (b : η → κ) (M : κ → ℝ) (R : κ → ℕ) (hM : ∀ i, 1 ≤ M i)
    (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hz : ∀ i e, v (MvPowerSeries.coeff e (z i)) ≤ M (b i) * B ^ e.degree)
    (hc : ∀ m ∈ P.support, v (P.coeff m) ≤ C)
    (hdeg : ∀ m ∈ P.support, ∀ i, monomialBlockDegree b m i ≤ R i)
    (d : σ →₀ ℕ) :
    v (MvPowerSeries.coeff d (aeval z P)) ≤
      (formalPolynomialJetCount P d : ℝ) * (C * ((∏ i, M i ^ R i) * B ^ d.degree)) := by
  exact abv_coeff_formal_polynomial_section_profile_le v z P b M R hM
    (formalTotalDegreeRadius B) C (fun e => pow_nonneg hB e.degree) hC hz hc hdeg d

/-- At a finite place, the same polynomial-section estimate has no
archimedean counting term. -/
theorem abv_coeff_formal_polynomial_section_le_of_isNonarchimedean
    (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) (z : η → MvPowerSeries σ F)
    (P : MvPolynomial η F) (b : η → κ) (M : κ → ℝ) (R : κ → ℕ) (hM : ∀ i, 1 ≤ M i)
    (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hz : ∀ i e, v (MvPowerSeries.coeff e (z i)) ≤ M (b i) * B ^ e.degree)
    (hc : ∀ m ∈ P.support, v (P.coeff m) ≤ C)
    (hdeg : ∀ m ∈ P.support, ∀ i, monomialBlockDegree b m i ≤ R i)
    (d : σ →₀ ℕ) :
    v (MvPowerSeries.coeff d (aeval z P)) ≤ C * ((∏ i, M i ^ R i) * B ^ d.degree) := by
  exact abv_coeff_formal_polynomial_section_profile_le_of_isNonarchimedean
    v hv z P b M R hM (formalTotalDegreeRadius B) C (fun e => pow_nonneg hB e.degree)
    hC hz hc hdeg d

end GonalityDensity

#print axioms GonalityDensity.abv_coeff_formal_polynomial_section_le
#print axioms GonalityDensity.abv_coeff_formal_polynomial_section_le_of_isNonarchimedean
