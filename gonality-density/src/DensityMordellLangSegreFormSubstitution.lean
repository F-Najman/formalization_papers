import DensityMordellLangQuarticIteration
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-! # Substitution of two polynomial maps into a Segre form -/

namespace GonalityDensity

open MvPolynomial Finset

variable {k α β σ τ : Type*} [Field k]

/-- Pull a Segre form back along separate polynomial maps on its two factors. -/
noncomputable def segreFormSubstitution (P : MvPolynomial (α × β) k)
    (L : α → MvPolynomial σ k) (R : β → MvPolynomial τ k) : MvPolynomial (σ ⊕ τ) k :=
  aeval (fun p : α × β ↦ rename Sum.inl (L p.1) * rename Sum.inr (R p.2)) P

theorem aeval_segreFormSubstitution (P : MvPolynomial (α × β) k)
    (L : α → MvPolynomial σ k) (R : β → MvPolynomial τ k) (x : σ → k) (y : τ → k) :
    aeval (Sum.elim x y) (segreFormSubstitution P L R) =
      aeval (fun p : α × β ↦ aeval x (L p.1) * aeval y (R p.2)) P := by
  unfold segreFormSubstitution
  rw [← AlgHom.comp_apply]
  congr 1
  ext p
  simp [eval_rename, Function.comp_def]

private theorem isWeightedHomogeneous_const_of_homogeneous {P : MvPolynomial σ k} {q : ℕ}
    (h : P.IsHomogeneous q) (e : ℕ) : P.IsWeightedHomogeneous (fun _ ↦ e) (q*e) := by
  classical
  intro a ha
  rw [h.degree_eq_sum_deg_support (mem_support_iff.mpr ha)]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]

private theorem isWeightedHomogeneous_rename_const {P : MvPolynomial σ k} {q : ℕ}
    (h : P.IsHomogeneous q) (f : σ → τ) (w : τ → ℕ) (e : ℕ) (hw : ∀ i, w (f i) = e) :
    (rename f P).IsWeightedHomogeneous w (q*e) := by
  have he : aeval (fun i ↦ (X (f i) : MvPolynomial τ k)) P = rename f P := by
    change aeval ((X : τ → MvPolynomial τ k) ∘ f) P = rename f P
    rw [← aeval_rename, aeval_X_left_apply]
  rw [← he]
  exact (isWeightedHomogeneous_const_of_homogeneous h e).aeval
    (fun i ↦ hw i ▸ isWeightedHomogeneous_X (R := k) w (f i))

/-- The two partial degrees multiply separately, including when a pulled-back
form vanishes identically. -/
theorem segreFormSubstitution_bidegree {P : MvPolynomial (α × β) k} {q l r : ℕ}
    (hP : P.IsHomogeneous q) {L : α → MvPolynomial σ k} {R : β → MvPolynomial τ k}
    (hL : ∀ i, (L i).IsHomogeneous l) (hR : ∀ i, (R i).IsHomogeneous r) :
    (segreFormSubstitution P L R).IsWeightedHomogeneous (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) (q*l) ∧
    (segreFormSubstitution P L R).IsWeightedHomogeneous (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (q*r) := by
  constructor
  · apply (isWeightedHomogeneous_const_of_homogeneous hP l).aeval
    intro p
    let w : σ ⊕ τ → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    simpa using (isWeightedHomogeneous_rename_const (hL p.1) Sum.inl w 1 (fun _ ↦ rfl)).mul
      (isWeightedHomogeneous_rename_const (hR p.2) Sum.inr w 0 (fun _ ↦ rfl))
  · apply (isWeightedHomogeneous_const_of_homogeneous hP r).aeval
    intro p
    let w : σ ⊕ τ → ℕ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
    simpa using (isWeightedHomogeneous_rename_const (hL p.1) Sum.inl w 0 (fun _ ↦ rfl)).mul
      (isWeightedHomogeneous_rename_const (hR p.2) Sum.inr w 1 (fun _ ↦ rfl))

theorem polynomialLength_rename_injective (v : AbsoluteValue k ℝ)
    (f : σ → τ) (hf : Function.Injective f) (P : MvPolynomial σ k) :
    polynomialLength v (rename f P) = polynomialLength v P := by
  classical
  simp only [polynomialLength,support_rename_of_injective hf,
    Finset.sum_image (Finsupp.mapDomain_injective hf).injOn,coeff_rename_mapDomain f hf]

private theorem abv_coeff_rename_le (v : AbsoluteValue k ℝ) (f : σ → τ) (hf : Function.Injective f)
    (P : MvPolynomial σ k) {B : ℝ} (hB : 0 ≤ B) (h : ∀ a, v (P.coeff a) ≤ B) (a : τ →₀ ℕ) :
    v ((rename f P).coeff a) ≤ B := by
  by_cases hn : (rename f P).coeff a = 0
  · simpa [hn] using hB
  obtain ⟨b,rfl,_⟩ := coeff_rename_ne_zero f P a hn
  rw [coeff_rename_mapDomain f hf]
  exact h b

/-- An archimedean length bound for the full substituted polynomial. -/
theorem polynomialLength_segreFormSubstitution_le [Fintype α] [Fintype β]
    (v : AbsoluteValue k ℝ) {P : MvPolynomial (α × β) k} {q : ℕ} (hP : P.IsHomogeneous q)
    {L : α → MvPolynomial σ k} {R : β → MvPolynomial τ k} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : ∀ i, polynomialLength v (L i) ≤ A)
    (hR : ∀ i, polynomialLength v (R i) ≤ B) :
    polynomialLength v (segreFormSubstitution P L R) ≤ polynomialLength v P * (A*B)^q := by
  apply polynomialLength_substitute_le v hP _ (A*B) (mul_nonneg hA hB)
  intro p
  apply (polynomialLength_mul_le _ _ _).trans
  rw [polynomialLength_rename_injective _ _ Sum.inl_injective,
    polynomialLength_rename_injective _ _ Sum.inr_injective]
  exact mul_le_mul (hL _) (hR _) (polynomialLength_nonneg _ _) hA

/-- At a nonarchimedean place all coefficients obey the Gauss bound. -/
theorem abv_coeff_segreFormSubstitution_le [Fintype α] [Fintype β]
    (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    {P : MvPolynomial (α × β) k} {q : ℕ} (hP : P.IsHomogeneous q)
    {L : α → MvPolynomial σ k} {R : β → MvPolynomial τ k} {U A B : ℝ}
    (hU : 0 ≤ U) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : ∀ a, v (P.coeff a) ≤ U) (hL : ∀ i a, v ((L i).coeff a) ≤ A)
    (hR : ∀ i a, v ((R i).coeff a) ≤ B) (a : (σ ⊕ τ) →₀ ℕ) :
    v ((segreFormSubstitution P L R).coeff a) ≤ U*(A*B)^q := by
  apply coeff_substitute_le_nonarch v hv hP _ U (A*B) hU (mul_nonneg hA hB) hp _ a
  intro p t
  exact MvPolynomial.abv_coeff_mul_le_of_isNonarchimedean _ _ hv
    (abv_coeff_rename_le v _ Sum.inl_injective _ hA (hL p.1))
    (abv_coeff_rename_le v _ Sum.inr_injective _ hB (hR p.2)) t

end GonalityDensity

#print axioms GonalityDensity.segreFormSubstitution_bidegree
#print axioms GonalityDensity.abv_coeff_segreFormSubstitution_le
