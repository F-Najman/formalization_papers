import DensityMordellLangDegreeParameterCuts

/-! # Derivative cuts with a coefficient bound intrinsic to the input -/

namespace GonalityDensity

open TopologicalSpace
open scoped ENNReal

/-- On an actual common index component, a codimension-sized system of
bounded combinations of Hasse derivatives cuts a finite local intersection
whose length satisfies the block-weight multiplicity bound. Every monomial
in a cut divides a monomial of the original polynomial. -/
theorem exists_commonIndexPrime_with_degree_bounded_derivative_cuts
    {k τ : Type*} [Field k] [CharZero k] [Finite τ] {m : ℕ}
    (b : τ → Fin m) (w : Fin m → ℕ) (hw : ∀ j, 0 < w j)
    (θ : ℝ) (hθ : 0 < θ) {P : MvPolynomial τ k} (hP : P ≠ 0)
    (W : IrreducibleCloseds (PrimeSpectrum (MvPolynomial τ k)))
    (hW : (W : Set (PrimeSpectrum (MvPolynomial τ k))) ⊆
      weightedIndexLocus (w ∘ b) (((Nat.card τ + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal θ) P) :
    ∃ (t : ℝ≥0∞) (z : PrimeSpectrum (MvPolynomial τ k)),
      0 < t ∧ (W : Set (PrimeSpectrum (MvPolynomial τ k))) ⊆ closure {z} ∧
      closure ({z} : Set (PrimeSpectrum (MvPolynomial τ k))) ≠ Set.univ ∧
      z.asIdeal ∈ (weightedIndexIdeal (w ∘ b) t P).minimalPrimes ∧
      z.asIdeal ∈ (weightedIndexIdeal (w ∘ b) (t + ENNReal.ofReal θ) P).minimalPrimes ∧
      ∃ (s : Finset (MvPolynomial τ k)) (c : ℕ → s → ℕ),
        (s : Set _) ⊆ weightedDerivativeSet (w ∘ b) t P ∧
        let d := z.asIdeal.height.toNat
        let K := parameterCutIdeal (fun j : s ↦ j.val) c
        let A := Localization.AtPrime z.asIdeal
        let J := (K d).map (algebraMap (MvPolynomial τ k) A)
        (∀ i < d, ∑ j, c i j ≤ degreeComponentBudget (Nat.card τ) P.totalDegree) ∧
        (∀ (i : Fin d) e, e ∈ (∑ j : s, c i.val j • j.val).support → ∃ u ∈ P.support, e ≤ u) ∧
        z.asIdeal ∈ (K d).minimalPrimes ∧ Module.length A (A ⧸ J) ≠ ⊤ ∧
        θ ^ d * (∏ j : Fin m, (w j : ℝ) ^
          ((coordinateContraction z.asIdeal (coordinateBlockPrefix b ((j : ℕ) + 1))).height.toNat -
            (coordinateContraction z.asIdeal (coordinateBlockPrefix b (j : ℕ))).height.toNat)) ≤
          ((Module.length A (A ⧸ J)).toNat : ℝ) := by
  classical
  obtain ⟨t, z, ht, hWz, hproper, hmin, hdeep, hlength⟩ :=
    exists_commonIndexPrime_with_localIntersectionLength b w hw θ hθ hP W hW
  let R := MvPolynomial τ k
  let D := weightedIndexIdeal (w ∘ b) t P
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := R) (weightedDerivativeSet (w ∘ b) t P)).mp (IsNoetherian.noetherian D)
  let f (j : s) : R := j.val
  have heq : D = Ideal.span (Set.range f) := by
    have hrange : Set.range f = (s : Set R) := by
      ext x
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    rw [hrange]
    exact hspan
  let : Fintype τ := Fintype.ofFinite τ
  have hdeg (j : s) : (f j).totalDegree ≤ P.totalDegree := by
    obtain ⟨a, _, hj⟩ := hs j.property
    change j.val.totalDegree ≤ P.totalDegree
    rw [hj]
    apply Finset.sup_le
    intro e he
    have hz := MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.hasseDeriv_coeff] at hz
    have hP' : e+a ∈ P.support := MvPolynomial.mem_support_iff.mpr (fun h ↦ hz (by simp [h]))
    have hle : e.degree ≤ (e+a).degree := by rw [map_add]; exact Nat.le_add_right _ _
    exact hle.trans (MvPolynomial.le_totalDegree hP')
  obtain ⟨c, hc, hcut⟩ := exists_degree_bounded_parameter_cuts_at_minimalPrime f z.asIdeal
    (heq ▸ hmin) P.totalDegree hdeg
  have hc' : ∀ i < z.asIdeal.height.toNat, ∑ j, c i j ≤ degreeComponentBudget (Nat.card τ) P.totalDegree := by
    simpa only [← (show Fintype.card τ = Nat.card τ from Fintype.card_eq_nat_card)] using hc
  refine ⟨t, z, ht, hWz, hproper, hmin, hdeep, s, c, hs, hc', ?_, hcut, ?_⟩
  · intro i e he
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    obtain ⟨a, _, hja⟩ := hs j.property
    change c i.val j • j.val.coeff e ≠ 0 at hj
    rw [hja, MvPolynomial.hasseDeriv_coeff] at hj
    refine ⟨e + a, MvPolynomial.mem_support_iff.mpr (fun hz ↦ hj ?_), le_self_add⟩
    simp [hz]
  let d := z.asIdeal.height.toNat
  let A := Localization.AtPrime z.asIdeal
  let J := (parameterCutIdeal f c d).map (algebraMap R A)
  have hrad : J.radical = IsLocalRing.maximalIdeal A := by
    dsimp only [J]
    rw [IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes A _ _ hcut,
      IsLocalization.AtPrime.map_eq_maximalIdeal]
  have hfinite : Module.length A (A ⧸ J) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (Ideal.isFiniteLength_quotient_of_isMaximal_radical _
      (hrad ▸ IsLocalRing.maximalIdeal.isMaximal A))
  refine ⟨hfinite, ?_⟩
  let g (i : Fin d) : R := ∑ j, c i.val j • f j
  have hJ : J = Ideal.span (Set.range ((algebraMap R A) ∘ g)) := by
    dsimp only [J]
    rw [parameterCutIdeal, Ideal.map_span, Set.range_comp]
    apply congrArg (fun u : Set R ↦ Ideal.span (algebraMap R A '' u))
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.isLt, rfl⟩
  have hg (i : Fin d) : g i ∈ D := by
    exact D.sum_mem (fun j _ ↦ nsmul_mem (Ideal.subset_span (hs j.property)) _)
  change _ ≤ ((Module.length A (A ⧸ J)).toNat : ℝ)
  rw [hJ] at hfinite ⊢
  exact hlength g hg hfinite

end GonalityDensity

#print axioms GonalityDensity.exists_commonIndexPrime_with_degree_bounded_derivative_cuts
