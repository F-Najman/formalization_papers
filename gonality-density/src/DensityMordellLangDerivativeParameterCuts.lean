import DensityMordellLangBoundedCuttingEquations
import DensityMordellLangProductLocalIntersection

/-! # Parameter cuts from the derivatives at a common index component -/

namespace GonalityDensity

variable {R σ : Type*} [CommRing R] [Fintype σ]

/-- The ideal cut out by the first `n` natural linear combinations of `f`. -/
def parameterCutIdeal (f : σ → R) (c : ℕ → σ → ℕ) (n : ℕ) : Ideal R :=
  Ideal.span ((fun i ↦ ∑ j, c i j • f j) '' Set.Iio n)

private lemma parameterCutIdeal_update (f : σ → R) (c : ℕ → σ → ℕ)
    (a : σ → ℕ) {m n : ℕ} (hmn : m ≤ n) :
    parameterCutIdeal f (Function.update c n a) m = parameterCutIdeal f c m := by
  apply congrArg Ideal.span
  exact Set.EqOn.image_eq (fun i hi ↦ by
    rw [Function.update_of_ne (Nat.ne_of_lt (lt_of_lt_of_le hi hmn))])

/-- At a minimal prime of a finitely generated ideal, its given generators
admit a system of parameters made from natural linear combinations. At each
cut the sum of coefficients is bounded by the number of minimal primes of
the preceding cuts. -/
theorem exists_bounded_parameter_cuts_at_minimalPrime (k : Type*) [Field k] [CharZero k]
    [Algebra k R] [IsNoetherianRing R] (f : σ → R) (p : Ideal R)
    (hp : p ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    ∃ c : ℕ → σ → ℕ,
      (∀ i < p.height.toNat, ∑ j, c i j ≤ (parameterCutIdeal f c i).minimalPrimes.ncard) ∧
      p ∈ (parameterCutIdeal f c p.height.toNat).minimalPrimes := by
  classical
  let I := Ideal.span (Set.range f)
  have : p.IsPrime := hp.isPrime
  have hfn (j : σ) : f j ∈ I := Ideal.subset_span (Set.mem_range_self j)
  have hIp : I ≤ p := hp.le
  have hstep (n : ℕ) (hn : (n : ℕ∞) ≤ p.height) :
      ∃ c : ℕ → σ → ℕ,
        (∀ i < n, ∑ j, c i j ≤ (parameterCutIdeal f c i).minimalPrimes.ncard) ∧
        ∀ (q : Ideal R), q.IsPrime → parameterCutIdeal f c n ≤ q → q ≤ p → (n : ℕ∞) ≤ q.height := by
    induction n with
    | zero => exact ⟨0, by simp, fun _ _ _ _ ↦ zero_le⟩
    | succ n ih =>
      have hn' : (n : ℕ∞) ≤ p.height := (WithTop.coe_le_coe.mpr n.le_succ).trans hn
      obtain ⟨c, hc, hdim⟩ := ih hn'
      let J := parameterCutIdeal f c n
      let S : Set (Ideal R) := {q | q ∈ J.minimalPrimes ∧ q < p}
      have hSJ : S ⊆ J.minimalPrimes := fun _ h ↦ h.1
      have hS := J.finite_minimalPrimes_of_isNoetherianRing.subset hSJ
      let := hS.fintype
      have hmiss (q : S) : ∃ j, f j ∉ q.val := by
        by_contra! h
        have hI : I ≤ q.val := Ideal.span_le.mpr (Set.range_subset_iff.mpr h)
        exact q.property.2.not_ge (hp.2 ⟨q.property.1.isPrime, hI⟩ q.property.2.le)
      obtain ⟨a, ha, _, hAvoid⟩ :=
        exists_small_cutting_equation_avoiding_ideals (k := k) I f hfn (fun q : S ↦ q.val) hmiss
      simp only [Nat.cast_smul_eq_nsmul] at hAvoid
      let c' := Function.update c n a
      have hprefix (m : ℕ) (hm : m ≤ n) : parameterCutIdeal f c' m = parameterCutIdeal f c m :=
        parameterCutIdeal_update f c a hm
      refine ⟨c', ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil | heq
        · simpa [c', Function.update_of_ne hil.ne, parameterCutIdeal_update f c a hil.le] using hc i hil
        · subst i
          rw [hprefix n le_rfl]
          change ∑ j, Function.update c n a n j ≤ J.minimalPrimes.ncard
          rw [Function.update_self]
          have hcard : Fintype.card S = S.ncard := by simp [Set.ncard]
          exact ha.trans (hcard.le.trans
            (Set.ncard_le_ncard hSJ J.finite_minimalPrimes_of_isNoetherianRing))
      · intro q hq hnew hqp
        have := hq
        rcases eq_or_lt_of_le hqp with rfl | hqp'
        · exact hn
        have hold : J ≤ q := by
          rw [show J = parameterCutIdeal f c' n from (hprefix n le_rfl).symm]
          exact (Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio n.le_succ))).trans hnew
        obtain ⟨r, hr, hrq⟩ := Ideal.exists_minimalPrimes_le hold
        have := hr.isPrime
        have hrp := hrq.trans_lt hqp'
        have hcut : (∑ j, a j • f j) ∈ q := by
          apply hnew
          apply Ideal.subset_span
          exact ⟨n, Nat.lt_succ_self n, by simp [c']⟩
        have hrq' : r < q := lt_of_le_of_ne hrq (fun heq ↦
          hAvoid ⟨r, hr, hrp⟩ (heq.symm ▸ hcut))
        simpa [Nat.cast_succ] using
          (add_le_add (hdim r hr.isPrime hr.le hrp.le) (le_refl (1 : ℕ∞))).trans
            (Ideal.height_add_one_le_of_lt_of_isPrime hrq')
  obtain ⟨c, hc, hdim⟩ := hstep p.height.toNat (ENat.natCast_toNat_le_self _)
  have hcut : parameterCutIdeal f c p.height.toNat ≤ p := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, _, rfl⟩
    exact p.sum_mem (fun j _ ↦ nsmul_mem (hIp (hfn j)) _)
  refine ⟨c, hc, ⟨⟨inferInstance, hcut⟩, ?_⟩⟩
  rintro q ⟨hq, hJq⟩ hqp
  have := hq
  have hh := hdim q hq hJq hqp
  rw [ENat.natCast_toNat_eq_self.mpr Ideal.height_ne_top_of_isPrime] at hh
  exact (eq_of_le_of_not_lt hqp (fun h ↦ (Ideal.height_strict_mono_of_isPrime h).not_ge hh)).ge

open TopologicalSpace
open scoped ENNReal

/-- On an actual common index component, a codimension-sized system of
bounded combinations of Hasse derivatives cuts a finite local intersection
whose length satisfies the block-weight multiplicity bound. Every monomial
in a cut divides a monomial of the original polynomial. -/
theorem exists_commonIndexPrime_with_bounded_derivative_cuts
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
        (∀ i < d, ∑ j, c i j ≤ (K i).minimalPrimes.ncard) ∧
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
  obtain ⟨c, hc, hcut⟩ := exists_bounded_parameter_cuts_at_minimalPrime k f z.asIdeal (heq ▸ hmin)
  refine ⟨t, z, ht, hWz, hproper, hmin, hdeep, s, c, hs, hc, ?_, hcut, ?_⟩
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

#print axioms GonalityDensity.exists_bounded_parameter_cuts_at_minimalPrime
#print axioms GonalityDensity.exists_commonIndexPrime_with_bounded_derivative_cuts
