import DensityMordellLangExpectedHeightComponentCount
import DensityMordellLangDerivativeParameterCuts
import Mathlib.Data.Nat.Choose.Bounds

/-! # Intrinsic coefficient budgets for the local derivative cuts -/

namespace GonalityDensity

open MvPolynomial Finset

/-- An upper bound for the number of components the cutting procedure
needs to avoid. Its logarithm grows logarithmically in the input degree. -/
def degreeComponentBudget (n D : ℕ) : ℕ :=
  (n+1)^n * (((n+1)^2)*(D+1))^(n*n)

private theorem expectedHeight_numeric_budget (n s D : ℕ) (hs : s ≤ n) :
    let N := s * (s * D - 1)
    n ^ (s+(n-s)) * ((s+N).choose N)^s ≤ degreeComponentBudget n D := by
  intro N
  have hBase : 1 ≤ (n+1)^2*(D+1) := Nat.succ_le_of_lt (by positivity)
  have hND : s + N ≤ (n+1)^2*(D+1) := by
    have h₀ : n*n ≤ (n+1)^2 := by rw [pow_two]; exact Nat.mul_le_mul n.le_succ n.le_succ
    have h₁ : n ≤ (n+1)^2 := by
      rw [pow_two]
      exact n.le_succ.trans (by simp)
    calc
      _ ≤ n + n*(n*D) := Nat.add_le_add hs (Nat.mul_le_mul hs
        ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right D hs)))
      _ = n + (n*n)*D := by rw [Nat.mul_assoc]
      _ ≤ (n+1)^2 + (n+1)^2*D := Nat.add_le_add h₁ (Nat.mul_le_mul_right _ h₀)
      _ = _ := by rw [Nat.mul_add, Nat.mul_one, add_comm]
  unfold degreeComponentBudget
  rw [Nat.add_sub_of_le hs]
  apply Nat.mul_le_mul (Nat.pow_le_pow_left n.le_succ _)
  rw [← Nat.choose_symm_add (a := s)]
  calc
    _ ≤ ((s+N)^s)^s := Nat.pow_le_pow_left (Nat.choose_le_pow _ _) _
    _ ≤ (((n+1)^2 * (D+1))^s)^s :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left hND _) _
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hBase (Nat.mul_le_mul hs hs)

variable {R σ : Type*} [CommRing R] [Fintype σ]

private lemma degreeParameterCutIdeal_update (f : σ → R) (c : ℕ → σ → ℕ)
    (a : σ → ℕ) {m n : ℕ} (hmn : m ≤ n) :
    parameterCutIdeal f (Function.update c n a) m = parameterCutIdeal f c m := by
  apply congrArg Ideal.span
  exact Set.EqOn.image_eq (fun i hi ↦ by
    rw [Function.update_of_ne (Nat.ne_of_lt (lt_of_lt_of_le hi hmn))])

/-- The selected local parameter cuts have a coefficient bound intrinsic
to the ambient dimension and the degrees of the given generators. -/
theorem exists_degree_bounded_parameter_cuts_at_minimalPrime
    {k τ : Type*} [Field k] [CharZero k] [Fintype τ]
    (f : σ → MvPolynomial τ k) (p : Ideal (MvPolynomial τ k))
    (hp : p ∈ (Ideal.span (Set.range f)).minimalPrimes)
    (D : ℕ) (hD : ∀ j, (f j).totalDegree ≤ D) :
    ∃ c : ℕ → σ → ℕ,
      (∀ i < p.height.toNat, ∑ j, c i j ≤ degreeComponentBudget (Fintype.card τ) D) ∧
      p ∈ (parameterCutIdeal f c p.height.toNat).minimalPrimes := by
  classical
  let R := MvPolynomial τ k
  let I := Ideal.span (Set.range f)
  have : p.IsPrime := hp.isPrime
  have hfn (j : σ) : f j ∈ I := Ideal.subset_span (Set.mem_range_self j)
  have hIp : I ≤ p := hp.le
  have hstep (n : ℕ) (hn : (n : ℕ∞) ≤ p.height) :
      ∃ c : ℕ → σ → ℕ,
        (∀ i < n, ∑ j, c i j ≤ degreeComponentBudget (Fintype.card τ) D) ∧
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
        degreeParameterCutIdeal_update f c a hm
      refine ⟨c', ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil | heq
        · simpa [c', Function.update_of_ne hil.ne, degreeParameterCutIdeal_update f c a hil.le] using hc i hil
        · subst i
          change ∑ j, Function.update c n a n j ≤ degreeComponentBudget (Fintype.card τ) D
          rw [Function.update_self]
          let g (i : Fin n) : R := ∑ j, c i.val j • f j
          have hJ : J = Ideal.span (Set.range g) := by
            apply congrArg Ideal.span
            ext z
            exact ⟨fun ⟨i,hi,h⟩ ↦ ⟨⟨i,hi⟩,h⟩, fun ⟨i,h⟩ ↦ ⟨i.val,i.isLt,h⟩⟩
          have hG (i : Fin n) : (g i).totalDegree ≤ D := by
            apply MvPolynomial.totalDegree_finsetSum_le
            intro j _
            exact (MvPolynomial.totalDegree_smul_le _ _).trans (hD j)
          have hsub : S ⊆ {q | q ∈ J.minimalPrimes ∧ q.height = n} := by
            intro q hq
            refine ⟨hq.1, le_antisymm ?_ (hdim q hq.1.isPrime hq.1.le hq.2.le)⟩
            have heq : J = Ideal.span (↑(Finset.univ.image g) : Set R) := by
              rw [hJ, Finset.coe_image, Finset.coe_univ, Set.image_univ]
            have h₀ := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (heq ▸ hq.1)
            have h₁ : (Finset.univ.image g).card ≤ n := by
              exact Finset.card_image_le.trans (by simp)
            exact h₀.trans (by exact_mod_cast h₁)
          have hN : n ≤ Fintype.card τ := by
            have hdimP := Ideal.height_le_ringKrullDim_of_isPrime (I := p)
            rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
              ringKrullDim_eq_zero_of_field, zero_add] at hdimP
            have hc : Fintype.card τ = Nat.card τ := Fintype.card_eq_nat_card
            rw [← hc] at hdimP
            exact_mod_cast hn'.trans (WithBot.coe_le_coe.mp hdimP)
          have hcard : Fintype.card S = S.ncard := by simp [Set.ncard]
          have hfin : {q | q ∈ J.minimalPrimes ∧ q.height = n}.Finite :=
            J.finite_minimalPrimes_of_isNoetherianRing.subset (fun _ h ↦ h.1)
          have hbound := ncard_expectedHeight_minimalPrimes_le g D hG
          change {q | q ∈ (Ideal.span (Set.range g)).minimalPrimes ∧ q.height = n}.ncard ≤ _ at hbound
          rw [← hJ] at hbound
          exact ha.trans (hcard.le.trans ((Set.ncard_le_ncard hsub hfin).trans
            (hbound.trans (expectedHeight_numeric_budget (Fintype.card τ) n D hN))))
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

end GonalityDensity

#print axioms GonalityDensity.exists_degree_bounded_parameter_cuts_at_minimalPrime
