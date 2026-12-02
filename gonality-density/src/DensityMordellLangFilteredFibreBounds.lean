import DensityMordellLangWholeFibreEliminant
import DensityMordellLangFibreDegreePool

/-! # Arithmetic bounds from a finite degree filtration -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues
open scoped Polynomial Nat

variable {k K σ ι : Type*} [Field k] [Field K] {n : ℕ}

/-- A difference of two variables has coefficient height zero. -/
theorem projectionBinomial_logHeight_eq_zero {τ : Type*} [NumberField k] (i j : τ) :
    (X i - X j : MvPolynomial τ k).logHeight = 0 := by
  classical
  let P : MvPolynomial τ k := X i - X j
  have h (v : AbsoluteValue k ℝ) (a : τ →₀ ℕ) : v (P.coeff a) ≤ 1 := by
    simp only [P, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_X]
    split <;> split <;> simp
  have hM : P.mulHeight ≤ (1 : ℝ) ^ totalWeight k := by
    rw [MvPolynomial.mulHeight_eq_support]
    apply Height.mulHeight_le_pow_totalWeight le_rfl
    · intro v _
      exact Real.iSup_le (fun a ↦ h v a.val) zero_le_one
    · intro v _
      exact Real.iSup_le (fun a ↦ h v a.val) zero_le_one
  refine le_antisymm ?_ (MvPolynomial.logHeight_nonneg _)
  simpa [MvPolynomial.logHeight_eq_log_mulHeight] using
    Real.log_le_log (MvPolynomial.mulHeight_pos P) hM

/-- A nonzero difference of two variables has at most two terms. -/
theorem projectionBinomial_log_card_support_le {τ : Type*} (i j : τ) (hij : i ≠ j) :
    Real.log ((X i - X j : MvPolynomial τ k).support.card) ≤ Real.log 2 := by
  classical
  have hn : (X i - X j : MvPolynomial τ k) ≠ 0 :=
    sub_ne_zero.mpr (MvPolynomial.X_injective.ne hij)
  apply Real.log_le_log (by exact_mod_cast card_pos.mpr (MvPolynomial.support_nonempty.mpr hn))
  have hs := MvPolynomial.support_add (p := (X i : MvPolynomial τ k)) (q := -X j)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  exact_mod_cast (by simpa only [sub_eq_add_neg, support_neg, support_X, card_singleton] using hc :
    (X i - X j : MvPolynomial τ k).support.card ≤ 2)

/-- The extra graph equation costs only the weight of the norm variable
when all fibre variables have weight zero. -/
theorem projectionGraphEquation_weightedTotalDegree_le (v : σ) (w : Fin (n+1) → ℕ) :
    (X (.inr 0) - X (.inl v) : MvPolynomial (σ ⊕ Fin (n+1)) k).weightedTotalDegree
      (Sum.elim (0 : σ → ℕ) w) ≤ w 0 := by
  classical
  apply Finset.sup_le
  intro b hb
  rcases mem_union.mp (MvPolynomial.support_sub _ _ _ hb) with hb | hb
  · have he : b = Finsupp.single (Sum.inr 0) 1 := by simpa [support_X] using hb
    simp [he, Finsupp.weight_single]
  · have he : b = Finsupp.single (Sum.inl v) 1 := by simpa [support_X] using hb
    simp [he, Finsupp.weight_single]

/-- A finite cut algebra with a degree-filtered presentation has a primitive
whole-fibre characteristic equation with explicit arithmetic bounds. The
shifted-cut pool uses the prescribed degrees, which must bound the actual
degrees after passage to the parameter field. The two filtration hypotheses
assert spanning of the quotient and bounded generation of its relations. -/
theorem exists_wholeFibre_eliminant_with_degree_cutoff
    [NumberField k] [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    [Algebra (MvPolynomial (Fin n) k) K] [IsFractionRing (MvPolynomial (Fin n) k) K]
    (f : ι → MvPolynomial (σ ⊕ Fin n) k) (v : σ) (N : ℕ) (e : ι → ℕ)
    (W : (Fin (n+1) → ℕ) → ℕ) (h L : ℝ)
    (h_h : 0 ≤ h) (h_L : Real.log 2 ≤ L)
    (hheight : ∀ i, (f i).logHeight ≤ h) (hsupport : ∀ i, Real.log #(f i).support ≤ L)
    (hweight : ∀ i w, (f i).weightedTotalDegree
      (Sum.elim (0 : σ → ℕ) (w ∘ Fin.succ)) ≤ W w)
    (hnorm : ∀ w, w 0 ≤ W w)
    [Module.Finite K (MvPolynomial σ K ⧸ Ideal.span (Set.range (fun i ↦
      parameterFibreEquation (K := K) (f i))))] :
    let g i := parameterFibreEquation (K := K) (f i)
    let I := Ideal.span (Set.range g)
    let S : Set (ι × (σ →₀ ℕ)) := {t | t.2.sum (fun _ a ↦ a) + e t.1 ≤ N+1}
    let C := (Fintype.card σ + (N+1)).choose (N+1)
    (∀ i, (g i).totalDegree ≤ e i) →
    Submodule.span K ((fun t ↦ Ideal.Quotient.mk I (monomial t 1)) '' fibreDegreePool N) = ⊤ →
    (∀ q : MvPolynomial σ K, ↑q.support ⊆ fibreDegreePool (σ := σ) (N+1) → q ∈ I →
      q ∈ Submodule.span K ((fun t : ι × (σ →₀ ℕ) ↦ monomial t.2 1 * g t.1) '' S)) →
    ∃ (H : MvPolynomial (Fin (n+1)) k)
      (s : Finset (ι × (σ →₀ ℕ))) (d : Finset (σ →₀ ℕ)) (row : (s ⊕ d) ↪ (σ →₀ ℕ)),
      ↑s ⊆ S ∧ ↑d ⊆ fibreDegreePool (σ := σ) N ∧ (∀ r, row r ∈ fibreDegreePool (N+1)) ∧
      s.card + d.card ≤ C ∧
      ((finSuccEquiv k n) H).IsPrimitive ∧ Associated (normVariableMap (K := K) H)
        (Algebra.lsmul K K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I (X v))).charpoly ∧
      (∀ w, H.weightedTotalDegree w ≤ C * W w) ∧
      H.logHeight ≤ C * (h + totalWeight k * L) +
        Module.finrank ℚ k * (2 * C * ∑ j : Fin (n+1), W (Pi.single j 1) : ℕ) * Real.log 2 := by
  classical
  intro g I S C he hB htrunc
  have hBT : fibreDegreePool (σ := σ) N ⊆ fibreDegreePool (N+1) :=
    fun _ hi ↦ Nat.le_succ_of_le hi
  have hS (t : ι × (σ →₀ ℕ)) (ht : t ∈ S) :
      ↑(monomial t.2 1 * g t.1).support ⊆ fibreDegreePool (σ := σ) (N+1) := by
    intro a ha
    exact (le_totalDegree ha).trans ((totalDegree_mul _ _).trans
      ((Nat.add_le_add (totalDegree_monomial_le _ _) (he _)).trans ht))
  have hx (t : σ →₀ ℕ) (ht : t ∈ fibreDegreePool N) :
      ↑(X v * monomial t (1 : K)).support ⊆ fibreDegreePool (σ := σ) (N+1) := by
    intro a ha
    apply (le_totalDegree ha).trans ((totalDegree_mul _ _).trans ?_)
    rw [totalDegree_X, totalDegree_monomial _ one_ne_zero, add_comm]
    exact Nat.succ_le_succ ht
  obtain ⟨s, d, row, hd, hs, hr, hminor⟩ :=
    exists_wholeFibre_eliminant_of_filtered_cuts (K := K) f v
      (fibreDegreePool N) (fibreDegreePool (N+1)) S hB hBT hS htrunc hx
  have hc : Fintype.card (s ⊕ d) ≤ C := card_le_choose_of_fibreDegreePool (N+1) row hr
  have hc' : s.card + d.card ≤ C := by simpa using hc
  unfold WholeFibreEliminantBoundsForMinor at hminor
  let P := projectionColumnEquations f v s d
  let shift := Sum.elim (fun t : s ↦ t.val.2) (fun j : d ↦ j.val)
  let D := (macaulayMatrix P row shift).det
  let χ := (Algebra.lsmul K K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I (X v))).charpoly
  obtain ⟨hDχ, hDweight, hDheight, hfactor⟩ := hminor
  have hnχ : χ ≠ 0 := (LinearMap.charpoly_monic _).ne_zero
  have hD : D ≠ 0 := by
    intro hz
    have hh : Associated (normVariableMap (K := K) D) χ := hDχ
    rw [hz, map_zero] at hh
    exact hnχ (by simpa using hh.dvd)
  obtain ⟨_, H, _, hprim, _, hmodel, _⟩ := exists_primitive_models_with_degree_height
    k K (n := n) χ χ hnχ hnχ 1 (by simp)
  have hχ : Associated (normVariableMap (K := K) H) χ := hmodel
  have hnH : H ≠ 0 := fun hzero ↦ hprim.ne_zero (by simp [hzero])
  have hdvd : H ^ 1 ∣ D := by simpa using (hfactor H hprim hχ).1
  let r : σ ⊕ Fin n → σ ⊕ Fin (n+1) := Sum.map id Fin.succ
  have hrinj : Function.Injective r :=
    Sum.map_injective.mpr ⟨Function.injective_id, Fin.succ_injective _⟩
  have hW (w : Fin (n+1) → ℕ) (j : s ⊕ d) :
      (P j).weightedTotalDegree (Sum.elim (0 : σ → ℕ) w) ≤ W w := by
    cases j with
    | inl t =>
      change (rename r (f t.val.1)).weightedTotalDegree _ ≤ _
      rw [weightedTotalDegree_rename_of_injective hrinj]
      have hcomp : Sum.elim (0 : σ → ℕ) w ∘ r = Sum.elim (0 : σ → ℕ) (w ∘ Fin.succ) := by
        funext x
        cases x <;> rfl
      rw [hcomp]
      exact hweight t.val.1 w
    | inr t => exact (projectionGraphEquation_weightedTotalDegree_le (k := k) v w).trans (hnorm w)
  have hDW (w : Fin (n+1) → ℕ) : D.weightedTotalDegree w ≤ C * W w := by
    have hzero (a : σ →₀ ℕ) : Finsupp.weight (0 : σ → ℕ) a = 0 := by simp [Finsupp.weight]
    have h₁ : D.weightedTotalDegree w ≤ ∑ j, (P j).weightedTotalDegree (Sum.elim (0 : σ → ℕ) w) := by
      simpa only [P, shift, D, hzero, add_zero, sum_const_zero, Nat.sub_zero] using hDweight 0 w
    have h₂ : (∑ j, (P j).weightedTotalDegree (Sum.elim (0 : σ → ℕ) w)) ≤
        Fintype.card (s ⊕ d) * W w := by
      simpa using sum_le_sum (s := (univ : Finset (s ⊕ d))) (fun j _ ↦ hW w j)
    exact h₁.trans (h₂.trans (Nat.mul_le_mul_right _ hc))
  refine ⟨H, s, d, row, hs, hd, hr, hc', hprim, hχ, ?_, ?_⟩
  · intro w
    exact (by simpa using weighted_degree_factor_with_multiplicity w H D 1 hnH hD hdvd
      : H.weightedTotalDegree w ≤ D.weightedTotalDegree w).trans (hDW w)
  · have hh (j : s ⊕ d) : (P j).logHeight ≤ h := by
      cases j with
      | inl t =>
        change (rename r (f t.val.1)).logHeight ≤ _
        rw [MvPolynomial.logHeight_rename _ hrinj]
        exact hheight t.val.1
      | inr t =>
        simp only [P, projectionColumnEquations, Sum.elim_inr, projectionBinomial_logHeight_eq_zero]
        exact h_h
    have hL (j : s ⊕ d) : Real.log #(P j).support ≤ L := by
      cases j with
      | inl t =>
        change Real.log #(rename r (f t.val.1)).support ≤ _
        rw [support_rename_of_injective hrinj, card_image_of_injective _
          (Finsupp.mapDomain_injective hrinj)]
        exact hsupport t.val.1
      | inr t =>
        exact (projectionBinomial_log_card_support_le (k := k) (Sum.inr 0 : σ ⊕ Fin (n+1)) (.inl v)
          (by simp)).trans h_L
    have hdeg (j : Fin (n+1)) : D.degreeOf j ≤ C * W (Pi.single j 1) := by
      simpa only [weightedTotalDegree_piSingle] using hDW (Pi.single j 1)
    have hH := factor_height_with_multiplicity_le_partial_degrees H D hnH hD hdvd
    rw [Nat.cast_one, one_mul] at hH
    apply hH.trans
    have hC : (Fintype.card (s ⊕ d) : ℝ) ≤ C := by exact_mod_cast hc
    have hsH : (∑ j, (P j).logHeight) ≤ C * h := by
      refine (sum_le_sum (fun j _ ↦ hh j)).trans ?_
      simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hC h_h
    have hsL : (∑ j, Real.log #(P j).support) ≤ C * L := by
      refine (sum_le_sum (fun j _ ↦ hL j)).trans ?_
      simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hC
        ((Real.log_nonneg (by norm_num)).trans h_L)
    have hsum : (∑ j : Fin (n+1), D.degreeOf j) ≤ C * ∑ j : Fin (n+1), W (Pi.single j 1) := by
      rw [mul_sum]
      exact sum_le_sum (fun j _ ↦ hdeg j)
    have hheightD : D.logHeight ≤ C * h + totalWeight k * (C * L) :=
      hDheight.trans (add_le_add hsH (mul_le_mul_of_nonneg_left hsL
        (by rw [NumberField.totalWeight_eq_finrank]; positivity)))
    have heD : ((2 * ∑ j : Fin (n+1), D.degreeOf j : ℕ) : ℝ) ≤
        (2 * C * ∑ j : Fin (n+1), W (Pi.single j 1) : ℕ) := by
      exact_mod_cast (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hsum)
    have herror := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left heD (Nat.cast_nonneg (Module.finrank ℚ k)))
      (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
    exact (add_le_add hheightD herror).trans_eq (by ring)

end GonalityDensity

#print axioms GonalityDensity.exists_wholeFibre_eliminant_with_degree_cutoff
