import DensityMordellLangPowerSliceRank
import DensityMordellLangWholeFibreEliminant
import DensityMordellLangBalancedColumnCounts

/-! # Arithmetic invariants of coordinate power substitution -/

namespace GonalityDensity

open MvPolynomial Finset Height
open scoped Nat

variable {k K σ τ : Type*} [Field k] [Fintype σ] {r : ℕ}

private theorem powerSliceExponentEmbedding_weight (e : σ ≃ τ) {a : σ → ℕ}
    (ha : ∀ i, 0 < a i) (w : τ → ℕ) (p : σ →₀ ℕ) :
    Finsupp.weight w (powerSliceExponentEmbedding e ha p) =
      Finsupp.weight (fun i ↦ a i * w (e i)) p := by
  classical
  let := Fintype.ofEquiv σ e
  have he (i : σ) : powerSliceExponentEmbedding e ha p (e i) = a i * p i := by
    change Finsupp.equivMapDomain e (powerSliceExponent a p) (e i) = _
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply, powerSliceExponent_apply]
  rw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
  rw [← Equiv.sum_comp e (fun j ↦ powerSliceExponentEmbedding e ha p j • w j)]
  apply sum_congr rfl
  intro i _
  simp only [he, nsmul_eq_mul]
  change a i * p i * w (e i) = p i * (a i * w (e i))
  ac_rfl

/-- Power substitution pulls a weight on the target back to that weight
times the positive cover degree in each coordinate. -/
theorem powerSliceHom_weightedTotalDegree (e : σ ≃ τ) {a : σ → ℕ}
    (ha : ∀ i, 0 < a i) (w : τ → ℕ) (p : MvPolynomial σ k) :
    (powerSliceHom e a p).weightedTotalDegree w =
      p.weightedTotalDegree (fun i ↦ a i * w (e i)) := by
  simp only [weightedTotalDegree, powerSliceHom_support e ha, Finset.sup_map,
    Function.comp_def, powerSliceExponentEmbedding_weight]

/-- Every coefficient and its monomial index survive without collisions. -/
theorem powerSliceHom_card_support (e : σ ≃ τ) {a : σ → ℕ}
    (ha : ∀ i, 0 < a i) (p : MvPolynomial σ k) :
    #(powerSliceHom e a p).support = #p.support := by
  rw [powerSliceHom_support e ha, Finset.card_map]

/-- Projective coefficient height is unchanged by a power substitution. -/
theorem powerSliceHom_logHeight [AdmissibleAbsValues k] (e : σ ≃ τ) {a : σ → ℕ}
    (ha : ∀ i, 0 < a i) (p : MvPolynomial σ k) :
    (powerSliceHom e a p).logHeight = p.logHeight := by
  apply le_antisymm <;> apply logHeight_le_of_forall_exists_coeff_eq
  · intro j hj
    rw [powerSliceHom_support e ha] at hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact ⟨i, powerSliceHom_coeff e ha p i⟩
  · intro i _
    exact ⟨powerSliceExponentEmbedding e ha i, (powerSliceHom_coeff e ha p i).symm⟩

/-- One partial degree grows by at most the corresponding cover degree. -/
theorem powerSliceHom_degreeOf_le (e : σ ≃ τ) {a : σ → ℕ}
    (ha : ∀ i, 0 < a i) (p : MvPolynomial σ k) (i : σ) :
    (powerSliceHom e a p).degreeOf (e i) ≤ a i * p.degreeOf i := by
  classical
  rw [← weightedTotalDegree_piSingle]
  apply Finset.sup_le
  intro j hj
  rw [powerSliceHom_support e ha] at hj
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hj
  rw [Finsupp.weight_single_one_apply]
  change Finsupp.equivMapDomain e (powerSliceExponent a b) (e i) ≤ _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply, powerSliceExponent_apply]
  exact Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support i hb)

/-- Raise only the fibre coordinates to powers. All base parameters
remain unchanged. -/
noncomputable def powerSliceFibrePullback (a : σ → ℕ)
    (p : MvPolynomial (σ ⊕ Fin r) k) : MvPolynomial (σ ⊕ Fin r) k :=
  powerSliceHom (Equiv.refl _) (Sum.elim a (fun _ ↦ 1)) p

theorem powerSliceFibrePullback_arithmetic [AdmissibleAbsValues k] (a : σ → ℕ)
    (ha : ∀ i, 0 < a i) (p : MvPolynomial (σ ⊕ Fin r) k) :
    let q := powerSliceFibrePullback a p
    #q.support = #p.support ∧ q.logHeight = p.logHeight ∧
      (∀ w : Fin r → ℕ, q.weightedTotalDegree (Sum.elim (0 : σ → ℕ) w) =
        p.weightedTotalDegree (Sum.elim (0 : σ → ℕ) w)) := by
  intro q
  let A := Sum.elim a (fun _ : Fin r ↦ 1)
  have hA (i : σ ⊕ Fin r) : 0 < A i := by cases i <;> simp [A, ha]
  refine ⟨powerSliceHom_card_support _ hA p, powerSliceHom_logHeight _ hA p, ?_⟩
  intro w
  change (powerSliceHom (Equiv.refl _) A p).weightedTotalDegree _ = _
  rw [powerSliceHom_weightedTotalDegree _ hA]
  congr 1
  funext i
  cases i <;> simp [A]

omit [Fintype σ] in
private theorem coeff_coeff_sumAlgEquiv
    (p : MvPolynomial (σ ⊕ Fin r) k) (d : σ →₀ ℕ) (u : Fin r →₀ ℕ) :
    ((sumAlgEquiv k σ (Fin r) p).coeff d).coeff u = p.coeff (d.sumElim u) := by
  change ((AddMonoidAlgebra.domCongr k k Finsupp.sumFinsuppAddEquivProdFinsupp p).coeff (d,u)) = _
  rw [AddMonoidAlgebra.coeff_domCongr]
  rfl

/-- Passing to the parameter field cannot increase the sum of the
individual fibre coordinate degrees. -/
theorem totalDegree_parameterFibreEquation_le_sum_degreeOf [Field K]
    [Algebra (MvPolynomial (Fin r) k) K] (p : MvPolynomial (σ ⊕ Fin r) k) :
    (parameterFibreEquation (K := K) p).totalDegree ≤ ∑ i : σ, p.degreeOf (.inl i) := by
  classical
  apply Finset.sup_le
  intro d hd
  have hd' := MvPolynomial.mem_support_iff.mp hd
  rw [parameterFibreEquation, MvPolynomial.coeff_map] at hd'
  have hn : (sumAlgEquiv k σ (Fin r) p).coeff d ≠ 0 := by
    intro hz
    exact hd' (by rw [hz, map_zero])
  obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr hn
  have hm : d.sumElim u ∈ p.support := by
    apply MvPolynomial.mem_support_iff.mpr
    rw [← coeff_coeff_sumAlgEquiv]
    exact MvPolynomial.mem_support_iff.mp hu
  rw [Finsupp.sum_fintype _ _ (by simp)]
  exact sum_le_sum (fun i _ ↦ by
    simpa only [Finsupp.sumElim_inl] using le_degreeOf_of_mem_support (.inl i) hm)

/-- Balanced coordinate powers turn rectangular fibre degree caps into
a single total-degree cap linear in the balancing level. -/
theorem totalDegree_balancedPowerSliceFibrePullback_le [Field K]
    [Algebra (MvPolynomial (Fin r) k) K]
    (p : MvPolynomial (σ ⊕ Fin r) k) (w : σ → ℕ) (L : ℕ)
    (hw : ∀ i, 0 < w i) (hL : ∀ i, w i ≤ L) (hp : ∀ i, p.degreeOf (.inl i) ≤ w i) :
    let a := fun i ↦ sliceBalancingPower L (w i)
    (parameterFibreEquation (K := K) (powerSliceFibrePullback a p)).totalDegree ≤
      2 * Fintype.card σ * L := by
  classical
  intro a
  let A := Sum.elim a (fun _ : Fin r ↦ 1)
  have hb (i : σ) := sliceBalancingPower_bounds (hw i) (hL i)
  have hA (i : σ ⊕ Fin r) : 0 < A i := by
    cases i with
    | inl i => exact (hb i).1
    | inr i => exact Nat.one_pos
  apply (totalDegree_parameterFibreEquation_le_sum_degreeOf (K := K) _).trans
  calc
    _ ≤ ∑ i : σ, 2 * L := by
      apply sum_le_sum
      intro i _
      have hh := powerSliceHom_degreeOf_le (Equiv.refl (σ ⊕ Fin r)) hA p (.inl i)
      change (powerSliceFibrePullback a p).degreeOf (.inl i) ≤ a i * p.degreeOf (.inl i) at hh
      exact hh.trans ((Nat.mul_le_mul_left (a i) (hp i)).trans (hb i).2.2)
    _ = _ := by simp [Nat.mul_left_comm, Nat.mul_assoc]

/-- Specializing the untouched parameters to the parameter field commutes
with powering the fibre coordinates. -/
theorem parameterFibreEquation_powerSliceFibrePullback [Field K]
    [Algebra (MvPolynomial (Fin r) k) K] (a : σ → ℕ) (p : MvPolynomial (σ ⊕ Fin r) k) :
    parameterFibreEquation (K := K) (powerSliceFibrePullback a p) =
      powerSliceHom (Equiv.refl σ) a (parameterFibreEquation (K := K) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [powerSliceFibrePullback, parameterFibreEquation]
  | add p q hp hq =>
    simpa only [powerSliceFibrePullback, parameterFibreEquation, map_add] using congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    cases i <;> simp [powerSliceFibrePullback, parameterFibreEquation] at hp ⊢ <;> simp [hp]

/-- The actual generic cut ideal after pulling back is the extension
of the original generic cut ideal along fibre power substitution. -/
theorem powerSliceFibrePullback_cutIdeal [Field K]
    [Algebra (MvPolynomial (Fin r) k) K] {ι : Type*} (a : σ → ℕ)
    (f : ι → MvPolynomial (σ ⊕ Fin r) k) :
    Ideal.span (Set.range (fun j ↦ parameterFibreEquation (K := K) (powerSliceFibrePullback a (f j)))) =
      (Ideal.span (Set.range (fun j ↦ parameterFibreEquation (K := K) (f j)))).map
        (powerSliceHom (Equiv.refl σ) a).toRingHom := by
  rw [Ideal.map_span, ← Set.range_comp]
  simp only [parameterFibreEquation_powerSliceFibrePullback, Function.comp_def,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

end GonalityDensity

#print axioms GonalityDensity.powerSliceHom_weightedTotalDegree
#print axioms GonalityDensity.powerSliceHom_logHeight
#print axioms GonalityDensity.powerSliceFibrePullback_arithmetic
#print axioms GonalityDensity.totalDegree_balancedPowerSliceFibrePullback_le

#print axioms GonalityDensity.parameterFibreEquation_powerSliceFibrePullback

#print axioms GonalityDensity.powerSliceFibrePullback_cutIdeal
