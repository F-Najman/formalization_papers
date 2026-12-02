import DensityMordellLangWholeFibreEliminant
import DensityMordellLangMixedSliceGenericFiber
import DensityMordellLangMixedSliceForms
import Mathlib.RingTheory.TensorProduct.Maps

/-! # The polynomial equations of a mixed affine projection and their eliminant -/

namespace GonalityDensity

open MvPolynomial
open scoped TensorProduct

variable {k σ ι : Type*} [Field k] {n : ℕ}

/-- Adjoin the graph equations for the chosen projection rows.
The parameters remain polynomial variables until the generic fibre is taken. -/
noncomputable def projectionGraphCuts (f : ι → MvPolynomial σ k)
    (l : Fin n → MvPolynomial σ k) : ι ⊕ Fin n → MvPolynomial (σ ⊕ Fin n) k :=
  Sum.elim (fun i ↦ rename Sum.inl (f i)) (fun j ↦ rename Sum.inl (l j) - X (.inr j))

private theorem parameterFibre_rename_inl (p : MvPolynomial σ k) :
    parameterFibreEquation (K := FractionRing (MvPolynomial (Fin n) k))
      (rename (τ := σ ⊕ Fin n) Sum.inl p) =
      map (algebraMap k (FractionRing (MvPolynomial (Fin n) k))) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [parameterFibreEquation]
    exact (IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k) _ a).symm
  | add p q hp hq => simpa only [parameterFibreEquation, map_add] using congrArg₂ (· + ·) hp hq
  | mul_X p i hp => simpa [parameterFibreEquation] using congrArg (· * X i) hp

theorem graphCut_parameter (f : ι → MvPolynomial σ k) (l : Fin n → MvPolynomial σ k) (j : Fin n) :
    let B := MvPolynomial (Fin n) k
    let K := FractionRing B
    parameterFibreEquation (K := K) (projectionGraphCuts f l (.inr j)) =
      map (algebraMap k K) (l j) - MvPolynomial.C (algebraMap B K (X j)) := by
  intro B K
  rw [← parameterFibre_rename_inl (n := n)]
  simp only [projectionGraphCuts, Sum.elim_inr, parameterFibreEquation, map_sub, sumAlgEquiv_X_inr, map_C]
  rfl

set_option maxHeartbeats 800000 in
/-- The equation presentation of the projection graph over the parameter
field is the full base change of the original affine algebra. On each
original polynomial the equivalence is coefficient extension. -/
theorem exists_projectionGraph_tensorEquiv (f : ι → MvPolynomial σ k) (l : Fin n → MvPolynomial σ k) :
    let B := MvPolynomial (Fin n) k
    let K := FractionRing B
    let I := Ideal.span (Set.range f)
    let A := MvPolynomial σ k ⧸ I
    let y := fun j ↦ Ideal.Quotient.mk I (l j)
    letI : Algebra B A := (MvPolynomial.aeval (R := k) y).toRingHom.toAlgebra
    let g := fun j ↦ parameterFibreEquation (K := K) (projectionGraphCuts f l j)
    let J := Ideal.span (Set.range g)
    ∃ e : (K ⊗[B] A) ≃ₐ[K] (MvPolynomial σ K ⧸ J), ∀ p : MvPolynomial σ k,
      e (1 ⊗ₜ[B] (Ideal.Quotient.mk I p)) = Ideal.Quotient.mk J (map (algebraMap k K) p) := by
  classical
  intro B K I A y
  let : Algebra B A := (MvPolynomial.aeval (R := k) y).toRingHom.toAlgebra
  intro g J
  let C := MvPolynomial σ K ⧸ J
  let π := Ideal.Quotient.mk J
  let ρ := π.comp (map (algebraMap k K))
  have hcut (j : ι) : ρ (f j) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hh := Ideal.subset_span (Set.mem_range_self (f := g) (Sum.inl j))
    have he : g (.inl j) = map (algebraMap k K) (f j) := parameterFibre_rename_inl _
    rw [← he]
    exact hh
  have hker : I ≤ RingHom.ker ρ := Ideal.span_le.mpr (Set.range_subset_iff.mpr hcut)
  let h := Ideal.Quotient.lift I ρ (fun z hz ↦ hker hz)
  have hy (j : Fin n) : h (y j) = algebraMap B C (X j) := by
    have hh := Ideal.subset_span (Set.mem_range_self (f := g) (Sum.inr j))
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hh
    change π (g (.inr j)) = 0 at hz
    have he := graphCut_parameter f l j
    change g (.inr j) = _ at he
    rw [he, map_sub, sub_eq_zero] at hz
    exact hz
  let fA : A →ₐ[B] C := {
    toRingHom := h
    commutes' := by
      intro t
      change h (MvPolynomial.aeval y t) = algebraMap B C t
      induction t using MvPolynomial.induction_on with
      | C c =>
        simp only [aeval_C]
        change π (map (algebraMap k K) (MvPolynomial.C c)) =
          π (MvPolynomial.C (algebraMap B K (MvPolynomial.C c)))
        rw [map_C]
        exact congrArg (fun z : K ↦ π (MvPolynomial.C z)) (IsScalarTower.algebraMap_apply k B K c)
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp => simp only [map_mul, aeval_X, hp, hy] }
  let η : K ⊗[B] A →ₐ[K] C := Algebra.TensorProduct.lift (Algebra.ofId K C) fA
    (fun _ _ ↦ Commute.all _ _)
  have hsurj : Function.Surjective η := by
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change ∃ t, η t = π p
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨algebraMap K _ c, η.commutes c⟩
    | add p q hp hq =>
      obtain ⟨t, ht⟩ := hp
      obtain ⟨v, hv⟩ := hq
      exact ⟨t + v, by rw [map_add, map_add, ht, hv]⟩
    | mul_X p i hp =>
      obtain ⟨t, ht⟩ := hp
      refine ⟨t * (1 ⊗ₜ[B] (Ideal.Quotient.mk I (X i))), ?_⟩
      rw [map_mul, ht, map_mul, Algebra.TensorProduct.lift_tmul]
      change π p * (algebraMap K C 1 * π (map (algebraMap k K) (X i))) = _
      simp

  let T := K ⊗[B] A
  let iA : A →ₐ[B] T := Algebra.TensorProduct.includeRight
  let ε := MvPolynomial.aeval (R := K) (fun j : σ ↦ iA (Ideal.Quotient.mk I (X j)))
  have hb (t : B) : iA (MvPolynomial.aeval y t) = algebraMap K T (algebraMap B K t) :=
    (iA.commutes t).trans (IsScalarTower.algebraMap_apply B K T t)
  have heval (p : MvPolynomial σ k) : ε (map (algebraMap k K) p) = iA (Ideal.Quotient.mk I p) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp only [map_C, ε, aeval_C]
      have h := hb (MvPolynomial.C c)
      rw [aeval_C] at h
      rw [IsScalarTower.algebraMap_apply k B K c]
      exact h.symm
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, map_X, hp, ε, aeval_X]
  have hzero : J ≤ RingHom.ker ε.toRingHom := by
    apply Ideal.span_le.mpr (Set.range_subset_iff.mpr ?_)
    rintro (j | j)
    · change ε (g (.inl j)) = 0
      have he : g (.inl j) = map (algebraMap k K) (f j) := parameterFibre_rename_inl _
      rw [he, heval, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j)), map_zero]
    · change ε (g (.inr j)) = 0
      have he := graphCut_parameter f l j
      change g (.inr j) = _ at he
      rw [he, map_sub, heval, sub_eq_zero, MvPolynomial.aeval_C]
      simpa only [aeval_X] using hb (X j)
  let δ := Ideal.Quotient.liftₐ J ε (fun z hz ↦ hzero hz)
  have hnat (p : MvPolynomial σ k) : η (1 ⊗ₜ[B] (Ideal.Quotient.mk I p)) = ρ p := by
    rw [Algebra.TensorProduct.lift_tmul]
    change algebraMap K C 1 * ρ p = _
    simp
  have hleft : δ.comp η = AlgHom.id K T := by
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro w
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective w
    change δ (η (1 ⊗ₜ[B] (Ideal.Quotient.mk I p))) = iA (Ideal.Quotient.mk I p)
    rw [hnat]
    exact heval p
  have hinj : Function.Injective η := by
    apply Function.LeftInverse.injective (g := δ)
    exact fun z ↦ DFunLike.congr_fun hleft z
  exact ⟨AlgEquiv.ofBijective η ⟨hinj, hsurj⟩, hnat⟩

set_option maxHeartbeats 800000 in
/-- The generic fibre presented by the original cuts and graph equations
is finite whenever the entire affine cut scheme has dimension at most
the number of projection parameters. -/
theorem moduleFinite_projectionGraphCuts [Finite σ] (f : ι → MvPolynomial σ k)
    (l : Fin n → MvPolynomial σ k)
    (hDim : ringKrullDim (MvPolynomial σ k ⧸ Ideal.span (Set.range f)) ≤ (n : WithBot ℕ∞)) :
    let K := FractionRing (MvPolynomial (Fin n) k)
    let g := fun j ↦ parameterFibreEquation (K := K) (projectionGraphCuts f l j)
    Module.Finite K (MvPolynomial σ K ⧸ Ideal.span (Set.range g)) := by
  intro K g
  let I := Ideal.span (Set.range f)
  let A := MvPolynomial σ k ⧸ I
  let y (j : Fin n) : A := Ideal.Quotient.mk I (l j)
  let B := MvPolynomial (Fin n) k
  let : Algebra B A := (MvPolynomial.aeval (R := k) y).toRingHom.toAlgebra
  have : Module.Finite K (K ⊗[B] A) :=
    moduleFinite_mixedSliceGenericFiber_of_dimension_le y (by simpa using hDim)
  obtain ⟨e, _⟩ := exists_projectionGraph_tensorEquiv f l
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

open Height AdmissibleAbsValues Finset
open scoped Nat

private theorem linearEquation_logHeight {τ : Type*} [Fintype τ] [NumberField k]
    (z : τ → ℤ) {B : ℕ} (hB : 1 ≤ B) (hz : ∀ i, (z i).natAbs ≤ B) :
    (∑ i, (z i : k) • (X i : MvPolynomial τ k)).logHeight ≤ totalWeight k * Real.log B := by
  classical
  let L : MvPolynomial τ k := ∑ i, (z i : k) • X i
  have hc (a : τ →₀ ℕ) : L.coeff a = 0 ∨ ∃ j, L.coeff a = (z j : k) := by
    dsimp only [L]
    simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul_apply, coeff_X, smul_eq_mul]
    by_cases h : ∃ j, Finsupp.single j 1 = a
    · obtain ⟨j, rfl⟩ := h
      right
      exact ⟨j, by simp [Finsupp.single_left_inj one_ne_zero]⟩
    · left
      push Not at h
      simp [h]
  have hM : L.mulHeight ≤ (B : ℝ) ^ totalWeight k := by
    rw [MvPolynomial.mulHeight_eq_support]
    apply Height.mulHeight_le_pow_totalWeight (by exact_mod_cast hB)
    · intro v _
      apply Real.iSup_le _ (Nat.cast_nonneg B)
      intro a
      rcases hc a.val with h | ⟨j,h⟩
      · simp [h]
      · rw [h]
        have hab (m : ℤ) : v (m : k) ≤ m.natAbs := by
          cases m with
          | ofNat m => simpa using v.apply_nat_le_self m
          | negSucc m =>
            rw [Int.cast_negSucc, v.map_neg]
            exact v.apply_nat_le_self (m+1)
        exact (hab _).trans (by exact_mod_cast hz j)
    · intro v hv
      apply Real.iSup_le _ zero_le_one
      intro a
      rcases hc a.val with h | ⟨j,h⟩
      · simp [h]
      · rw [h]
        exact (isNonarchimedean v hv).apply_intCast_le_one (by simp) (map_one v) v.map_neg
  simpa only [MvPolynomial.logHeight_eq_log_mulHeight, Real.log_pow, L] using
    Real.log_le_log (MvPolynomial.mulHeight_pos L) hM

/-- A graph hyperplane whose row has coefficient sum at most `B` costs
at most `[k : ℚ] log B` in the relative coefficient height. This bound is
independent of the weights and of the choice of affine basis on the fibre. -/
theorem mixedSliceGraphRow_logHeight_le [NumberField k] [Fintype σ] {β : Type*}
    (blocks : σ → β) (profile : Fin n → β) (c : σ → ℕ) (j : Fin n) {B : ℕ}
    (hB : 1 ≤ B) (hc : ∑ i, c i ≤ B) :
    (rename Sum.inl (mixedSliceLinearForm (k := k) blocks profile c j) -
      X (Sum.inr j)).logHeight ≤ totalWeight k * Real.log B := by
  classical
  let z : σ ⊕ Fin n → ℤ := Sum.elim (fun i ↦ if blocks i = profile j then c i else 0)
    (fun t ↦ if t = j then -1 else 0)
  have hz : ∀ i, (z i).natAbs ≤ B := by
    rintro (i | t)
    · by_cases hi : blocks i = profile j
      · simpa [z, hi] using (Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans hc
      · simp [z, hi]
    · by_cases ht : t = j <;> simp [z, ht, hB]
  have h := linearEquation_logHeight (k := k) z hB hz
  have heq : (∑ t, (z t : k) • (X t : MvPolynomial (σ ⊕ Fin n) k)) =
      rename Sum.inl (mixedSliceLinearForm (k := k) blocks profile c j) - X (Sum.inr j) := by
    rw [Fintype.sum_sum_type]
    simp [z, mixedSliceLinearForm, apply_ite, ite_smul, map_smul, sub_eq_add_neg]
  rwa [heq] at h

private theorem logHeight_X_sub_X {τ : Type*} [NumberField k] [Fintype τ] {i j : τ} (hij : i ≠ j) :
    (X i - X j : MvPolynomial τ k).logHeight = 0 := by
  classical
  let z (t : τ) : ℤ := (if t = i then 1 else 0) - (if t = j then 1 else 0)
  have hz (t : τ) : (z t).natAbs ≤ 1 := by
    by_cases h : t = i <;> by_cases h' : t = j <;> simp [z, h, h', hij, Ne.symm hij]
  have h := linearEquation_logHeight (k := k) z (B := 1) le_rfl hz
  have he : (∑ t, (z t : k) • (X t : MvPolynomial τ k)) = X i - X j := by
    have hcast (t : τ) : (z t : k) = (if t = i then 1 else 0) - (if t = j then 1 else 0) := by
      simp only [z, Int.cast_sub]
      congr 1 <;> split <;> simp
    simp_rw [hcast, sub_smul]
    rw [Finset.sum_sub_distrib]
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [he] at h
  exact le_antisymm (by simpa using h) (MvPolynomial.logHeight_nonneg _)

/-- The only height charges in the columns are the heights of the
original equations and the coefficient bound of each occurrence of a
projection row. The columns for the norm variable have height zero. -/
theorem projectionGraph_det_equation_heights [NumberField k] [Fintype σ] [DecidableEq σ]
    [DecidableEq ι] {β : Type*} (blocks : σ → β) (profile : Fin n → β)
    (c : Fin n → σ → ℕ) (f : ι → MvPolynomial σ k) (v : σ)
    (s : Finset ((ι ⊕ Fin n) × (σ →₀ ℕ))) (d : Finset (σ →₀ ℕ))
    (B : Fin n → ℕ) (hB : ∀ j, 1 ≤ B j) (hc : ∀ j, ∑ i, c j i ≤ B j) :
    let l := fun j ↦ mixedSliceLinearForm (k := k) blocks profile (c j) j
    let P := projectionColumnEquations (projectionGraphCuts f l) v s d
    (∑ j, (P j).logHeight) ≤ ∑ t : s,
      Sum.elim (fun i ↦ (f i).logHeight) (fun j ↦ totalWeight k * Real.log (B j)) t.val.1 := by
  classical
  intro l P
  have hleft (t : s) : (P (.inl t)).logHeight ≤
      Sum.elim (fun i ↦ (f i).logHeight) (fun j ↦ totalWeight k * Real.log (B j)) t.val.1 := by
    change (rename (Sum.map id Fin.succ) _).logHeight ≤ _
    rw [MvPolynomial.logHeight_rename _ (Sum.map_injective.mpr ⟨Function.injective_id, Fin.succ_injective _⟩)]
    cases he : t.val.1 with
    | inl i => exact (MvPolynomial.logHeight_rename _ Sum.inl_injective).le
    | inr j => exact mixedSliceGraphRow_logHeight_le blocks profile (c j) j (hB j) (hc j)
  have hright (j : d) : (P (.inr j)).logHeight = 0 :=
    logHeight_X_sub_X (i := (Sum.inr 0 : σ ⊕ Fin (n+1))) (j := Sum.inl v) (by simp)
  rw [Fintype.sum_sum_type]
  simp only [hright, Finset.sum_const_zero, add_zero]
  exact sum_le_sum (fun t _ ↦ hleft t)

/-- Only columns from the graph row for parameter `j` can contribute to
its degree. In particular copies of the original cutting equations add
no direct parameter degree, whatever their fibre degrees. -/
theorem projectionGraph_det_parameter_degree_le [DecidableEq ι] [DecidableEq σ]
    (f : ι → MvPolynomial σ k) (l : Fin n → MvPolynomial σ k) (v : σ)
    (s : Finset ((ι ⊕ Fin n) × (σ →₀ ℕ))) (d : Finset (σ →₀ ℕ))
    (row : (s ⊕ d) → σ →₀ ℕ) (j : Fin n) :
    let P := projectionColumnEquations (projectionGraphCuts f l) v s d
    let shift := Sum.elim (fun t : s ↦ t.val.2) (fun i : d ↦ i.val)
    (macaulayMatrix P row shift).det.degreeOf j.succ ≤
      ∑ t : s, if t.val.1 = Sum.inr j then 1 else 0 := by
  classical
  intro P shift
  have hn (p : MvPolynomial σ k) : (rename Sum.inl p).degreeOf (Sum.inr j) = 0 := by
    by_contra h
    obtain ⟨i, _, he⟩ := MvPolynomial.mem_vars_rename _ _ (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr h)
    cases he
  have hleft (t : s) : (P (Sum.inl t)).degreeOf (Sum.inr j.succ) ≤
      if t.val.1 = Sum.inr j then 1 else 0 := by
    change (rename (Sum.map id Fin.succ) (projectionGraphCuts f l t.val.1)).degreeOf
      ((Sum.map id Fin.succ) (Sum.inr j)) ≤ _
    rw [degreeOf_rename_of_injective (Sum.map_injective.mpr ⟨Function.injective_id, Fin.succ_injective _⟩)]
    cases he : t.val.1 with
    | inl i => simp [projectionGraphCuts, hn]
    | inr i =>
      apply (degreeOf_sub_le _ _ _).trans
      by_cases hij : i = j <;> simp [hn, degreeOf_X, hij, eq_comm]
  have hright (i : d) : (P (.inr i)).degreeOf (Sum.inr j.succ) ≤ 0 := by
    apply (degreeOf_sub_le _ _ _).trans
    simp [degreeOf_X]
  apply (macaulay_det_degreeOf P row shift j.succ).trans
  rw [Fintype.sum_sum_type]
  simpa only [Finset.sum_const_zero, add_zero] using add_le_add (sum_le_sum (fun t _ ↦ hleft t))
    (sum_le_sum (fun i _ ↦ hright i))

/-- On the affine slice given by the actual block-linear graph rows, the
primitive characteristic polynomial has an eliminant made from the input
cuts and those rows. This assumes only the dimension bound on the whole
source, with no supplied reduction matrix, monomial basis or finiteness
of the fibre. -/
theorem exists_mixedGraph_wholeFibre_bound
    [NumberField k] [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    {β : Type*} (blocks : σ → β) (profile : Fin n → β) (c : Fin n → σ → ℕ)
    (f : ι → MvPolynomial σ k) (v : σ)
    (hDim : ringKrullDim (MvPolynomial σ k ⧸ Ideal.span (Set.range f)) ≤ (n : WithBot ℕ∞)) :
    let l := fun j ↦ mixedSliceLinearForm (k := k) blocks profile (c j) j
    let cuts := projectionGraphCuts f l
    let K := FractionRing (MvPolynomial (Fin n) k)
    let I := Ideal.span (Set.range (fun j ↦ parameterFibreEquation (K := K) (cuts j)))
    let C := MvPolynomial σ K ⧸ I
    haveI : Module.Finite K C := moduleFinite_projectionGraphCuts f l hDim
    HasWholeFibreEliminantBounds (K := K) cuts v := by
  intro l cuts K I C
  let : Module.Finite K C := moduleFinite_projectionGraphCuts f l hDim
  exact exists_wholeFibre_eliminant_of_finite_cuts (K := K) cuts v

/-- Bounds for a primitive polynomial representing the full affine fibre.
A single choice of shifted input equations controls its parameter degrees,
all weighted degrees, and its coefficient height over the ground field. -/
def HasMixedSlicePolynomialBounds [NumberField k] [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    (f : ι → MvPolynomial σ k) (l : Fin n → MvPolynomial σ k) (B : Fin n → ℕ) (v : σ)
    (hDim : ringKrullDim (MvPolynomial σ k ⧸ Ideal.span (Set.range f)) ≤ (n : WithBot ℕ∞)) : Prop :=
    let cuts := projectionGraphCuts f l
    let K := FractionRing (MvPolynomial (Fin n) k)
    let I := Ideal.span (Set.range (fun j ↦ parameterFibreEquation (K := K) (cuts j)))
    let C := MvPolynomial σ K ⧸ I
    haveI : Module.Finite K C := moduleFinite_projectionGraphCuts f l hDim
    ∃ (H : MvPolynomial (Fin (n+1)) k) (s : Finset ((ι ⊕ Fin n) × (σ →₀ ℕ)))
      (d : Finset (σ →₀ ℕ)) (row : (s ⊕ d) ↪ (σ →₀ ℕ)),
      let P := projectionColumnEquations cuts v s d
      let shift := Sum.elim (fun t : s ↦ t.val.2) (fun j : d ↦ j.val)
      let count : Fin (n+1) → ℕ := fun j ↦ Fin.cases (motive := fun _ ↦ ℕ) d.card (fun j ↦ ∑ t : s, if t.val.1 = Sum.inr j then 1 else 0) j
      ((finSuccEquiv k n) H).IsPrimitive ∧ Associated (normVariableMap (K := K) H)
        (Algebra.lsmul K K C (Ideal.Quotient.mk I (X v))).charpoly ∧
      (∀ j, H.degreeOf j ≤ count j) ∧
      (∀ w : Fin (n+1) → ℕ, H.weightedTotalDegree w ≤ ∑ j, count j * w j) ∧
      (∀ (u : σ → ℕ) (w : Fin (n+1) → ℕ), H.weightedTotalDegree w ≤
        (∑ j, ((P j).weightedTotalDegree (Sum.elim u w) + Finsupp.weight u (shift j))) -
          ∑ i, Finsupp.weight u (row i)) ∧
      H.logHeight ≤ (∑ t : s, Sum.elim (fun i ↦ (f i).logHeight)
        (fun j ↦ totalWeight k * Real.log (B j)) t.val.1) +
        totalWeight k * (∑ j, Real.log #(P j).support) +
        Module.finrank ℚ k * (2 * ∑ j, count j : ℕ) * Real.log 2

/-- Simultaneous bounds on the primitive whole-fibre polynomial itself.
For each projection parameter only occurrences of its own graph equation
count. The correction for extracting the primitive factor uses these
same counts and the number of norm columns. -/
theorem exists_mixedSlice_polynomial_bounds
    [NumberField k] [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    {β : Type*} (blocks : σ → β) (profile : Fin n → β) (c : Fin n → σ → ℕ)
    (B : Fin n → ℕ) (hB : ∀ j, 1 ≤ B j) (hc : ∀ j, ∑ i, c j i ≤ B j)
    (f : ι → MvPolynomial σ k) (v : σ)
    (hDim : ringKrullDim (MvPolynomial σ k ⧸ Ideal.span (Set.range f)) ≤ (n : WithBot ℕ∞)) :
    let l := fun j ↦ mixedSliceLinearForm (k := k) blocks profile (c j) j
    HasMixedSlicePolynomialBounds f l B v hDim := by
  classical
  intro l
  unfold HasMixedSlicePolynomialBounds
  intro cuts K I C
  let : Module.Finite K C := moduleFinite_projectionGraphCuts f l hDim
  let a := Ideal.Quotient.mk I (X v)
  let χ := (Algebra.lsmul K K C a).charpoly
  have hn : χ ≠ 0 := (LinearMap.charpoly_monic _).ne_zero
  obtain ⟨_, H, _, hprim, _, hmodel, _⟩ := exists_primitive_models_with_degree_height
    k K (n := n) χ χ hn hn 1 (by simp)
  have hχ : Associated (normVariableMap (K := K) H) χ := hmodel
  obtain ⟨s, d, row, hDχ, hweight, hheight, hfactor⟩ :=
    exists_mixedGraph_wholeFibre_bound blocks profile c f v hDim
  refine ⟨H, s, d, row, ?_⟩
  intro P shift count
  let D := (macaulayMatrix P row shift).det
  have hD : D ≠ 0 := by
    intro he
    apply hn
    have hh : Associated (normVariableMap (K := K) D) χ := hDχ
    simpa [he] using hh.dvd
  have hH : H ≠ 0 := fun he ↦ hprim.ne_zero (by simp [he])
  have hd : H ^ 1 ∣ D := by simpa using (hfactor H hprim hχ).1
  have hw (w : Fin (n+1) → ℕ) : H.weightedTotalDegree w ≤ D.weightedTotalDegree w := by
    simpa using weighted_degree_factor_with_multiplicity w H D 1 hH hD hd
  have hcounts (j : Fin (n+1)) : D.degreeOf j ≤ count j := by
    refine Fin.cases ?_ (fun i ↦ projectionGraph_det_parameter_degree_le f l v s d row i) j
    change D.degreeOf 0 ≤ d.card
    apply (macaulay_det_degreeOf P row shift 0).trans
    have hl (t : s) : (P (.inl t)).degreeOf (.inr 0) = 0 := by
      by_contra hn
      obtain ⟨i, _, he⟩ := MvPolynomial.mem_vars_rename _ _ (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hn)
      cases i with
      | inl i => cases he
      | inr i => exact Fin.succ_ne_zero i (Sum.inr.inj he)
    have hr (j : d) : (P (.inr j)).degreeOf (.inr 0) ≤ 1 := by
      apply (degreeOf_sub_le _ _ _).trans
      simp [degreeOf_X]
    rw [Fintype.sum_sum_type]
    simp only [hl, Finset.sum_const_zero, zero_add]
    simpa using sum_le_sum (s := Finset.univ) (fun i _ ↦ hr i)
  have hdeg (j : Fin (n+1)) : H.degreeOf j ≤ count j := by
    have hh := hw (Pi.single j 1)
    simp only [weightedTotalDegree_piSingle] at hh
    exact hh.trans (hcounts j)
  refine ⟨hprim, hχ, hdeg, ?_, fun u w ↦ (hw w).trans (hweight u w), ?_⟩
  · intro w
    apply Finset.sup_le
    intro e he
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    exact sum_le_sum (fun j _ ↦ Nat.mul_le_mul_right _ ((le_degreeOf_of_mem_support j he).trans (hdeg j)))
  · have hh := factor_height_with_multiplicity_le_partial_degrees H D hH hD hd
    rw [Nat.cast_one, one_mul] at hh
    apply hh.trans
    have hc' := projectionGraph_det_equation_heights blocks profile c f v s d B hB hc
    gcongr
    · exact hheight.trans (add_le_add_left hc' _)
    · exact hcounts _

end GonalityDensity

#print axioms GonalityDensity.moduleFinite_projectionGraphCuts

#print axioms GonalityDensity.exists_mixedGraph_wholeFibre_bound

#print axioms GonalityDensity.mixedSliceGraphRow_logHeight_le

#print axioms GonalityDensity.exists_projectionGraph_tensorEquiv

#print axioms GonalityDensity.projectionGraph_det_parameter_degree_le

#print axioms GonalityDensity.projectionGraph_det_equation_heights

#print axioms GonalityDensity.exists_mixedSlice_polynomial_bounds
