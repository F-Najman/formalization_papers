import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/-!
# The Deuring polynomial for the Legendre family

The coefficients of the polynomial are the squares of the binomial
coefficients of order `m = (p - 1) / 2` in characteristic `p`.
-/

open Polynomial
open scoped BigOperators

namespace IgusaPrincipalMass

/-- The Deuring polynomial with binomial index `m`. -/
noncomputable def deuringPolynomial (K : Type*) [CommRing K] (m : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (m + 1), C ((Nat.choose m i : K) ^ 2) * X ^ i

section Coefficients

variable {K : Type*} [CommRing K] (m : ℕ)

@[simp]
theorem coeff_deuringPolynomial (i : ℕ) :
    (deuringPolynomial K m).coeff i = (Nat.choose m i : K) ^ 2 := by
  classical
  by_cases hi : i ≤ m
  · rw [deuringPolynomial, finsetSum_coeff, Finset.sum_eq_single i]
    · simp only [coeff_C_mul_X_pow, ite_true]
    · intro j _ hj
      simp only [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hj)]
    · simp [hi]
  · have hlt : m < i := Nat.lt_of_not_ge hi
    rw [deuringPolynomial, finsetSum_coeff, Finset.sum_eq_zero]
    · simp [Nat.choose_eq_zero_of_lt hlt]
    · intro j hj
      have hji : j ≠ i := ne_of_lt ((Finset.mem_range_succ_iff.mp hj).trans_lt hlt)
      simp only [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hji)]

@[simp]
theorem natDegree_deuringPolynomial [Nontrivial K] : (deuringPolynomial K m).natDegree = m := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
      simp [Nat.choose_eq_zero_of_lt hi]
  · simp

@[simp]
theorem deuringPolynomial_eval_zero : (deuringPolynomial K m).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_deuringPolynomial, Nat.choose_zero_right, Nat.cast_one, one_pow]

@[simp]
theorem deuringPolynomial_eval_one :
    (deuringPolynomial K m).eval 1 = ((2 * m).choose m : K) := by
  simp only [deuringPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  rw [← Nat.sum_range_choose_sq, Nat.cast_sum]
  simp only [Nat.cast_pow]

private theorem deuringCoeff_step (k : ℕ) :
    ((k : K) + 1) ^ 2 * (deuringPolynomial K m).coeff (k + 1) =
      ((m : K) - k) ^ 2 * (deuringPolynomial K m).coeff k := by
  by_cases hk : k ≤ m
  · have h : (Nat.choose m (k + 1) : K) * ((k : K) + 1) =
        (Nat.choose m k : K) * ((m : K) - k) := by
      have h := congrArg (fun t : ℕ ↦ (t : K)) (Nat.choose_succ_right_eq m k)
      change ((m.choose (k + 1) * (k + 1) : ℕ) : K) =
        ((m.choose k * (m - k) : ℕ) : K) at h
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] using h
    simp only [coeff_deuringPolynomial]
    have hh := congrArg (fun x : K ↦ x ^ 2) h
    change ((Nat.choose m (k + 1) : K) * ((k : K) + 1)) ^ 2 =
      ((Nat.choose m k : K) * ((m : K) - k)) ^ 2 at hh
    rw [mul_pow, mul_pow] at hh
    simpa only [mul_comm] using hh
  · have hlt : m < k := Nat.lt_of_not_ge hk
    simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (hlt.trans (Nat.lt_succ_self _))]

private noncomputable def deuringA (K : Type*) [CommRing K] : K[X] := X - X * X

private noncomputable def deuringB (m k : ℕ) : K[X] :=
  C ((k : K) + 1) + C (2 * ((m : K) - k) - 1) * X

private noncomputable def deuringC (m k : ℕ) : K[X] := C (((m : K) - k) ^ 2)

/-- The hypergeometric differential equation of the Deuring polynomial, over any commutative
coefficient ring. -/
theorem deuringPolynomial_ode :
    deuringA K * (deuringPolynomial K m).derivative.derivative +
      deuringB m 0 * (deuringPolynomial K m).derivative -
      deuringC m 0 * deuringPolynomial K m = 0 := by
  rw [deuringA, deuringB, deuringC, sub_mul, add_mul, mul_assoc, mul_assoc]
  simp only [Nat.cast_zero, sub_zero, zero_add, C_1, one_mul]
  ext k
  rcases k with _ | _ | k
  · have h := deuringCoeff_step (K := K) m 0
    simp only [Nat.cast_zero, zero_add, one_pow, one_mul, sub_zero] at h
    simp only [coeff_sub, coeff_add, coeff_zero, coeff_X_mul_zero, coeff_C_mul, coeff_derivative,
      Nat.cast_zero, zero_add, mul_one, sub_self, mul_zero, add_zero]
    exact sub_eq_zero.mpr h
  · have h := deuringCoeff_step (K := K) m 1
    simp only [Nat.cast_one] at h
    simp only [coeff_sub, coeff_add, coeff_zero, coeff_X_mul, coeff_X_mul_zero, coeff_C_mul,
      coeff_derivative, Nat.cast_zero, Nat.cast_one, zero_add, mul_one, sub_zero,
      Nat.reduceAdd]
    linear_combination h
  · have h := deuringCoeff_step (K := K) m (k + 2)
    simp only [Nat.cast_add, Nat.cast_ofNat] at h
    simp only [coeff_sub, coeff_add, coeff_zero, coeff_X_mul, coeff_C_mul,
      coeff_derivative, Nat.cast_add, Nat.cast_one]
    linear_combination h

private theorem derivative_deuringA_add_deuringB (n : ℕ) :
    (deuringA K).derivative + deuringB m n = deuringB m (n + 1) := by
  simp only [deuringA, deuringB, derivative_mul, derivative_X, one_mul, mul_one, Nat.cast_add, Nat.cast_one,
    map_add, map_sub, map_mul, map_one, map_ofNat]
  ring

private theorem deuringC_sub_derivative_deuringB (n : ℕ) :
    deuringC m n - ((deuringB m n : K[X]).derivative) = deuringC m (n + 1) := by
  simp only [deuringC, deuringB, derivative_add, derivative_mul, derivative_X, derivative_C,
    zero_mul, mul_one, zero_add, ← map_sub]
  congr 1
  push_cast
  ring

private theorem derivative_deuring_ode (n : ℕ) :
    deuringA K * (derivative^[n + 2] (deuringPolynomial K m)) +
      deuringB m n * (derivative^[n + 1] (deuringPolynomial K m)) -
      deuringC m n * (derivative^[n] (deuringPolynomial K m)) = 0 := by
  induction n with
  | zero => exact deuringPolynomial_ode m
  | succ n ih =>
    have hd := congrArg derivative ih
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_zero,
      show (deuringC m n : K[X]).derivative = 0 by apply derivative_C,
      zero_mul, zero_add, ← Function.iterate_succ_apply'] at hd
    rw [← derivative_deuringA_add_deuringB (K := K) m n, ← deuringC_sub_derivative_deuringB m n]
    linear_combination hd

end Coefficients

section Roots

variable {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : p.Prime) {m : ℕ} (hm : 2 * m < p)

include hp in
private theorem natCast_factorial_ne_zero {n : ℕ} (hn : n < p) : (n.factorial : K) ≠ 0 := by
  intro h
  exact (not_le_of_gt hn) ((Nat.Prime.dvd_factorial (n := n) hp).mp
    ((CharP.cast_eq_zero_iff K p _).mp h))

include hp hm in
theorem deuringPolynomial_eval_one_ne_zero :
    (deuringPolynomial K m).eval 1 ≠ 0 := by
  rw [deuringPolynomial_eval_one]
  intro hz
  have hd : p ∣ (2 * m).choose m := (CharP.cast_eq_zero_iff K p _).mp hz
  have hchoose : (2 * m).choose m ∣ (2 * m).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega), mul_assoc]
    exact dvd_mul_right _ _
  exact (not_le_of_gt hm) ((Nat.Prime.dvd_factorial hp).mp (hd.trans hchoose))

include hp hm in
/-- Each geometric root of the Deuring polynomial is simple. -/
theorem deuringPolynomial_eval_derivative_ne_zero {a : K}
    (ha : (deuringPolynomial K m).eval a = 0) :
    (deuringPolynomial K m).derivative.eval a ≠ 0 := by
  intro ha'
  have ha₀ : a ≠ 0 := by
    rintro rfl
    rw [deuringPolynomial_eval_zero] at ha
    exact one_ne_zero ha
  have ha₁ : a ≠ 1 := by
    rintro rfl
    exact deuringPolynomial_eval_one_ne_zero hp hm ha
  have hA : (deuringA K).eval a ≠ 0 := by
    have he : (deuringA K).eval a = a * (1 - a) := by
      simp only [deuringA, eval_sub, eval_mul, eval_X]
      ring
    rw [he]
    exact mul_ne_zero ha₀ (sub_ne_zero.mpr ha₁.symm)
  have hall (n : ℕ) :
      (derivative^[n] (deuringPolynomial K m)).eval a = 0 ∧
        (derivative^[n + 1] (deuringPolynomial K m)).eval a = 0 := by
    induction n with
    | zero => exact ⟨ha, ha'⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hh := congrArg (eval a) (derivative_deuring_ode (K := K) m n)
      simp only [eval_sub, eval_add, eval_mul, eval_zero, ih.1, ih.2, mul_zero,
        add_zero, sub_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left hA
  have hdeg : (derivative^[m] (deuringPolynomial K m)).natDegree ≤ 0 :=
    (natDegree_iterate_derivative _ _).trans (by simp)
  have hval : derivative^[m] (deuringPolynomial K m) = C (m.factorial : K) := by
    refine (eq_C_of_natDegree_le_zero hdeg).trans (congrArg C ?_)
    rw [coeff_iterate_derivative, zero_add, Nat.descFactorial_self, coeff_deuringPolynomial,
      Nat.choose_self, Nat.cast_one, one_pow, nsmul_eq_mul, mul_one]
  have h := (hall m).1
  rw [hval, eval_C] at h
  exact natCast_factorial_ne_zero hp (by omega : m < p) h

end Roots

section Separable

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field, nonvanishing of the derivative at each root implies
separability. -/
theorem separable_of_eval_derivative_ne_zero (f : K[X])
    (hf : ∀ a : K, f.eval a = 0 → f.derivative.eval a ≠ 0) : f.Separable := by
  classical
  rw [separable_def, ← gcd_isUnit_iff]
  let g := gcd f f.derivative
  change IsUnit g
  by_contra hg
  have hdegree : g.degree ≠ 0 := fun h ↦ hg (isUnit_iff_degree_eq_zero.mpr h)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root g hdegree
  change g.eval a = 0 at ha
  obtain ⟨r, hr⟩ := gcd_dvd_left f f.derivative
  obtain ⟨s, hs⟩ := gcd_dvd_right f f.derivative
  have h : f.eval a = 0 := by rw [hr, eval_mul, ha, zero_mul]
  have h' : f.derivative.eval a = 0 := by rw [hs, eval_mul, ha, zero_mul]
  exact hf a h h'

/-- The distinct root set of a separable polynomial over an algebraically closed field has
cardinality equal to the degree. -/
theorem card_evalRoots_of_separable (f : K[X]) (hf : f.Separable) :
    Nat.card {a : K // f.eval a = 0} = f.natDegree := by
  classical
  let e : {a : K // f.eval a = 0} ≃ f.roots.toFinset :=
    Equiv.subtypeEquivRight fun a ↦ by
      simp only [Multiset.mem_toFinset, mem_roots hf.ne_zero, IsRoot.def]
  rw [Nat.card_congr e, Nat.card_eq_finsetCard, Multiset.toFinset_card_of_nodup (nodup_roots hf),
    IsAlgClosed.card_roots_eq_natDegree]

variable {p : ℕ} [CharP K p] (hp : p.Prime) {m : ℕ} (hm : 2 * m < p)
include hp hm

theorem separable_deuringPolynomial : (deuringPolynomial K m).Separable :=
  separable_of_eval_derivative_ne_zero _ fun _ h ↦ deuringPolynomial_eval_derivative_ne_zero hp hm h

/-- The geometric Deuring root set has cardinality `m`. -/
theorem card_deuringRoots :
    Nat.card {a : K // (deuringPolynomial K m).eval a = 0} = m :=
  (card_evalRoots_of_separable _ (separable_deuringPolynomial (K := K) hp hm)).trans
    (natDegree_deuringPolynomial m)

#print axioms card_deuringRoots

end Separable

end IgusaPrincipalMass
