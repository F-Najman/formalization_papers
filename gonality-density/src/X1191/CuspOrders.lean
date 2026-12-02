import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! The integral arithmetic in Corollary 4.3 at level 191. The variable cusp
and generator indices both run in cyclic order, with index i representing
the class of 2^i modulo sign. -/

namespace X1191.CuspOrders

abbrev Idx := Fin 95
abbrev Vector := Idx → ℤ

def residue (i : Idx) : ℕ := 2 ^ i.val % 191

/-- The paper labels its generators H₁,…,H₉₅ using these representatives. -/
def label (i : Idx) : ℕ := min (residue i) (191 - residue i)

def weight (i : Idx) : ℤ := (label i : ℤ) ^ 2

/-- 12p times the Bernoulli cusp matrix entry at the residue of 2^i. -/
def kernel (i : Idx) : ℤ :=
  let r : ℤ := (2 ^ i.val % 191 : ℕ)
  6 * r * (r - 191) + 191 ^ 2

def scaledOrder (e : Vector) (c : Idx) : ℤ := ∑ k, kernel (c + k) * e k

def orderAt (e : Vector) (c : Idx) : ℤ := scaledOrder e c / 2292

/-- The two exponent congruences in Theorem 4.1, with the common cusp order s. -/
def Admissible (e : Vector) (s : ℤ) : Prop :=
  (∑ k, e k) = 12 * s ∧ 191 ∣ ∑ k, weight k * e k

def degree (e : Vector) (s : ℤ) : ℤ := (∑ c, max (orderAt e c) 0) + 95 * max s 0

set_option maxRecDepth 100000 in
theorem labels_cover : ∀ k : Fin 95, ∃ i : Idx, label i = k.val + 1 := by decide +kernel

private theorem kernel_mod_twelve : ∀ i : Idx, kernel i ≡ 1 [ZMOD 12] := by decide +kernel

set_option maxRecDepth 100000 in
private theorem kernel_mod_prime : ∀ c k : Idx,
    kernel (c + k) ≡ 6 * weight c * weight k [ZMOD 191] := by decide +kernel

/-- Integrality of every cusp order follows from the two congruences. -/
theorem scaledOrder_eq (e : Vector) (s : ℤ) (h : Admissible e s) (c : Idx) :
    scaledOrder e c = 2292 * orderAt e c := by
  obtain ⟨hs, hw⟩ := h
  have ha : scaledOrder e c ≡ (∑ k, e k) [ZMOD 12] :=
    Int.ModEq.sum fun k _ ↦ by simpa using (kernel_mod_twelve (c+k)).mul_right (e k)
  have hb : scaledOrder e c ≡ (6 * weight c) * ∑ k, weight k * e k [ZMOD 191] := by
    unfold scaledOrder
    rw [Finset.mul_sum]
    exact Int.ModEq.sum fun k _ ↦ by
      simpa only [mul_assoc] using (kernel_mod_prime c k).mul_right (e k)
  have h12 : 12 ∣ scaledOrder e c := by
    rw [Int.dvd_iff_emod_eq_zero, show scaledOrder e c % 12 = _ from ha, hs]
    simp
  have h191 : 191 ∣ scaledOrder e c := by
    rw [Int.dvd_iff_emod_eq_zero, show scaledOrder e c % 191 = _ from hb]
    exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right hw _)
  have hd : 2292 ∣ scaledOrder e c :=
    (show IsCoprime (12 : ℤ) 191 by norm_num [Int.isCoprime_iff_gcd_eq_one]).mul_dvd h12 h191
  exact (Int.mul_ediv_cancel' hd).symm

private theorem kernel_sum : (∑ i : Idx, kernel i) = -18145 := by decide +kernel

/-- All 190 orders add to zero, proved directly from the Bernoulli matrix. -/
theorem sum_orders (e : Vector) (s : ℤ) (h : Admissible e s) :
    (∑ c, orderAt e c) = -95 * s := by
  have hcol (k : Idx) : (∑ c, kernel (c + k)) = -18145 :=
    (Equiv.sum_comp (Equiv.addRight k) kernel).trans kernel_sum
  have htotal : (∑ c, scaledOrder e c) = -18145 * (12 * s) := by
    unfold scaledOrder
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol]
    rw [← Finset.mul_sum, h.1]
  simp_rw [scaledOrder_eq e s h] at htotal
  rw [← Finset.mul_sum] at htotal
  omega

/-- Exponent vector of H₄H₇/(H₁H₈). -/
def witness (k : Idx) : ℤ :=
  if label k = 4 ∨ label k = 7 then 1 else if label k = 1 ∨ label k = 8 then -1 else 0

theorem witness_admissible : Admissible witness 0 := by
  constructor
  · decide +kernel
  · exact ⟨0, by decide +kernel⟩

set_option maxRecDepth 100000 in
/-- Exact arithmetic for the degree-478 example in the introduction. -/
theorem witness_degree : degree witness 0 = 478 := by decide +kernel

#print axioms scaledOrder_eq
#print axioms sum_orders
#print axioms witness_admissible
#print axioms witness_degree
end X1191.CuspOrders
