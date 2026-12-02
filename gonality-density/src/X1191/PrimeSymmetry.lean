import X1191.PrimeProduct
import Mathlib.Data.ZMod.ValMinAbs

/-! Multiplication modulo sign on the Siegel exponent labels, as in Lemma 4.4. -/
namespace X1191.PrimeSymmetry
open PrimeProduct
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def residue (i : Idx p) : ZMod p := (i.val + 1 : ℕ)

theorem residue_ne_zero (i : Idx p) : residue i ≠ 0 := by
  have hlt : i.val + 1 < p := by have := i.isLt; omega
  exact fun h ↦ Nat.not_dvd_of_pos_of_lt (by omega) hlt ((ZMod.natCast_eq_zero_iff _ _).mp h)

private theorem abs_residue (i : Idx p) : (residue i).valMinAbs.natAbs = i.val + 1 := by
  rw [residue, ZMod.valMinAbs_natCast_of_le_half (by have := i.isLt; omega), Int.natAbs_natCast]

private def index (hp : p ≠ 2) (x : ZMod p) (hx : x ≠ 0) : Idx p :=
  ⟨x.valMinAbs.natAbs - 1, by
    have hb := ZMod.natAbs_valMinAbs_le x
    have hh := (Fact.out : p.Prime).odd_of_ne_two hp
    obtain ⟨a, ha⟩ := hh
    have hn : 0 < x.valMinAbs.natAbs :=
      Int.natAbs_pos.mpr (fun h ↦ hx ((ZMod.valMinAbs_eq_zero _).mp h))
    omega⟩

private theorem residue_index (hp : p ≠ 2) (x : ZMod p) (hx : x ≠ 0) :
    residue (index hp x hx) = x ∨ residue (index hp x hx) = -x := by
  have hn : 0 < x.valMinAbs.natAbs :=
    Int.natAbs_pos.mpr (fun h ↦ hx ((ZMod.valMinAbs_eq_zero _).mp h))
  change (((x.valMinAbs.natAbs - 1 + 1 : ℕ) : ZMod p) = x) ∨ _
  simp only [residue, index, Nat.sub_add_cancel hn, ZMod.natCast_natAbs_valMinAbs]
  split_ifs <;> simp

private theorem eq_of_residue {i j : Idx p}
    (h : residue i = residue j ∨ residue i = -residue j) : i = j := by
  have hh := ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs.mpr h
  rw [abs_residue, abs_residue] at hh
  exact Fin.ext (by omega)

private def act (hp : p ≠ 2) (d : (ZMod p)ˣ) (i : Idx p) : Idx p :=
  index hp (d * residue i) (mul_ne_zero d.ne_zero (residue_ne_zero i))

theorem act_spec (hp : p ≠ 2) (d : (ZMod p)ˣ) (i : Idx p) :
    residue (act hp d i) = d * residue i ∨ residue (act hp d i) = -(d * residue i) :=
  residue_index _ _ _

private theorem act_inverse (hp : p ≠ 2) (d : (ZMod p)ˣ) (i : Idx p) :
    act hp d⁻¹ (act hp d i) = i := by
  apply eq_of_residue
  have hh : (↑d⁻¹ : ZMod p) * ((d : ZMod p) * residue i) = residue i := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  rcases act_spec hp d⁻¹ (act hp d i) with h | h <;>
    rcases act_spec hp d i with h' | h' <;>
    rw [h, h'] <;> simp only [mul_neg, neg_neg, hh, true_or, or_true]

/-- The permutation k ↦ [dk] on the half set of residues. -/
def perm (hp : p ≠ 2) (d : (ZMod p)ˣ) : Idx p ≃ Idx p where
  toFun := act hp d
  invFun := act hp d⁻¹
  left_inv := act_inverse hp d
  right_inv i := by simpa using act_inverse hp d⁻¹ i

theorem perm_spec (hp : p ≠ 2) (d : (ZMod p)ˣ) (i : Idx p) :
    residue (perm hp d i) = d * residue i ∨ residue (perm hp d i) = -(d * residue i) :=
  act_spec hp d i

private theorem square_spec (hp : p ≠ 2) (d : (ZMod p)ˣ) (i : Idx p) :
    residue (perm hp d i)^2 = (d : ZMod p)^2 * residue i^2 := by
  rcases perm_spec hp d i with h | h <;> simp [h, mul_pow]

private theorem quadratic_iff (e : Idx p → ℤ) :
    ((p : ℤ) ∣ ∑ i, ((i.val + 1 : ℕ) : ℤ)^2 * e i) ↔
      ∑ i, residue i^2 * (e i : ZMod p) = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [residue]

/-- Multiplying the labels by d modulo sign preserves both congruences and the common order. -/
theorem admissible_perm (hp : p ≠ 2) (d : (ZMod p)ˣ) {e : Idx p → ℤ} {s : ℤ}
    (he : Admissible p e s) : Admissible p (e ∘ perm hp d) s := by
  refine ⟨((perm hp d).sum_comp e).trans he.1, (quadratic_iff _).mpr ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 d.ne_zero)
  rw [mul_zero, Finset.mul_sum]
  simp only [Function.comp_apply, ← mul_assoc, ← square_spec hp d]
  exact ((perm hp d).sum_comp (fun i ↦ residue i^2 * (e i : ZMod p))).trans ((quadratic_iff e).mp he.2)

theorem admissible_neg {e : Idx p → ℤ} {s : ℤ} (he : Admissible p e s) :
    Admissible p (-e) (-s) := by
  simp only [Admissible, Pi.neg_apply, Finset.sum_neg_distrib, mul_neg, he.1, dvd_neg]
  exact ⟨trivial, he.2⟩

#print axioms admissible_perm
end
end X1191.PrimeSymmetry
