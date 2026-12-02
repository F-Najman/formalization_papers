import IgusaTowerGonality

/-!
# A pole bound for a prime-level modular function

The function suggested by the Tate uniformization is
`(x(P) - x(Q)) / (x(P) - x(2P))`, where `(P,Q)` is the full marking.
The calculation here bounds the sum of its cusp pole orders from the proposed
individual bounds. It uses no genus or Brill–Noether input.
-/

open TauCeti IgusaGonality

namespace IgusaTameGenus

/-- Distance to zero for a residue already represented in `[0,ell)`. -/
def cuspDistance (ell b : ℕ) : ℕ := min b (ell - b)

/-- A bound for the pole at the cusp with row `(a,b)`, where `1 ≤ a ≤ ell/2`. -/
def cuspPoleBound (ell a b : ℕ) : ℕ :=
  (min a (ell - 2 * a)) - cuspDistance ell b

/-- Sum of row bounds after summing over the second cusp coordinate. -/
def primePoleBudget (ell : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (ell / 2), (min (i + 1) (ell - 2 * (i + 1))) ^ 2

private theorem sum_truncated_sub_succ {s m : ℕ} (h : s ≤ m) :
    ∑ i ∈ Finset.range m, (s - (i + 1)) = ∑ i ∈ Finset.range s, i := by
  calc
    _ = (∑ i ∈ Finset.range s, (s - (i + 1))) +
        ∑ i ∈ Finset.range (m - s), (s - (s + i + 1)) := by
      conv_lhs => rw [show m = s + (m - s) by omega, Finset.sum_range_add]
    _ = _ := by
      have hzero : (∑ i ∈ Finset.range (m - s), (s - (s + i + 1))) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        omega
      rw [hzero, add_zero, ← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      omega

/-- Summing the pole bound over all representatives of the second cusp coordinate. -/
theorem sum_cuspPoleBound {m a : ℕ} (ha : a ≤ m) :
    ∑ b ∈ Finset.range (2 * m + 1), cuspPoleBound (2 * m + 1) a b =
      (min a (2 * m + 1 - 2 * a)) ^ 2 := by
  let s := min a (2 * m + 1 - 2 * a)
  have hs : s ≤ m := (min_le_left _ _).trans ha
  change (∑ b ∈ Finset.range (2 * m + 1), (s - cuspDistance (2 * m + 1) b)) = s ^ 2
  rw [show 2 * m + 1 = (m + 1) + m by omega, Finset.sum_range_add]
  have hfirst :
      ∑ b ∈ Finset.range (m + 1), (s - cuspDistance (m + 1 + m) b) =
        ∑ b ∈ Finset.range (m + 1), (s - b) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' := Finset.mem_range.mp hb
    unfold cuspDistance
    rw [min_eq_left (by omega)]
  have hlast :
      ∑ b ∈ Finset.range m, (s - cuspDistance (m + 1 + m) (m + 1 + b)) =
        ∑ b ∈ Finset.range m, (s - (b + 1)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' := Finset.mem_range.mp hb
    unfold cuspDistance
    rw [min_eq_right (by omega)]
    omega
  rw [hfirst, hlast, Finset.sum_range_succ']
  simp only [Nat.sub_zero]
  rw [sum_truncated_sub_succ hs]
  have hsum := Finset.sum_range_id_mul_two s
  have hpoly : s * (s - 1) + s = s ^ 2 := by
    cases s <;> simp [pow_two, Nat.mul_add, Nat.add_comm]
  omega

private theorem sum_square_succ (n : ℕ) :
    6 * (∑ i ∈ Finset.range n, (i + 1) ^ 2) = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

private theorem sum_square_odd (n : ℕ) :
    3 * (∑ i ∈ Finset.range n, (2 * i + 1) ^ 2) + n = 4 * n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add]
    calc
      _ = (3 * (∑ i ∈ Finset.range n, (2 * i + 1) ^ 2) + n) + (3 * (2 * n + 1) ^ 2 + 1) := by ring
      _ = _ := by rw [ih]; ring

private theorem primePoleBudget_six_mul_add_one (n : ℕ) :
    primePoleBudget (6 * n + 1) = 4 * n ^ 3 + 2 * n ^ 2 := by
  have hm : (6 * n + 1) / 2 = 2 * n + n := by omega
  unfold primePoleBudget
  rw [hm, Finset.sum_range_add]
  have hfirst :
      ∑ i ∈ Finset.range (2 * n), (min (i + 1) (6 * n + 1 - 2 * (i + 1))) ^ 2 =
        ∑ i ∈ Finset.range (2 * n), (i + 1) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [min_eq_left (by omega)]
  have hlast :
      ∑ i ∈ Finset.range n, (min (2 * n + i + 1) (6 * n + 1 - 2 * (2 * n + i + 1))) ^ 2 =
        ∑ i ∈ Finset.range n, (2 * i + 1) ^ 2 := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [min_eq_right (by omega)]
    congr 1
    omega
  rw [hfirst, hlast]
  have hsq := sum_square_succ (2 * n)
  have hodd := sum_square_odd n
  nlinarith only [hsq, hodd]

private theorem primePoleBudget_six_mul_sub_one {n : ℕ} (hn : 0 < n) :
    primePoleBudget (6 * n - 1) = 4 * n ^ 3 - 2 * n ^ 2 := by
  have hm : (6 * n - 1) / 2 = (2 * n - 1) + n := by omega
  unfold primePoleBudget
  rw [hm, Finset.sum_range_add]
  have hfirst :
      ∑ i ∈ Finset.range (2 * n - 1), (min (i + 1) (6 * n - 1 - 2 * (i + 1))) ^ 2 =
        ∑ i ∈ Finset.range (2 * n - 1), (i + 1) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [min_eq_left (by omega)]
  have hlast :
      ∑ i ∈ Finset.range n, (min (2 * n - 1 + i + 1) (6 * n - 1 - 2 * (2 * n - 1 + i + 1))) ^ 2 =
        ∑ i ∈ Finset.range n, (2 * i + 1) ^ 2 := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [min_eq_right (by omega)]
    congr 1
    omega
  rw [hfirst, hlast]
  let a := ∑ i ∈ Finset.range (2 * n - 1), (i + 1) ^ 2
  let b := ∑ i ∈ Finset.range n, (2 * i + 1) ^ 2
  change a + b = _
  have hsq : 6 * (a : ℤ) = (2 * (n : ℤ) - 1) * (2 * n) * (4 * n - 1) := by
    have hh := congrArg (fun m : ℕ => (m : ℤ)) (sum_square_succ (2 * n - 1))
    change (↑(6 * a) : ℤ) = _ at hh
    have ha : 1 ≤ 2 * n := by omega
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_sub ha] at hh
    nlinarith only [hh]
  have hodd : 3 * (b : ℤ) + (n : ℤ) = 4 * (n : ℤ) ^ 3 := by
    exact_mod_cast sum_square_odd n
  have h : ((a + b : ℕ) : ℤ) + 2 * (n : ℤ) ^ 2 = 4 * (n : ℤ) ^ 3 := by
    push_cast
    nlinarith only [hsq, hodd]
  have hh : a + b + 2 * n ^ 2 = 4 * n ^ 3 := by exact_mod_cast h
  omega

/-- For any prime at least seven, the proposed Tate cusp pole budget is strictly below
the principal index divided by 24. -/
theorem twentyFour_mul_primePoleBudget_lt_principalIndex {ell : ℕ}
    (hprime : ell.Prime) (hell : 7 ≤ ell) :
    24 * primePoleBudget ell < principalIndex ell := by
  let : Fact ell.Prime := ⟨hprime⟩
  have hidx := two_mul_principalIndex_eq_card_SL (N := ell) (by omega)
  rw [natCard_SL_fin_two_zmod] at hidx
  change 2 * principalIndex ell = ell * (ell ^ 2 - 1) at hidx
  have h2 : ell % 2 = 1 := by
    have hnd : ¬ 2 ∣ ell := fun hd => by
      have := (Nat.dvd_prime hprime).mp hd
      omega
    have hm : ell % 2 ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    omega
  have h3 : ell % 3 ≠ 0 := fun h => by
    have hd := (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero h : 3 ∣ ell)
    omega
  have hcases : ell % 6 = 1 ∨ ell % 6 = 5 := by omega
  rcases hcases with hmod | hmod
  · obtain ⟨n, rfl⟩ : ∃ n, ell = 6 * n + 1 := ⟨ell / 6, by omega⟩
    rw [primePoleBudget_six_mul_add_one]
    have hn : (1 : ℤ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hnn : 0 < (n : ℤ) ^ 2 := by positivity
    have hi := congrArg (fun m : ℕ => (m : ℤ)) hidx
    have hpow : 1 ≤ (6 * n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_sub hpow] at hi
    exact_mod_cast (show 24 * (4 * (n : ℤ) ^ 3 + 2 * (n : ℤ) ^ 2) <
      (principalIndex (6 * n + 1) : ℤ) by nlinarith only [hi, hnn, mul_pos hnn (lt_of_lt_of_le zero_lt_one hn)])
  · obtain ⟨n, hn, rfl⟩ : ∃ n, 0 < n ∧ ell = 6 * n - 1 :=
      ⟨ell / 6 + 1, by omega, by omega⟩
    rw [primePoleBudget_six_mul_sub_one hn]
    have hnz : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have hn6 : 1 ≤ 6 * n := by omega
    have hpow : 2 * n ^ 2 ≤ 4 * n ^ 3 := by
      have hi := Nat.mul_le_mul_right (2 * n ^ 2) (show 1 ≤ 2 * n by omega)
      convert hi using 1 <;> ring
    have hi := congrArg (fun m : ℕ => (m : ℤ)) hidx
    have hidxPow : 1 ≤ (6 * n - 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_sub hn6, Nat.cast_sub hidxPow] at hi
    have hnn : 0 < (n : ℤ) ^ 2 := by positivity
    have hpoly : 0 < 24 * (n : ℤ) ^ 2 * (2 * n - 1) :=
      mul_pos (mul_pos (by decide) hnn) (by linarith only [hnz])
    have hcast : 24 * ((4 * n ^ 3 - 2 * n ^ 2 : ℕ) : ℤ) <
        (principalIndex (6 * n - 1) : ℤ) := by
      push_cast [Nat.cast_sub hpow]
      nlinarith only [hi, hpoly]
    exact_mod_cast hcast

#print axioms twentyFour_mul_primePoleBudget_lt_principalIndex

end IgusaTameGenus
