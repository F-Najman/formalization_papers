import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Coordinates

/-!
# Tate coordinates in a closed subring

In a complete normed field, both one-sided tails of a Tate coordinate stay in
any closed subring containing the period, the marking parameter, and its
quotient into the period. This uses geometric series inside the subring and
also applies when the marking parameter is a root of unity of norm one.
-/

open TauCeti

namespace NajmanSupersingular.YOneModel

noncomputable section

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable (S : Subring K) (hS : IsClosed (S : Set K))

omit [CompleteSpace K] [IsUltrametricDist K] in
include hS in
private theorem one_sub_inv_mem (w : K) (hw : w ∈ S) (hn : ‖w‖ < 1) :
    (1 - w)⁻¹ ∈ S := by
  rw [← tsum_geometric_of_norm_lt_one hn]
  exact tsum_mem (s := S.toAddSubmonoid) hS (fun n ↦ S.pow_mem hw n)

omit [CompleteSpace K] [IsUltrametricDist K] in
include hS in
private theorem small_quotient_mem (w : K) (hw : w ∈ S) (hn : ‖w‖ < 1) (a b : ℕ) :
    w ^ a / (1 - w) ^ b ∈ S := by
  rw [div_eq_mul_inv, ← inv_pow]
  exact S.mul_mem (S.pow_mem hw a) (S.pow_mem (one_sub_inv_mem S hS w hw hn) b)

include hS in
omit [CompleteSpace K] [IsUltrametricDist K] in
private theorem tateDivisorSum_mem (q : K) (hq : q ∈ S) (k : ℕ) :
    divisorSumAt k q ∈ S := by
  rw [divisorSumAt_def]
  refine tsum_mem (s := S.toAddSubmonoid) hS (fun n ↦ ?_)
  exact S.mul_mem (intCast_mem S _) (S.pow_mem hq n)

omit [CompleteSpace K] [IsUltrametricDist K] in
private theorem central_quotient_mem (u : K) (hu : u ∈ S) (hi : (1 - u)⁻¹ ∈ S) (a b : ℕ) :
    u ^ a / (1 - u) ^ b ∈ S := by
  rw [div_eq_mul_inv, ← inv_pow]
  exact S.mul_mem (S.pow_mem hu a) (S.pow_mem hi b)

omit [CompleteSpace K] [IsUltrametricDist K] in
include hS in
private theorem pos_tail_mem (q u : K) (hq : q ∈ S) (hu : u ∈ S) (hq₁ : ‖q‖ < 1)
    (hu₁ : ‖u‖ ≤ 1) (a b : ℕ) :
    (∑' n : ℕ, (q ^ (n + 1) * u) ^ a / (1 - q ^ (n + 1) * u) ^ b) ∈ S := by
  refine tsum_mem (s := S.toAddSubmonoid) hS (fun n ↦ ?_)
  apply small_quotient_mem S hS _ (S.mul_mem (S.pow_mem hq _) hu)
  rw [norm_mul, norm_pow]
  have hpow : ‖q‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hq₁ (Nat.succ_ne_zero _)
  exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hu₁).trans_lt hpow

omit [CompleteSpace K] [IsUltrametricDist K] in
include hS in
private theorem neg_tail_mem (q u : K) (hq : q ∈ S) (hv : q * u⁻¹ ∈ S) (hq₁ : ‖q‖ < 1)
    (hv₁ : ‖q * u⁻¹‖ < 1) (a b : ℕ) :
    (∑' n : ℕ, (q ^ (n + 1) * u⁻¹) ^ a / (1 - q ^ (n + 1) * u⁻¹) ^ b) ∈ S := by
  refine tsum_mem (s := S.toAddSubmonoid) hS (fun n ↦ ?_)
  rw [pow_succ, mul_assoc]
  apply small_quotient_mem S hS _ (S.mul_mem (S.pow_mem hq n) hv)
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq₁.le)).trans_lt hv₁

include hS in
/-- The two actual Tate uniformization coordinates are in the subring, including for a
primitive root-of-unity parameter when its difference from one is invertible in the subring. -/
theorem tateUniformization_coordinates_mem_closedSubring
    (q u : Kˣ) (hq₁ : ‖(q : K)‖ < 1)
    (hq : (q : K) ∈ S) (hu : (u : K) ∈ S) (hu₁ : ‖(u : K)‖ ≤ 1)
    (hv : (q : K) * (u : K)⁻¹ ∈ S) (hv₁ : ‖(q : K) * (u : K)⁻¹‖ < 1)
    (hi : (1 - (u : K))⁻¹ ∈ S) :
    tateUniformizationX q u ∈ S ∧ tateUniformizationY q u ∈ S := by
  rw [tateUniformizationX_eq_tsum_nat q hq₁, tateUniformizationY_eq_tsum_nat q hq₁]
  have hx := pos_tail_mem S hS (q : K) (u : K) hq hu hq₁ hu₁ 1 2
  have hy := pos_tail_mem S hS (q : K) (u : K) hq hu hq₁ hu₁ 2 3
  have hx' := neg_tail_mem S hS (q : K) (u : K) hq hv hq₁ hv₁ 1 2
  have hy' := neg_tail_mem S hS (q : K) (u : K) hq hv hq₁ hv₁ 1 3
  simp only [pow_one] at hx hx' hy'
  have hs := tateDivisorSum_mem S hS (q : K) hq 1
  refine ⟨S.sub_mem (S.add_mem (S.add_mem ?_ hx) hx') (S.mul_mem (natCast_mem S 2) hs), ?_⟩
  · simpa using central_quotient_mem S (u : K) hu hi 1 2
  · simp only [neg_div, tsum_neg]
    exact S.add_mem (S.add_mem (S.add_mem (central_quotient_mem S (u : K) hu hi 2 3) hy)
      (S.neg_mem hy')) hs

#print axioms tateUniformization_coordinates_mem_closedSubring

end
end NajmanSupersingular.YOneModel
