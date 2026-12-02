import DensityMordellLangWeightedJetQuotient
import TauCeti.Data.Finsupp.Weight

/-! # A full-dimensional lattice of low-weight exponents -/

open Finset Finsupp
open scoped ENNReal

namespace GonalityDensity

variable {σ : Type*} [Fintype σ]

/-- A finite threshold and strictly positive reciprocal weights leave finitely
many monomials in the formal jet quotient. -/
theorem finite_lowWeightExponent_reciprocal (r : σ → ℕ) (hr : ∀ i, 0 < r i)
    {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    Finite (LowWeightExponent (fun i ↦ (r i : ℝ≥0∞)⁻¹) t) := by
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt ht
  apply finite_lowWeightExponent_of_box _ _ (fun i ↦ N * r i)
  intro i
  rw [nsmul_eq_mul, Nat.cast_mul, ENNReal.mul_inv_cancel_right
    (by exact_mod_cast (hr i).ne') (ENNReal.natCast_ne_top _)]
  exact hN.le

/-- Fill each unit step of the ordinary simplex with all distinct coordinate
remainders. It yields the product of the coordinate weights times the usual
stars-and-bars count. -/
theorem weightedSimplex_natCard_lower (r : σ → ℕ) (hr : ∀ i, 0 < r i) (m : ℕ) :
    (m + Fintype.card σ).choose (Fintype.card σ) * (∏ i, r i) ≤
      Nat.card (LowWeightExponent (fun i ↦ (r i : ℝ≥0∞)⁻¹)
        ((m + Fintype.card σ + 1 : ℕ) : ℝ≥0∞)) := by
  classical
  have := finite_lowWeightExponent_reciprocal r hr
    (ENNReal.natCast_ne_top (m + Fintype.card σ + 1))
  let A := {b : σ →₀ ℕ // b.degree ≤ m} × (∀ i, Fin (r i))
  let e (a : A) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ r i * a.1.val i + a.2 i)
  have he (a : A) : (e a).weight (fun i ↦ (r i : ℝ≥0∞)⁻¹) <
      ((m + Fintype.card σ + 1 : ℕ) : ℝ≥0∞) := by
    rw [Finsupp.weight_eq_sum]
    have hterm (i : σ) : (e a i) • (r i : ℝ≥0∞)⁻¹ ≤ (a.1.val i : ℝ≥0∞) + 1 := by
      have hr0 : (r i : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hr i).ne'
      have hrTop : (r i : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      simp only [e, Finsupp.equivFunOnFinite_symm_apply_apply, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_mul, add_mul]
      rw [mul_comm (r i : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel hr0 hrTop, mul_one]
      refine add_le_add le_rfl ?_
      rw [← div_eq_mul_inv]
      exact (ENNReal.div_le_div_right (by exact_mod_cast (a.2 i).isLt.le) _).trans_eq
        (ENNReal.div_self hr0 hrTop)
    calc
      _ ≤ ∑ i, ((a.1.val i : ℝ≥0∞) + 1) := sum_le_sum fun i _ ↦ hterm i
      _ ≤ ((m + Fintype.card σ : ℕ) : ℝ≥0∞) := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.cast_add,
          ← Nat.cast_sum, ← Finsupp.degree_eq_sum]
        exact add_le_add (by exact_mod_cast a.1.property) le_rfl
      _ < _ := by exact_mod_cast Nat.lt_succ_self _
  have hInj : Function.Injective e := by
    intro a b hab
    have hi (i : σ) : r i * a.1.val i + a.2 i = r i * b.1.val i + b.2 i :=
      congrFun (congrArg (fun f : σ →₀ ℕ ↦ equivFunOnFinite f) hab) i
    have hrem (i : σ) : a.2 i = b.2 i := by
      apply Fin.ext
      simpa only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (a.2 i).isLt,
        Nat.mod_eq_of_lt (b.2 i).isLt] using congrArg (fun n ↦ n % r i) (hi i)
    apply Prod.ext
    · apply Subtype.ext
      ext i
      exact mul_left_cancel₀ (hr i).ne'
        (Nat.add_right_cancel (by simpa only [hrem i] using hi i))
    · exact funext hrem
  let f : A ↪ LowWeightExponent (fun i ↦ (r i : ℝ≥0∞)⁻¹)
      ((m + Fintype.card σ + 1 : ℕ) : ℝ≥0∞) :=
    ⟨fun a ↦ ⟨e a, he a⟩, fun _ _ hab ↦ hInj (congrArg Subtype.val hab)⟩
  have hc : Nat.card A = (m + Fintype.card σ).choose (Fintype.card σ) * (∏ i, r i) := by
    dsimp [A]
    rw [Nat.card_prod, Finsupp.card_degree_le_eq_choose, Nat.card_eq_fintype_card, Fintype.card_pi]
    simp
  rw [← hc]
  exact Nat.card_le_card_of_injective f f.injective

/-- Quotient and remainder in each coordinate also give an upper count. -/
theorem weightedSimplex_natCard_upper (r : σ → ℕ) (hr : ∀ i, 0 < r i) (m : ℕ)
    {t : ℝ≥0∞} (ht : t ≤ m) :
    Nat.card (LowWeightExponent (fun i ↦ (r i : ℝ≥0∞)⁻¹) t) ≤
      (m + Fintype.card σ).choose (Fintype.card σ) * (∏ i, r i) := by
  classical
  let A := {b : σ →₀ ℕ // b.degree ≤ m} × (∀ i, Fin (r i))
  let T := LowWeightExponent (fun i ↦ (r i : ℝ≥0∞)⁻¹) t
  have := finite_lowWeightExponent_reciprocal r hr (ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) ht)
  let b (a : T) : σ →₀ ℕ := equivFunOnFinite.symm (fun i ↦ a.val i / r i)
  have hb (a : T) : (b a).degree ≤ m := by
    have h : ((b a).degree : ℝ≥0∞) ≤ a.val.weight (fun i ↦ (r i : ℝ≥0∞)⁻¹) := by
      rw [Finsupp.degree_eq_sum, Nat.cast_sum, Finsupp.weight_eq_sum]
      apply Finset.sum_le_sum
      intro i _
      have hrs : (r i : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hr i).ne'
      rw [nsmul_eq_mul, ← div_eq_mul_inv]
      simp only [b, Finsupp.equivFunOnFinite_symm_apply_apply]
      apply (ENNReal.le_div_iff_mul_le (Or.inl hrs) (Or.inl (ENNReal.natCast_ne_top _))).mpr
      rw [← Nat.cast_mul]
      exact_mod_cast Nat.div_mul_le_self (a.val i) (r i)
    exact_mod_cast h.trans (a.property.le.trans ht)
  let f (a : T) : A := ⟨⟨b a, hb a⟩, fun i ↦ ⟨a.val i % r i, Nat.mod_lt _ (hr i)⟩⟩
  have hf : Function.Injective f := by
    intro a a' he
    apply Subtype.ext
    ext i
    have h1 : a.val i / r i = a'.val i / r i := by
      simpa [f, b] using congrArg (fun z : A ↦ z.1.val i) he
    have h2 : a.val i % r i = a'.val i % r i :=
      congrArg (fun z : A ↦ (z.2 i : ℕ)) he
    calc
      a.val i = a.val i % r i + r i * (a.val i / r i) := (Nat.mod_add_div _ _).symm
      _ = a'.val i := by rw [h1, h2, Nat.mod_add_div]
  have hc : Nat.card A = (m + Fintype.card σ).choose (Fintype.card σ) * (∏ i, r i) := by
    dsimp [A]
    rw [Nat.card_prod, Finsupp.card_degree_le_eq_choose, Nat.card_eq_fintype_card, Fintype.card_pi]
    simp
  rw [← hc]
  exact Nat.card_le_card_of_injective f hf

end GonalityDensity

#print axioms GonalityDensity.weightedSimplex_natCard_lower
#print axioms GonalityDensity.weightedSimplex_natCard_upper
