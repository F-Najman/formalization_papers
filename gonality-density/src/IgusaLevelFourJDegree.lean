import IgusaLevelFourParameter
import Mathlib.Tactic.ComputeDegree

/-! # The j-map of the level-four parameter line has degree 24 -/
open TauCeti Polynomial
open scoped IntermediateField
namespace IgusaLevelFour
noncomputable section

variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]

private abbrev A : K[X] := C (16 : K)*(X^8+C (14 : K)*X^4+1)^3
private abbrev B : K[X] := X^4*(X^4-1)^4
omit [IsAlgClosed K] in
private theorem h16 : (16 : K) ≠ 0 := by
  simpa only [show (2 : K)^4 = 16 by norm_num] using pow_ne_zero 4 (NeZero.ne (2 : K))

private theorem coprime : IsCoprime (A K) (B K) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
  intro a
  apply or_iff_not_imp_right.mpr
  intro hn
  have h := not_ne_iff.mp hn
  simp [B] at h
  rcases h with ha | ha
  · have hh : a = 0 := by simpa using ha
    simp [A,hh,h16 K]
  · have hh : a^4 = 1 := sub_eq_zero.mp ha
    have hh' : a^8 = 1 := by rw [show (8 : ℕ) = 4*2 by decide, pow_mul, hh, one_pow]
    simp only [A, map_mul, map_pow, map_add, map_one, aeval_X, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply, hh, hh', mul_one]
    rw [show (1 : K)+14+1 = 16 by norm_num]
    exact mul_ne_zero (h16 K) (pow_ne_zero _ (h16 K))

omit [IsAlgClosed K] [NeZero (2 : K)] in
private theorem B_monic : (B K).Monic := by
  have h : (X^4-1 : K[X]).Monic := by simpa only [C_1] using monic_X_pow_sub_C (1 : K) (by decide : (4 : ℕ) ≠ 0)
  exact (monic_X_pow _).mul (h.pow 4)

omit [IsAlgClosed K] in
theorem j_expression :
    (scaledLegendre 1 (conicParameter K)).j =
      algebraMap K[X] (RatFunc K) (A K) / algebraMap K[X] (RatFunc K) (B K) := by
  let t : RatFunc K := RatFunc.X
  have h (P : K[X]) (hP : P ≠ 0) : aeval t P ≠ 0 := by
    intro he
    exact (RatFunc.transcendental_X (K := K)) ⟨P,hP,he⟩
  have h1 : 1+t^2 ≠ 0 := by
    have H := h (1+X^2) (by intro he; have hx := congrArg (Polynomial.eval (0 : K)) he; simp at hx)
    simpa using H
  have ht : t ≠ 0 := RatFunc.transcendental_X.ne_zero
  have h4 : t^4-1 ≠ 0 := by
    have H := h (X^4-1) (by intro he; have hx := congrArg (Polynomial.eval (0 : K)) he; simp at hx)
    simpa using H
  have h2 : (2 : RatFunc K) ≠ 0 := by
    simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap K (RatFunc K))).mpr (NeZero.ne (2 : K))
  rw [scaledLegendre_j]
  simp only [A,B,conicParameter,map_mul,map_add,map_pow,map_one,map_sub,
    RatFunc.algebraMap_X,map_ofNat]
  change 256 * (((2*t/(1+t^2))^2)^2 - (2*t/(1+t^2))^2 + 1)^3 /
      (((2*t/(1+t^2))^2)^2*(1-(2*t/(1+t^2))^2)^2) =
      16*(t^8+14*t^4+1)^3/(t^4*(t^4-1)^4)
  have hdiff : 1-(2*t/(1+t^2))^2 ≠ 0 := by
    have hne := (isElliptic_scaledLegendre_iff_ne_zero 1 (conicParameter K) h2).mp (ellipticConic K)
    exact sub_ne_zero.mpr hne.2.2.symm
  have hpar : 2*t/(1+t^2) ≠ 0 := div_ne_zero (mul_ne_zero h2 ht) h1
  apply (div_eq_div_iff (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hpar)) (pow_ne_zero _ hdiff))
    (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ h4))).mpr
  field_simp [h1]
  ring

/-- This is the degree of the map from the parameter line to the j-line, prior to
identifying the generic degree of its map to the modular component. -/
theorem conic_j_degree : Module.finrank K⟮(scaledLegendre 1 (conicParameter K)).j⟯ (RatFunc K) = 24 := by
  classical
  have hG : gcd (A K) (B K) = 1 := by
    rw [← normalize_gcd, normalize_eq_one, gcd_isUnit_iff_isRelPrime]
    exact (coprime K).isRelPrime
  have ha : (A K).natDegree = 24 := by unfold A; compute_degree!; exact h16 K
  have hb : (B K).natDegree = 20 := by unfold B; compute_degree!
  rw [RatFunc.finrank_eq_max_natDegree, j_expression, RatFunc.num_div, RatFunc.denom_div _ (B_monic K).ne_zero,
    hG, EuclideanDomain.div_one, EuclideanDomain.div_one, (B_monic K).leadingCoeff, inv_one, C_1, one_mul, one_mul, ha, hb]
  decide

/-- Every intermediate field carrying this j-invariant has index dividing 24. -/
theorem degree_dvd_of_j_mem (J : IntermediateField K (RatFunc K))
    (hj : (scaledLegendre 1 (conicParameter K)).j ∈ J) : Module.finrank J (RatFunc K) ∣ 24 := by
  rw [← conic_j_degree K]
  exact IntermediateField.finrank_dvd_of_le_left (IntermediateField.adjoin_simple_le_iff.mpr hj)

omit [IsAlgClosed K] in
/-- The parameter field is generated over the Legendre base by square roots of λ and
1−λ. Either choice of sign for either square root gives the same field. -/
theorem eq_top_of_parameter_squares (J : IntermediateField K (RatFunc K))
    (l : J) (hl : (l : RatFunc K) = conicParameter K) (h0 : IsSquare l) (h1 : IsSquare (1-l)) :
    J = ⊤ := by
  let t : RatFunc K := RatFunc.X
  let u := 2*t/(1+t^2)
  let v := (1-t^2)/(1+t^2)
  have d : 1+t^2 ≠ 0 := by
    intro he
    apply (RatFunc.transcendental_X (K := K))
    refine ⟨1 + X^2, ?_, by simpa [t] using he⟩
    intro h
    have H := congrArg (Polynomial.eval (0 : K)) h
    simp at H
  have two : (2 : RatFunc K) ≠ 0 := by
    simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap K (RatFunc K))).mpr (NeZero.ne (2 : K))
  have square (z w : RatFunc K) (hw : w ∈ J) (h : z^2=w^2) : z ∈ J := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp h) with ha | ha <;> rw [ha]
    · exact hw
    · exact J.neg_mem hw
  obtain ⟨a,ha⟩ := h0
  obtain ⟨b,hb⟩ := h1
  have hu : u ∈ J := by
    apply square u a a.property
    change conicParameter K = _
    rw [← hl, ha]
    exact (pow_two _).symm
  have hv : v ∈ J := by
    apply square v b b.property
    have hs : v^2 = 1-conicParameter K := by
      unfold v conicParameter
      change ((1-t^2)/(1+t^2))^2 = 1-(2*t/(1+t^2))^2
      field_simp [d]
      ring
    rw [hs, ← hl]
    exact (congrArg (fun z : J => (z : RatFunc K)) hb).trans (pow_two _).symm
  have hv' : 1+v = 2/(1+t^2) := by
    dsimp only [v]
    field_simp [d]
    ring
  have hrecover : u/(1+v) = t := by
    rw [hv']
    dsimp only [u]
    field_simp [d,two]
  have ht : t ∈ J := hrecover ▸ J.div_mem hu (J.add_mem J.one_mem hv)
  apply top_unique
  rw [← RatFunc.adjoin_X]
  exact IntermediateField.adjoin_simple_le_iff.mpr ht


abbrev jNumerator := A K
abbrev jDenominator := B K
theorem j_coprime : IsCoprime (jNumerator K) (jDenominator K) := coprime K
omit [IsAlgClosed K] [NeZero (2 : K)] in
theorem jDenominator_monic : (jDenominator K).Monic := B_monic K
omit [IsAlgClosed K] in
theorem jNumerator_natDegree : (jNumerator K).natDegree = 24 := by unfold jNumerator A; compute_degree!; exact h16 K
omit [IsAlgClosed K] [NeZero (2 : K)] in
theorem jDenominator_natDegree : (jDenominator K).natDegree = 20 := by unfold jDenominator B; compute_degree!
end
end IgusaLevelFour
