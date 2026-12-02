import DensityMordellLangVojtaOrderedGap

/-! # Rapid tuples with weights restricted to powers of two -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Finset Set

namespace GonalityDensity

noncomputable section

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The dyadic scale of a nonnegative height, with scale one below one. -/
def dyadicHeightExponent (h : ℝ) : ℕ :=
  if hh : 1 ≤ h then
    (exists_nat_pow_near hh (by norm_num : (1 : ℝ) < 2)).choose
  else 0

theorem dyadicHeightExponent_spec {h : ℝ} (hh : 1 ≤ h) :
    (2 : ℝ) ^ dyadicHeightExponent h ≤ h ∧ h < (2 : ℝ) ^ (dyadicHeightExponent h + 1) := by
  unfold dyadicHeightExponent
  rw [dite_eq_left hh]
  exact Classical.choose_spec (exists_nat_pow_near hh (by norm_num : (1 : ℝ) < 2))

/-- Keep the direction as well as the position within each dyadic scale. -/
def dyadicHeightDirection (x : E) : E :=
  (((2 : ℝ)^dyadicHeightExponent ‖x‖)⁻¹ : ℝ) • x

theorem dyadicHeightDirection_mem_closedBall (x : E) :
    dyadicHeightDirection x ∈ Metric.closedBall (0 : E) 2 := by
  rw [Metric.mem_closedBall, dist_zero_right, dyadicHeightDirection, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hx : 1 ≤ ‖x‖
  · have h := (dyadicHeightExponent_spec hx).2
    rw [pow_succ, mul_comm] at h
    rw [← div_eq_inv_mul]
    exact (div_lt_iff₀ (by positivity)).mpr h |>.le
  · simp [dyadicHeightExponent, hx]
    linarith

set_option maxHeartbeats 650000 in
/-- Vectors in a small ball of dyadic directions admit powers-of-two
weights violating the weighted Vojta inequality. -/
theorem exists_dyadic_weights_violating_vojta_height_lower_bound
    (n C : ℕ) (A b : ℝ) (x : ℕ → E)
    (hn : 0 < n) (hA : 0 ≤ A) (hOne : ∀ i ≤ n, 1 ≤ ‖x i‖)
    (hLarge : ∀ i ≤ n, 4 * b ≤ ‖x i‖ ^ 2)
    (hGrowth : ∀ i < n, 2 * max 1 (C : ℝ) * ‖x i‖ < ‖x (i+1)‖)
    (hNear : ∀ i < n, dist (dyadicHeightDirection (x i)) (dyadicHeightDirection (x (i+1))) ≤
      2 * (1 / (4 * (A+1)))) :
    ∃ a : ℕ → ℕ, a n = 1 ∧ (∀ i ≤ n, 0 < a i) ∧
      (∀ i ≤ n, ∃ d : ℕ, a i = 2^d) ∧
      (∀ i < n, (C : ℝ) ≤ (a i : ℝ) / (a (i+1) : ℝ)) ∧
      A * vojtaWeightedDifferenceHeight n a x + b * vojtaAdjacentWeightSquareSum n a <
        vojtaWeightedTupleHeight n a x := by
  let k (i : ℕ) := dyadicHeightExponent ‖x i‖
  let p (i : ℕ) := (2 : ℝ) ^ k i
  have hp (i : ℕ) : 0 < p i := by dsimp [p]; positivity
  have hbase (i : ℕ) (hi : i ≤ n) : p i ≤ ‖x i‖ ∧ ‖x i‖ < 2 * p i := by
    obtain ⟨hl,hu⟩ := dyadicHeightExponent_spec (hOne i hi)
    exact ⟨hl, by simpa [p,k,pow_succ,mul_comm] using hu⟩
  have hpGrowth (i : ℕ) (hi : i < n) :
      max 1 (C : ℝ) * p i < p (i+1) := by
    have hh := mul_le_mul_of_nonneg_left (hbase i hi.le).1
      (show 0 ≤ 2 * max 1 (C : ℝ) from by positivity)
    have h := (hh.trans_lt (hGrowth i hi)).trans (hbase (i+1) hi).2
    linarith
  have hkGrowth (i : ℕ) (hi : i < n) : k i ≤ k (i+1) := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    have hh := mul_le_mul_of_nonneg_right (le_max_left 1 (C : ℝ)) (hp i).le
    rw [one_mul] at hh
    exact (hh.trans_lt (hpGrowth i hi)).le
  have hk (i : ℕ) (hi : i ≤ n) : k i ≤ k n := by
    suffices h : ∀ j ≤ n, i ≤ j → k i ≤ k j by exact h n le_rfl hi
    intro j
    induction j with
    | zero =>
      intro _ hij
      have he : i = 0 := by omega
      rw [he]
    | succ j ih =>
      intro hj hij
      rcases eq_or_lt_of_le hij with he | hlt
      · rw [he]
      · exact (ih (by omega) (by omega)).trans (hkGrowth j (by omega))
  let a (i : ℕ) := 2 ^ (k n - k i)
  have ha (i : ℕ) : 0 < a i := by dsimp [a]; positivity
  have hmul (i : ℕ) (hi : i ≤ n) : (a i : ℝ) * p i = p n := by
    dsimp [a,p]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel (hk i hi)]
  have hratio (i : ℕ) (hi : i < n) : (C : ℝ) ≤ (a i : ℝ) / a (i+1) := by
    have ha₁ : (0 : ℝ) < a (i+1) := by exact_mod_cast ha (i+1)
    have he : (a i : ℝ) / a (i+1) = p (i+1) / p i :=
      (div_eq_div_iff ha₁.ne' (hp i).ne').mpr ((hmul i hi.le).trans (by
        rw [mul_comm, hmul (i+1) hi]))
    rw [he, le_div_iff₀ (hp i)]
    exact (mul_le_mul_of_nonneg_right (le_max_right 1 (C : ℝ)) (hp i).le).trans
      (hpGrowth i hi).le
  have hweight (i : ℕ) (hi : i ≤ n) :
      (a i : ℝ) • x i = p n • dyadicHeightDirection (x i) := by
    rw [dyadicHeightDirection, smul_smul]
    change (a i : ℝ) • x i = (p n * (p i)⁻¹) • x i
    rw [← hmul i hi, mul_assoc, mul_inv_cancel₀ (hp i).ne', mul_one]
  let S := vojtaWeightedTupleHeight n a x
  let D := vojtaWeightedDifferenceHeight n a x
  let W := vojtaAdjacentWeightSquareSum n a
  let ε := 1 / (4 * (A+1))
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hCoeff : (4 * A) * (2 * ε)^2 ≤ 1 := by
    dsimp [ε]
    have hAp : 0 < 4 * (A+1) := by positivity
    field_simp
    nlinarith [sq_nonneg A]
  have hbaseWeight (i : ℕ) (hi : i ≤ n) : p n ≤ ‖(a i : ℝ) • x i‖ := by
    rw [norm_smul, Real.norm_natCast, ← hmul i hi]
    exact mul_le_mul_of_nonneg_left (hbase i hi).1 (Nat.cast_nonneg _)
  have hAD : 4 * (A * D) ≤ S := by
    rw [← mul_assoc]
    unfold D S vojtaWeightedDifferenceHeight vojtaWeightedTupleHeight
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hdist : ‖(a i : ℝ) • x i - (a (i+1) : ℝ) • x (i+1)‖ ≤ p n * (2 * ε) := by
      rw [hweight i hi'.le, hweight (i+1) hi', ← smul_sub,
        norm_smul, Real.norm_of_nonneg (hp n).le, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hNear i hi') (hp n).le
    calc
      _ ≤ (4 * A) * (p n * (2 * ε))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2) (by positivity)
      _ = ((4 * A) * (2 * ε)^2) * (p n)^2 := by ring
      _ ≤ (p n)^2 := by simpa using mul_le_mul_of_nonneg_right hCoeff (sq_nonneg (p n))
      _ ≤ _ := (pow_le_pow_left₀ (hp n).le (hbaseWeight i hi'.le) 2).trans
        (le_add_of_nonneg_right (sq_nonneg _))
  have hBW : 4 * (b * W) ≤ S := by
    rw [← mul_assoc]
    unfold W S vojtaAdjacentWeightSquareSum vojtaWeightedTupleHeight
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_add]
    have hi' := mem_range.mp hi
    have hOne' (j : ℕ) (hj : j ≤ n) : (4*b) * (a j : ℝ)^2 ≤ ‖(a j : ℝ) • x j‖^2 := by
      rw [norm_smul, Real.norm_natCast, mul_pow, mul_comm (4*b)]
      exact mul_le_mul_of_nonneg_left (hLarge j hj) (sq_nonneg _)
    exact add_le_add (hOne' i hi'.le) (hOne' (i+1) hi')
  have hS : 0 < S := by
    unfold S vojtaWeightedTupleHeight
    apply sum_pos' (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact ⟨0,mem_range.mpr hn, add_pos_of_pos_of_nonneg
      (sq_pos_of_pos ((hp n).trans_le (hbaseWeight 0 n.zero_le))) (sq_nonneg _)⟩
  refine ⟨a,by simp [a],fun i _ ↦ ha i,fun i _ ↦ ⟨k n-k i,rfl⟩,hratio,?_⟩
  change A * D + b * W < S
  linarith only [hAD,hBW,hS]

variable {k : Type u} [Field k] [ProperSpace E]
local notation "B" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over B)

/-- A Vojta lower bound is only required when every weight is a power of
two. All constants and the open are chosen before the points and weights. -/
def RationalDyadicVojtaHeightLowerBound (X : Over B) (v : (U ⟶ X) → E) : Prop :=
  ∃ (n C : ℕ) (A b : ℝ), 0 < n ∧ 0 ≤ A ∧ 0 ≤ b ∧
    ∃ V : Set ((∏ᶜ fun _ : Fin (n + 1) ↦ X) : Over B).left,
      IsOpen V ∧ V.Nonempty ∧
        ∀ (p : U ⟶ (∏ᶜ fun _ : Fin (n + 1) ↦ X)) (_ : rationalSectionValue p ∈ V)
          (a : ℕ → ℕ) (_ : a n = 1) (_ : ∀ i ≤ n, ∃ d : ℕ, a i = 2^d)
          (_ : ∀ i < n, (C : ℝ) ≤ (a i : ℝ) / (a (i+1) : ℝ)),
          let x := finiteTupleExtend (fun i : Fin (n+1) ↦ v (p ≫ Pi.π (fun _ : Fin (n+1) ↦ X) i))
          vojtaWeightedTupleHeight n a x ≤
            A * vojtaWeightedDifferenceHeight n a x + b * vojtaAdjacentWeightSquareSum n a

set_option maxHeartbeats 1050000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricted weights give the ordered height gap by compactness of the
dyadically rescaled vectors. -/
theorem rationalOrderedHeightGap_of_dyadicVojtaHeightLowerBound {X : Over B} (v : (U ⟶ X) → E)
    (hFinite : ∀ r : ℝ, {a : U ⟶ X | ‖v a‖ ≤ r}.Finite)
    (hLower : RationalDyadicVojtaHeightLowerBound X v) :
    Nonempty (RationalOrderedHeightGap X) := by
  obtain ⟨n,C,A,b,hn,hA,hb,V,hV,hVne,hLower⟩ := hLower
  let r := 2 + Real.sqrt (4*b)
  have hr : 1 ≤ r := by dsimp [r]; linarith [Real.sqrt_nonneg (4*b)]
  have hrSq : 4*b ≤ r^2 := by
    dsimp only [r]
    nlinarith only [Real.sq_sqrt (show 0 ≤ 4*b by positivity), Real.sqrt_nonneg (4*b)]
  let ε := 1 / (4 * (A+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  let D := Metric.closedBall (0 : E) 2
  let normHeight : (U ⟶ X) → ℝ := fun a ↦ ‖v a‖
  let direction : (U ⟶ X) → E := fun a ↦ dyadicHeightDirection (v a)
  let I := orderedSchemePowerIsoProduct X (n+1)
  let W := I.hom.left ⁻¹' V
  have Iiso : IsIso I.hom.left := (Over.forget B).map_isIso I.hom
  have hW : IsOpen W := hV.preimage I.hom.left.continuous
  have hWne : W.Nonempty := hVne.preimage I.hom.left.homeomorph.surjective
  apply RationalOrderedHeightGap.of_compact_directions D (isCompact_closedBall _ _) ε hε
    direction (fun a ↦ dyadicHeightDirection_mem_closedBall (v a)) normHeight hFinite
  intro z
  let S : Set (U ⟶ X) := {a | direction a ∈ Metric.ball (z : E) ε}
  let next : ℝ → ℝ := fun t ↦ 2 * max 1 (C : ℝ) * t
  refine ⟨n+1,r,next,W,hW,hWne,Set.disjoint_left.mpr ?_⟩
  rintro _ hx ⟨p,hp,rfl⟩
  let w (i : Fin (n+1)) : U ⟶ X := p ≫ orderedSchemeProjection X (n+1) i
  let x : ℕ → E := finiteTupleExtend (fun i ↦ v (w i))
  have hXeq (i : Fin (n+1)) : x i.val = v (w i) := finiteTupleExtend_coe _ i
  have hGrowth (i : ℕ) (hi : i < n) :
      2 * max 1 (C : ℝ) * ‖x i‖ < ‖x (i+1)‖ := by
    let j : Fin n := ⟨i,hi⟩
    have h := orderedLargeSections_adjacent_lt normHeight next S hp j
    change 2 * max 1 (C : ℝ) * ‖v (w j.castSucc)‖ < ‖v (w j.succ)‖ at h
    rw [← hXeq j.castSucc, ← hXeq j.succ] at h
    exact h
  have hLarge (i : ℕ) (hi : i ≤ n) : r < ‖x i‖ := by
    induction i with
    | zero =>
      have h0 : x 0 = v (w (0 : Fin (n+1))) := hXeq 0
      rw [h0]
      exact orderedLargeSections_first_lt normHeight next S hp
    | succ i ih =>
      have hI := ih (Nat.le_of_succ_le hi)
      have hC : (1 : ℝ) ≤ 2 * max 1 (C : ℝ) := by
        linarith [le_max_left 1 (C : ℝ)]
      have hScale := mul_le_mul_of_nonneg_right hC (norm_nonneg (x i))
      rw [one_mul] at hScale
      exact hI.trans (hScale.trans_lt (hGrowth i hi))
  have hOne (i : ℕ) (hi : i ≤ n) : 1 ≤ ‖x i‖ := hr.trans (hLarge i hi).le
  have hBig (i : ℕ) (hi : i ≤ n) : 4*b ≤ ‖x i‖^2 :=
    hrSq.trans (pow_le_pow_left₀ (by linarith) (hLarge i hi).le 2)
  have hDirection (i : Fin (n+1)) : dyadicHeightDirection (x i.val) ∈ Metric.ball (z : E) ε := by
    rw [hXeq i]
    exact orderedLargeSections_projection_mem normHeight next S hp i
  have hNear (i : ℕ) (hi : i < n) :
      dist (dyadicHeightDirection (x i)) (dyadicHeightDirection (x (i+1))) ≤ 2 * ε := by
    have h₀ := Metric.mem_ball.mp (hDirection ⟨i,Nat.lt_succ_of_le hi.le⟩)
    have h₁ := Metric.mem_ball.mp (hDirection ⟨i+1,Nat.lt_succ_of_le hi⟩)
    have h := dist_triangle (dyadicHeightDirection (x i)) (z : E)
      (dyadicHeightDirection (x (i+1)))
    rw [dist_comm (z : E)] at h
    linarith
  obtain ⟨a,haEnd,_,haDyadic,haRatio,hBad⟩ :=
    exists_dyadic_weights_violating_vojta_height_lower_bound n C A b x hn hA hOne hBig hGrowth hNear
  let p' := p ≫ I.hom
  have hp' : rationalSectionValue p' ∈ V := hx
  have hCoordinate (i : Fin (n+1)) :
      p' ≫ Pi.π (fun _ : Fin (n+1) ↦ X) i = w i := by
    change (p ≫ I.hom) ≫ Pi.π (fun _ : Fin (n+1) ↦ X) i = _
    rw [Category.assoc, orderedSchemePowerIsoProduct_hom_π]
  have hVector : (fun i : Fin (n+1) ↦ v (p' ≫ Pi.π (fun _ : Fin (n+1) ↦ X) i)) =
      fun i ↦ v (w i) := funext fun i ↦ congrArg v (hCoordinate i)
  have hBound := hLower p' hp' a haEnd haDyadic haRatio
  rw [hVector] at hBound
  exact (not_lt_of_ge hBound) hBad

end
end GonalityDensity

#print axioms GonalityDensity.exists_dyadic_weights_violating_vojta_height_lower_bound

#print axioms GonalityDensity.rationalOrderedHeightGap_of_dyadicVojtaHeightLowerBound
