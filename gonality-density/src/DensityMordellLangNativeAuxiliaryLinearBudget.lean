import DensityMordellLangNativeAuxiliaryMatrixGrowth
import DensityMordellLangConcreteSmallFrameGap

open Finset Height Height.AdmissibleAbsValues

namespace GonalityDensity

universe u

/-- The arithmetic part of the uniform coefficient budget, once the degree and
rank counts are charged at their separate block scales. -/
theorem nativeAuxiliary_linear_budget_of_counts
    (k : Type u) [Field k] [NumberField k] {n : ℕ}
    (a : Fin (n+1) → ℕ) (s U count : ℕ)
    (R E law : Fin (n+1) → ℕ) (cost B : Fin (n+1) → ℝ)
    (L₁ L₂ L₃ L₄ B₀ B₁ ρ : ℝ)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃) (hL₄ : 0 ≤ L₄)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hρ : 0 ≤ ρ)
    (hs : 0 < s) (ha : ∀ i, 0 < a i) (hcost : ∀ i, 1 ≤ cost i) (hB : ∀ i, B i ≤ B₀)
    (hDegrees : ∀ i, ((R i+E i+2 : ℕ) : ℝ) ≤ L₃*s*(a i : ℝ)^2)
    (hLaw : (∑ i, (law i : ℝ)) ≤ L₄*s*∑ i, (a i : ℝ)^2)
    (hRank : Real.log U ≤ L₁*s*∑ i, (a i : ℝ)^2)
    (hCount : Real.log count ≤ L₂*s*∑ i, (a i : ℝ)^2) :
    let L := max 0 (siegelNumberFieldTerm k) +
      ρ*((Module.finrank ℚ k : ℝ)/2*L₁ + (totalWeight k : ℝ)*L₂ + L₃*B₀ + L₄*B₁)
    siegelNumberFieldTerm k + ρ * ((Module.finrank ℚ k : ℝ)/2*Real.log U +
      max 0 ((totalWeight k : ℝ)*Real.log count + (∑ i, (R i+E i+2)*B i*cost i) +
        B₁ * ∑ i, (law i : ℝ))) ≤
      (s:ℝ)*L*∑ i, (a i : ℝ)^2*cost i := by
  intro L
  let S := ∑ i, (a i : ℝ)^2
  let H := ∑ i, (a i : ℝ)^2*cost i
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast Nat.one_le_of_lt hs
  have hSH : S ≤ H := Finset.sum_le_sum fun i _ => by
    simpa using mul_le_mul_of_nonneg_left (hcost i) (sq_nonneg (a i : ℝ))
  have hS : 1 ≤ S :=
    (one_le_pow₀ (by exact_mod_cast Nat.one_le_of_lt (ha 0) : (1:ℝ) ≤ a 0)).trans
      (Finset.single_le_sum (f := fun i => (a i : ℝ)^2)
        (fun i _ => sq_nonneg (a i : ℝ)) (Finset.mem_univ _))
  have hH : (1:ℝ) ≤ (s:ℝ)*H := one_le_mul_of_one_le_of_one_le hs₁ (hS.trans hSH)
  have hc : (∑ i, (R i+E i+2)*B i*cost i) ≤ L₃*(s:ℝ)*B₀*H := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul (hB i) (hDegrees i) (Nat.cast_nonneg _) hB₀
    have hh := mul_le_mul_of_nonneg_right h (zero_le_one.trans (hcost i))
    push_cast at hh
    convert hh using 1 <;> ring
  have hb (x : ℝ) (hx : 0 ≤ x) : x*(s:ℝ)*S ≤ x*(s:ℝ)*H :=
    mul_le_mul_of_nonneg_left hSH (mul_nonneg hx (Nat.cast_nonneg _))
  have hRank' := mul_le_mul_of_nonneg_left (hRank.trans (hb L₁ hL₁))
    (show (0:ℝ) ≤ (Module.finrank ℚ k : ℝ)/2 by positivity)
  have hCount' := mul_le_mul_of_nonneg_left (hCount.trans (hb L₂ hL₂)) (Nat.cast_nonneg (totalWeight k))
  have hLaw' := mul_le_mul_of_nonneg_left (hLaw.trans (hb L₄ hL₄)) hB₁
  have hmax : max 0 ((totalWeight k : ℝ)*Real.log count +
      (∑ i, (R i+E i+2)*B i*cost i) + B₁ * ∑ i, (law i : ℝ)) ≤
      ((totalWeight k : ℝ)*L₂ + L₃*B₀ + L₄*B₁)*(s:ℝ)*H := by
    apply max_le
    · exact mul_nonneg (by positivity) (zero_le_one.trans (hS.trans hSH))
    · nlinarith only [hCount',hc,hLaw']
  have hFirst : siegelNumberFieldTerm k ≤ max 0 (siegelNumberFieldTerm k)*((s:ℝ)*H) := by
    refine (le_max_right 0 _).trans ?_
    have h := mul_le_mul_of_nonneg_left hH (le_max_left (0:ℝ) (siegelNumberFieldTerm k))
    rwa [mul_one] at h
  have hSecond := mul_le_mul_of_nonneg_left (add_le_add hRank' hmax) hρ
  dsimp only [L]
  nlinarith only [hFirst,hSecond]

/-- The frame and monomial index sets give bounds on both logarithmic counts. -/
theorem nativeAuxiliary_log_counts {n N σ : ℕ} (a : Fin (n+1) → ℕ)
    (s t d p U : ℕ) (hs : s = d*p) (hs₀ : 0 < s) (hU : 0 < U)
    (ha : ∀ i, 0 < a i)
    (hRank : U ≤ Nat.card (nativeAuxFrameIndex.{u} n N) *
      Nat.card (nativeAuxMonomialIndex.{u} N a s t)) :
    let S := ∑ i, (a i : ℝ)^2
    let A := nativeAuxMonomialIndex.{u} N a s t
    let law (i : Fin (n+1)) := 2*d*(a i)^2
    (Real.log U ≤ (Real.log ((N+2)^n : ℕ) + 4*(N+2))*(s:ℝ)*S) ∧
    (Real.log (max 1 (Nat.card A * ∏ i : Fin n,
      (max (law i.succ) (law i.castSucc)+1)^(p*σ)) : ℕ) ≤
      (4*(N+2)+4*σ)*(s:ℝ)*S) := by
  intro S A law
  let R := weightedAuxiliaryMultidegree a s t
  have hm (i : Fin (n+1)) : (adjacentFactorMultiplicity i : ℝ) ≤ 2 := by
    unfold adjacentFactorMultiplicity
    split_ifs <;> norm_num
  have hR (i : Fin (n+1)) : (R i : ℝ) ≤ 4*s*(a i : ℝ)^2 := by
    have h₀ : ((2*s-t:ℕ):ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast Nat.sub_le (2*s) t
    have h := mul_le_mul h₀ (hm i) (Nat.cast_nonneg _) (by positivity)
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg (a i : ℝ))
    dsimp only [R,weightedAuxiliaryMultidegree]
    push_cast
    nlinarith only [hh]
  have hRsum : (∑ i, (R i : ℝ)) ≤ 4*s*S := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hR i
  have hLawsum : (∑ i : Fin n, ((law i.succ + law i.castSucc : ℕ) : ℝ)) ≤ 4*d*S := by
    simp only [law,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,← mul_add,← Finset.mul_sum]
    have h := adjacentWeightedSum_le_twice (fun i => (a i : ℝ)^2) (fun _ => sq_nonneg _)
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(d:ℝ) by positivity)
    rw [show (4:ℝ)*d*S = (2*d)*(2*S) by ring]
    simpa only [S,add_comm] using h'
  have h₁ := mul_le_mul_of_nonneg_left hRsum (show (0:ℝ) ≤ N+2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hLawsum (show (0:ℝ) ≤ p*σ by positivity)
  have hS : 1 ≤ S :=
    (one_le_pow₀ (by exact_mod_cast Nat.one_le_of_lt (ha 0) : (1:ℝ) ≤ a 0)).trans
      (Finset.single_le_sum (f := fun i => (a i : ℝ)^2)
        (fun i _ => sq_nonneg (a i : ℝ)) (Finset.mem_univ _))
  have hs₁ : 1 ≤ (s:ℝ)*S := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_of_lt hs₀) hS
  have hC := log_numFrameTermCard_le.{u} (N := N) (σ := σ) a law s t p
  have hC₀ : Real.log (max 1 (Nat.card A) : ℕ) ≤ (N+2 : ℝ)*∑ i, (R i : ℝ) := by
    simpa [A,R] using (log_numFrameTermCard_le.{u} (N := N) (σ := 0) a law s t 0)
  constructor
  · have h := Real.log_le_log (show (0:ℝ) < U by exact_mod_cast hU)
      (show (U:ℝ) ≤ (Nat.card (nativeAuxFrameIndex.{u} n N) * max 1 (Nat.card A) : ℕ) by
        exact_mod_cast hRank.trans (Nat.mul_le_mul_left _ (le_max_right 1 _)))
    rw [show Nat.card (nativeAuxFrameIndex.{u} n N) = (N+2)^n by
        simp [nativeAuxFrameIndex,Nat.card_eq_fintype_card],
      Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h
    have h₃ := mul_le_mul_of_nonneg_left hs₁
      (Real.log_nonneg (show (1:ℝ) ≤ ((N+2)^n : ℕ) by
        exact_mod_cast (Nat.one_le_of_lt (by positivity : 0 < (N+2)^n))))
    nlinarith only [h,h₁,h₃,hC₀]
  · have ht : (s:ℝ) = d*p := by exact_mod_cast hs
    dsimp only [R] at h₁
    rw [Nat.cast_sum] at hC
    apply hC.trans
    nlinarith only [h₁,h₂, congrArg (fun z : ℝ => 4*(σ:ℝ)*z*S) ht]

/-- The native Siegel coefficient bound is uniform before choosing the
cut equations, dyadic weights, and section power. -/
theorem exists_nativeAuxiliary_linear_budget
    (k : Type u) [Field k] [NumberField k] (n N σ m : ℕ)
    (B₀ B₁ ρ : ℝ) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hρ : 0 ≤ ρ) :
    ∃ L ≥ 0, ∀ (a : Fin (n+1) → ℕ) (d p t U : ℕ)
        (_ : 0 < d) (_ : 0 < p) (_ : 0 < U) (_ : ∀ i, 0 < a i)
        (cost B : Fin (n+1) → ℝ) (_ : ∀ i, 1 ≤ cost i) (_ : ∀ i, B i ≤ B₀),
      let s := d*p
      let R := weightedAuxiliaryMultidegree a s t
      let law (i : Fin (n+1)) := 2*d*(a i)^2
      let E (i : Fin (n+1)) := p * (adjacentFactorMultiplicity i * ((m+1)*law i))
      let I := nativeAuxFrameIndex.{u} n N
      let A := nativeAuxMonomialIndex.{u} N a s t
      let count := max 1 (Nat.card A * ∏ i : Fin n,
        (max (law i.succ) (law i.castSucc)+1)^(p*σ))
      let M := max 0 ((totalWeight k : ℝ) * Real.log count +
        (∑ i, (R i+E i+2)*B i*cost i) +
        ((p : ℝ)*B₁) * ∑ i, (adjacentFactorMultiplicity i : ℝ) * (a i : ℝ)^2)
      U ≤ Nat.card I * Nat.card A →
      siegelNumberFieldTerm k + ρ * ((Module.finrank ℚ k : ℝ)/2*Real.log U + M) ≤
        (s:ℝ)*L*(∑ i, (a i : ℝ)^2*cost i) := by
  let L₁ : ℝ := Real.log ((N+2)^n : ℕ) + 4*(N+2)
  let L₂ : ℝ := 4*(N+2)+4*σ
  let L₃ : ℝ := 6+4*(m+1)
  let L := max 0 (siegelNumberFieldTerm k) +
    ρ*((Module.finrank ℚ k : ℝ)/2*L₁ + (totalWeight k : ℝ)*L₂ + L₃*B₀ + 2*B₁)
  have hL₁ : 0 ≤ L₁ := by
    refine add_nonneg (Real.log_nonneg ?_) (by positivity)
    exact_mod_cast (Nat.one_le_of_lt (by positivity : 0 < (N+2)^n))
  have hL₂ : 0 ≤ L₂ := by dsimp [L₂]; positivity
  have hL₃ : 0 ≤ L₃ := by dsimp [L₃]; positivity
  refine ⟨L,add_nonneg (le_max_left _ _) (mul_nonneg hρ (by positivity)),?_⟩
  intro a d p t U hd hp hU ha cost B hcost hB s R law E I A count M hRank
  let S := ∑ i, (a i : ℝ)^2
  have hs : 0 < s := Nat.mul_pos hd hp
  have hsr : (s:ℝ) = d*p := by simp [s]
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast Nat.one_le_of_lt hs
  have hm (i : Fin (n+1)) : (adjacentFactorMultiplicity i : ℝ) ≤ 2 := by
    unfold adjacentFactorMultiplicity
    split_ifs <;> norm_num
  have hDegrees (i : Fin (n+1)) : ((R i+E i+2 : ℕ) : ℝ) ≤ L₃*s*(a i : ℝ)^2 := by
    have h₀ : ((2*s-t:ℕ):ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast Nat.sub_le (2*s) t
    have h := mul_le_mul h₀ (hm i) (Nat.cast_nonneg _) (by positivity)
    have hR := mul_le_mul_of_nonneg_right h (sq_nonneg (a i : ℝ))
    have hE := mul_le_mul_of_nonneg_left (hm i)
      (show 0 ≤ (2:ℝ)*s*(m+1)*(a i : ℝ)^2 by positivity)
    have hQ := one_le_mul_of_one_le_of_one_le hs₁
      (one_le_pow₀ (by exact_mod_cast Nat.one_le_of_lt (ha i) : (1:ℝ) ≤ a i) (n := 2))
    have hEP := congrArg (fun z : ℝ => 2*z*(m+1)*(a i:ℝ)^2*adjacentFactorMultiplicity i) hsr
    dsimp only [R,E,law,L₃,weightedAuxiliaryMultidegree]
    push_cast
    nlinarith only [hR,hE,hQ,hEP]
  let P (i : Fin (n+1)) := p * adjacentFactorMultiplicity i * (a i)^2
  have hPS : (∑ i, (P i : ℝ)) ≤ 2*s*S := by
    have h := adjacentWeightedSum_le_twice (fun i => (a i : ℝ)^2) (fun _ => sq_nonneg _)
    rw [← sum_adjacentFactorMultiplicity (fun i => (a i : ℝ)^2)] at h
    have hps : (p:ℝ) ≤ s := by
      have hd' : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_of_lt hd
      rw [hsr]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg p)
    have h' := mul_le_mul hps h (Finset.sum_nonneg fun i _ =>
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg (a i : ℝ))) (Nat.cast_nonneg s)
    simp only [P,Nat.cast_mul,Nat.cast_pow,mul_assoc,← Finset.mul_sum]
    exact h'.trans_eq (by dsimp only [S]; ring)
  obtain ⟨hU',hcount⟩ := nativeAuxiliary_log_counts.{u} (N := N) (σ := σ) a s t d p U rfl hs hU ha hRank
  have hh := nativeAuxiliary_linear_budget_of_counts k a s U count R E P cost B
    L₁ L₂ L₃ 2 B₀ B₁ ρ hL₁ hL₂ hL₃ (by norm_num) hB₀ hB₁ hρ
    hs ha hcost hB hDegrees hPS hU' hcount
  dsimp only [M,L,P] at hh ⊢
  simp only [Nat.cast_mul,Nat.cast_pow,mul_assoc,← Finset.mul_sum] at hh
  have he : B₁ * ((p:ℝ) * ∑ i, (adjacentFactorMultiplicity i : ℝ) * (a i : ℝ)^2) =
      ((p:ℝ)*B₁) * ∑ i, (adjacentFactorMultiplicity i : ℝ) * (a i : ℝ)^2 := by ring
  rw [he] at hh
  simpa only [mul_assoc] using hh

/-- The basis selected by the native constructor witnesses the rank bound
and its normalized pivot witnesses positive rank. -/
theorem nativeAuxiliary_basis_card_bounds {J I A : Type u}
    [Fintype J] [Finite I] [Finite A] {k : Type u} [Field k]
    (b : J ↪ I × A) (z : J → k) (U : ℕ) (hU : Nat.card J = U)
    (hz : ∃ j, z j = 1) : 0 < U ∧ U ≤ Nat.card I * Nat.card A := by
  obtain ⟨j,_⟩ := hz
  letI : Nonempty J := ⟨j⟩
  rw [← hU,← Nat.card_prod]
  exact ⟨Nat.card_pos, Nat.card_le_card_of_injective b b.injective⟩

#print axioms nativeAuxiliary_linear_budget_of_counts
#print axioms nativeAuxiliary_log_counts
#print axioms exists_nativeAuxiliary_linear_budget

end GonalityDensity
