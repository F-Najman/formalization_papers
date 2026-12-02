import DensityMordellLangBlockSectionHeightLinear

namespace GonalityDensity

open Finset Height AdmissibleAbsValues

/-- Fixed rank, entry-degree, support, and cut-height budgets absorb all
archimedean costs of the denominator-free section polynomial. -/
theorem exists_uniform_blockSectionHeight_budget
    {k κ : Type*} [Field k] [NumberField k] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (r B₀ E₀ M : ℕ) (hM : 1 ≤ M) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (block : Fin r → κ) (d : κ → ℕ) (E : Fin r → ℕ) (_ : ∀ t, E t ≤ E₀)
        (nJ : ℕ) (_ : nJ ≤ M ^ (1 + ∑ i, d i)) (p : κ → ℕ) (_ : ∀ i, p i ≤ M)
        (B : ℕ) (_ : B ≤ B₀) (hsec : ℝ) (_ : 0 ≤ hsec)
        (H h : κ → ℝ) (_ : ∀ i, 0 ≤ H i) (_ : ∀ i, 0 ≤ h i)
        (_ : ∀ i, h i ≤ A * (1+H i)) (hp : ℝ),
      let D := ∑ t : Fin r, d (block t) * E t
      let e := fun i ↦ ∑ t : Fin r, (if i = block t then E t else 0)
      let Q : ℝ := max 1 nJ * ∏ i, (2 : ℝ) ^ (d i * e i) * (↑(max 1 (p i)) : ℝ) ^ d i
      hp ≤ totalWeight k * (Real.log (Nat.factorial B) +
          B * (Real.log ↑(2^D+1 : ℕ) + Real.log (2*Q))) + B * (hsec + ∑ i, d i * h i) →
      hp ≤ C * (hsec + ∑ i, (d i + 1) * (1+H i)) := by
  let D₀ : ℝ := 2 * Real.log 2 + 2 * Real.log M + (2*r*E₀ : ℕ) * Real.log 2
  have hD₀ : 0 ≤ D₀ := by
    have h : 0 ≤ Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have h' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp [D₀]
    positivity
  let F₀ := Real.log (Nat.factorial B₀)
  have hF₀ : 0 ≤ F₀ := Real.log_nonneg (by exact_mod_cast Nat.factorial_pos B₀)
  let W : ℝ := totalWeight k
  let C := W*(F₀+B₀*D₀)+B₀+B₀*A
  refine ⟨C,by dsimp [C,W]; positivity,?_⟩
  intro block d E hE nJ hJ p hP B hB hsec hhsec H h hH hh hhbound hp D e Q hAss
  let s := hsec + ∑ i, ((d i:ℝ)+1)*(1+H i)
  have hs : 1 + (∑ i, (d i:ℝ)) ≤ s := by
    obtain ⟨j⟩ := ‹Nonempty κ›
    have hk : (1:ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
    calc
      _ ≤ (Fintype.card κ:ℝ) + ∑ i, (d i:ℝ) := by linarith
      _ = ∑ i, ((d i:ℝ)+1) := by rw [Finset.sum_add_distrib]; simp; ring
      _ ≤ ∑ i, ((d i:ℝ)+1)*(1+H i) := by
        exact Finset.sum_le_sum (fun i _ ↦ le_mul_of_one_le_right (by positivity) (by linarith [hH i]))
      _ ≤ _ := by dsimp [s]; linarith
  have hs₁ : 1 ≤ s := (le_add_of_nonneg_right (Finset.sum_nonneg fun i (_ : i ∈ (univ : Finset κ)) ↦ Nat.cast_nonneg (d i))).trans hs
  have hsecS : hsec ≤ s := by
    dsimp [s]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (by positivity) (add_nonneg zero_le_one (hH i)))
  have hSum : (∑ i, (d i:ℝ)*h i) ≤ A*s := by
    calc
      _ ≤ ∑ i, (d i:ℝ)*(A*(1+H i)) := Finset.sum_le_sum
        (fun i _ ↦ mul_le_mul_of_nonneg_left (hhbound i) (by positivity))
      _ = A * ∑ i, (d i:ℝ)*(1+H i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hA
        exact (Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (add_nonneg zero_le_one (hH i))).trans
            (le_add_of_nonneg_left hhsec)
  have hArch : Real.log ↑(2^D+1 : ℕ) + Real.log (2*Q) ≤ D₀*s := by
    have ha := blockSectionArchimedeanCost_le_linear block d E E₀ M hM hE nJ hJ p hP
    have hb : (1 + (↑(∑ i, d i) : ℝ)) * D₀ ≤ D₀*s := by
      rw [mul_comm _ D₀]
      apply mul_le_mul_of_nonneg_left _ hD₀
      simpa only [Nat.cast_sum] using hs
    exact ha.trans hb
  have hLog : Real.log (Nat.factorial B) ≤ F₀ := by
    apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos B)
    exact_mod_cast Nat.factorial_le hB
  apply hAss.trans
  change W * _ + _ ≤ C*s
  have hBs : (B:ℝ) ≤ B₀ := by exact_mod_cast hB
  have h₀ : Real.log (Nat.factorial B) ≤ F₀*s :=
    hLog.trans (le_mul_of_one_le_right hF₀ hs₁)
  have h₁ : (B:ℝ) * (Real.log ↑(2^D+1 : ℕ) + Real.log (2*Q)) ≤ B₀*D₀*s := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hArch (by positivity)).trans
      (mul_le_mul_of_nonneg_right hBs (by positivity))
  have h₂ : (B:ℝ) * (hsec + ∑ i, d i * h i) ≤ B₀*s+B₀*A*s := by
    calc
      _ ≤ B * (s+A*s) := mul_le_mul_of_nonneg_left (add_le_add hsecS hSum) (by positivity)
      _ ≤ B₀ * (s+A*s) := mul_le_mul_of_nonneg_right hBs (by positivity)
      _ = _ := by ring
  calc
    _ ≤ W*(F₀*s+B₀*D₀*s)+(B₀*s+B₀*A*s) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) (by dsimp [W]; positivity)) h₂
    _ = _ := by dsimp [C]; ring

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_blockSectionHeight_budget
