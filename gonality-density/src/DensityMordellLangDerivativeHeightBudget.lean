import DensityMordellLangOneBlockCutBounds
import Mathlib.Data.Nat.Choose.Bounds

/-! # Uniform height costs for the original Hasse-derivative system -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues

/-- The arithmetic cost of choosing the derivative combinations grows only
logarithmically with the degree of the input polynomial. -/
theorem log_derivative_coefficient_budget_le (n D c : ℕ) (hc : 0 < c)
    (hcap : c ≤ (n+1)^n * ((n+1)^2 * (D+1))^(n*n)) :
    Real.log c ≤ (n + 2*(n:ℝ)^2) * Real.log (n+1) + (n:ℝ)^2 * Real.log (D+1) := by
  have hb := Real.log_le_log (by exact_mod_cast hc : (0 : ℝ) < c)
    (by exact_mod_cast hcap : (c : ℝ) ≤ ((n:ℝ)+1)^n * (((n:ℝ)+1)^2 * ((D:ℝ)+1))^(n*n))
  apply hb.trans_eq
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

/-- The combinatorial support cost of all Hasse cuts together is at most
linear in the total degree. -/
theorem log_derivative_support_cost_le {k τ : Type*} [Field k] [NumberField k] [Fintype τ]
    (P : MvPolynomial τ k) :
    Real.log (2*(derivativeCutSupportBound P : ℝ) + 1) ≤
      Real.log 3 + (Fintype.card τ + (P.totalDegree : ℝ))*Real.log 2 := by
  let n := Fintype.card τ
  let D := P.totalDegree
  have hb : (derivativeCutSupportBound P : ℝ) ≤ (2 : ℝ)^(n+D) := by
    exact_mod_cast Nat.choose_le_two_pow (n+D) D
  have hone : (1 : ℝ) ≤ 2^(n+D) := one_le_pow₀ (by norm_num)
  calc Real.log (2*(derivativeCutSupportBound P : ℝ)+1) ≤ Real.log (3*2^(n+D)) :=
        Real.log_le_log (by positivity) (by linarith)
       _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; rfl

/-- The logarithmic height of every chosen cut is bounded in terms of the
original polynomial and a combinatorial coefficient cap. -/
theorem derivativeCutHeightBound_le_original {k τ : Type*} [Field k] [NumberField k] [Fintype τ]
    (P : MvPolynomial τ k) (c : ℕ) (hc : 0 < c)
    (hcap : let n := Fintype.card τ; let D := P.totalDegree
      c ≤ (n+1)^n * ((n+1)^2 * (D+1))^(n*n)) :
    let n : ℝ := Fintype.card τ
    let D : ℝ := P.totalDegree
    derivativeCutHeightBound P c ≤ P.logHeight + totalWeight k *
      ((n+2*n^2)*Real.log (n+1) + n^2*Real.log (D+1) + D*Real.log 2) := by
  intro n D
  unfold derivativeCutHeightBound
  gcongr
  exact log_derivative_coefficient_budget_le _ _ _ hc hcap

/-- A rectangle of partial degrees bounds the total degree by the sum of
the side lengths, and hence by the largest side times the variable count. -/
theorem totalDegree_le_card_mul_cap {k τ : Type*} [Field k] [Fintype τ]
    (P : MvPolynomial τ k) (L : ℕ) (hd : ∀ i, P.degreeOf i ≤ L) :
    P.totalDegree ≤ Fintype.card τ * L := by
  apply (totalDegree_le_sum_coordinate_degrees P).trans
  simpa using sum_le_sum (s := (univ : Finset τ)) (fun i _ ↦ hd i)

/-- For fixed ambient dimension and coefficient field, all terms inside the
arithmetic projection estimate grow at most linearly in the height of the
original polynomial and its largest partial degree. -/
theorem exists_uniform_derivative_height_cost {k τ : Type*} [Field k] [NumberField k] [Fintype τ] :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (P : MvPolynomial τ k) (c L : ℕ),
      0 < c → (∀ i, P.degreeOf i ≤ L) →
      (let n := Fintype.card τ; let D := P.totalDegree
       c ≤ (n+1)^n * ((n+1)^2 * (D+1))^(n*n)) →
      ∀ δsum : ℕ, δsum ≤ Fintype.card τ * L →
        derivativeCutHeightBound P c + totalWeight k *
          (Real.log 3 + Real.log (2*(derivativeCutSupportBound P : ℝ)+1)) +
          (Module.finrank ℚ k : ℝ)*2*Real.log 2*δsum +
          L*((totalWeight k+(Module.finrank ℚ k : ℝ)*2)*Real.log 2)
        ≤ B*(P.logHeight+L+1) := by
  let n : ℝ := Fintype.card τ
  let T := totalWeight k
  let d : ℝ := Module.finrank ℚ k
  let U := (n+2*n^2)*Real.log (n+1)
  let A := T*(U+2*Real.log 3+n*Real.log 2)
  let B := T*(n^2*n+2*n*Real.log 2) + d*2*Real.log 2*n + (T+d*2)*Real.log 2
  have hn : 0 ≤ n := by positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hd : 0 ≤ d := by positivity
  have hu : 0 ≤ U := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨1+A+B, by linarith, ?_⟩
  intro P c L hc hdeg hcap δsum hδ
  let D : ℝ := P.totalDegree
  have hDl : D ≤ n*L := by dsimp [D,n]; exact_mod_cast totalDegree_le_card_mul_cap P L hdeg
  have hδl : (δsum : ℝ) ≤ n*L := by dsimp [n]; exact_mod_cast hδ
  have hlogD : Real.log (D+1) ≤ D := by
    have := Real.log_le_sub_one_of_pos (by dsimp [D]; positivity : (0 : ℝ) < D+1)
    linarith
  have hcut := derivativeCutHeightBound_le_original P c hc hcap
  have hsupport := log_derivative_support_cost_le P
  change derivativeCutHeightBound P c ≤ P.logHeight + T*(U+n^2*Real.log (D+1)+D*Real.log 2) at hcut
  change Real.log (2*(derivativeCutSupportBound P : ℝ)+1) ≤ Real.log 3 + (n+D)*Real.log 2 at hsupport
  have hcost :
      derivativeCutHeightBound P c + T*(Real.log 3 + Real.log (2*(derivativeCutSupportBound P : ℝ)+1)) +
          d*2*Real.log 2*δsum + L*((T+d*2)*Real.log 2) ≤ P.logHeight+A+B*L := by
    calc _ ≤ (P.logHeight + T*(U+n^2*(n*L)+(n*L)*Real.log 2)) +
          T*(Real.log 3 + (Real.log 3 + (n+n*L)*Real.log 2)) +
          d*2*Real.log 2*(n*L) + L*((T+d*2)*Real.log 2) := by
            gcongr
            · apply hcut.trans; gcongr; exact hlogD.trans hDl
            · apply hsupport.trans; gcongr
         _ = P.logHeight+A+B*L := by dsimp [A,B]; ring
  apply hcost.trans
  have hPH := P.logHeight_nonneg
  have hL : (0 : ℝ) ≤ L := by positivity
  nlinarith only [hPH, hA, hB, hL, mul_nonneg hA hPH, mul_nonneg hB hPH, mul_nonneg hA hL]


end GonalityDensity

#print axioms GonalityDensity.derivativeCutHeightBound_le_original
#print axioms GonalityDensity.log_derivative_support_cost_le

#print axioms GonalityDensity.exists_uniform_derivative_height_cost
