import TauCeti.NumberTheory.Height.Affine

/-! # Local products of affine height factors -/

open Finset Height Height.AdmissibleAbsValues

namespace GonalityDensity

variable {F κ J : Type*} [Field F] [AdmissibleAbsValues F] [Fintype κ] [Finite J]
  {I : κ → Type*} [∀ i, Finite (I i)]

/-- A product of powers of separate affine local factors gives the sum of
the corresponding logarithmic heights, with a constant at infinite places. -/
theorem logHeightAff_le_of_local_affineFactors_pow
    (x : ∀ i, I i → F) (z : J → F) (C : ℝ) (hC : 1 ≤ C) (E : κ → ℕ)
    (hArch : ∀ v ∈ archAbsVal (K := F), ∀ j,
      v (z j) ≤ C * ∏ i, max (⨆ k, v (x i k)) 1 ^ E i)
    (hFinite : ∀ v : nonarchAbsVal (K := F), ∀ j,
      v.val (z j) ≤ ∏ i, max (⨆ k, v.val (x i k)) 1 ^ E i) :
    logHeightAff z ≤ totalWeight F * Real.log C + ∑ i, E i * logHeightAff (x i) := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · rw [Subsingleton.elim z 0, logHeightAff_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hC))
      (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (logHeightAff_nonneg _))
  let L (i : κ) (v : AbsoluteValue F ℝ) := max (⨆ k, v (x i k)) 1
  let Z (v : AbsoluteValue F ℝ) := max (⨆ j, v (z j)) 1
  have hL i v : 1 ≤ L i v := le_max_right _ _
  let M (v : AbsoluteValue F ℝ) := ∏ i, L i v ^ E i
  have hM v : 1 ≤ M v := Finset.one_le_prod₀ fun i _ => one_le_pow₀ (hL i v)
  have hA (v) (hv : v ∈ archAbsVal (K := F)) : Z v ≤ C * M v :=
    max_le (ciSup_le (hArch v hv)) (one_le_mul_of_one_le_of_one_le hC (hM v))
  have hN (v : nonarchAbsVal (K := F)) : Z v.val ≤ M v.val :=
    max_le (ciSup_le (hFinite v)) (hM v.val)
  have hAprod := Multiset.prod_map_le_prod_map₀ Z
    (fun v => C * M v) (fun v _ => zero_le_one.trans (le_max_right _ _)) hA
  have hSupp (i : κ) :
      (fun v : nonarchAbsVal (K := F) => L i v.val ^ E i).HasFiniteMulSupport :=
    (hasFiniteMulSupport_max_iSup_nonarchAbsVal (x i)).pow _
  have hSuppM : (fun v : nonarchAbsVal (K := F) => M v.val).HasFiniteMulSupport := by
    exact Function.HasFiniteMulSupport.prod hSupp Finset.univ
  have hNprod := finprod_le_finprod₀ (hasFiniteMulSupport_max_iSup_nonarchAbsVal z)
    (fun v => zero_le_one.trans (le_max_right _ _)) hSuppM hN
  have hAprod' :
      (Multiset.map Z (archAbsVal (K := F))).prod ≤
        C ^ totalWeight F * (∏ i, ((archAbsVal.map (L i)).prod) ^ E i) := by
    refine hAprod.trans_eq ?_
    unfold M
    rw [Multiset.prod_map_mul, Multiset.prod_map_prod,
      show (fun _ : AbsoluteValue F ℝ => C) = Function.const _ C from rfl, Multiset.map_const,
      Multiset.prod_replicate]
    congr 1
    exact Finset.prod_congr rfl fun i _ => Multiset.prod_map_pow
  have hNprod' :
      (∏ᶠ v : nonarchAbsVal (K := F), Z v.val) ≤
        ∏ i, (∏ᶠ v : nonarchAbsVal (K := F), L i v.val) ^ E i := by
    refine hNprod.trans_eq ?_
    unfold M
    rw [finprod_prod_comm _ _ fun i _ => hSupp i]
    exact Finset.prod_congr rfl fun i _ =>
      (finprod_pow (hasFiniteMulSupport_max_iSup_nonarchAbsVal (x i)) (E i)).symm
  have hBound : mulHeightAff z ≤ C ^ totalWeight F * ∏ i, mulHeightAff (x i) ^ E i := by
    rw [mulHeightAff_eq z]
    conv_rhs => arg 2; arg 2; intro i; rw [mulHeightAff_eq, mul_pow]
    rw [Finset.prod_mul_distrib, ← mul_assoc]
    exact mul_le_mul hAprod' hNprod'
      (finprod_nonneg fun _ => zero_le_one.trans (le_max_right _ _))
      (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) (Finset.prod_nonneg fun i _ =>
        pow_nonneg (Multiset.prod_map_nonneg fun v _ => zero_le_one.trans (hL i v)) _))
  have h := Real.log_le_log (mulHeightAff_pos z) hBound
  rw [Real.log_mul (pow_pos (zero_lt_one.trans_le hC) _).ne'
    (Finset.prod_ne_zero_iff.mpr fun i _ => (pow_pos (mulHeightAff_pos _) _).ne'),
    Real.log_pow, Real.log_prod (fun i _ => (pow_pos (mulHeightAff_pos _) _).ne'),
    ← logHeightAff_eq_log_mulHeightAff] at h
  simpa only [Real.log_pow, ← logHeightAff_eq_log_mulHeightAff] using h

omit [Fintype κ] [Finite J] [∀ i, Finite (I i)] in
/-- The affine height of the coordinate ratios in a projective chart equals
the projective height of the original coordinate vector. -/
theorem logHeightAff_coordinateRatios {α : Type*} [Finite α]
    (x : α → F) (i : α) (hi : x i ≠ 0) :
    logHeightAff (fun j => x j / x i) = Height.logHeight x := by
  let y (j : α) := x j / x i
  have hy : y i = 1 := div_self hi
  have hscale : Height.logHeight y = Height.logHeight x := by
    have he : y = (x i)⁻¹ • x := by
      funext j
      exact div_eq_inv_mul _ _
    rw [he, Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hi)]
  suffices logHeightAff y = Height.logHeight y by exact this.trans hscale
  apply le_antisymm _ (Height.logHeight_le_logHeightAff _)
  have he : (fun j : Option α => j.elim 1 y) = y ∘ (fun j => j.elim i id) := by
    funext j
    cases j <;> simp [hy]
  rw [Height.logHeightAff_eq_log_mulHeightAff, Height.mulHeightAff_def,
    ← Height.logHeight_eq_log_mulHeight, he]
  exact Height.logHeight_comp_le _ y

end GonalityDensity

#print axioms GonalityDensity.logHeightAff_le_of_local_affineFactors_pow
#print axioms GonalityDensity.logHeightAff_coordinateRatios
