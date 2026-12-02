import DensityMordellLangAffineHeightLocalProduct
import DensityMordellLangFormalBlockRadius
import Mathlib.NumberTheory.Height.NumberField

/-! # Arithmetic jet bounds with independent chart radii in every block -/

open Finset MvPolynomial Finsupp Height Height.AdmissibleAbsValues NumberField

namespace GonalityDensity

universe uη uI uJ

variable {F κ : Type*} {η : Type uη} {J : Type uJ} {I : κ → Type uI}
  {σ : κ → Type*} [Field F] [NumberField F] [Fintype κ] [Finite η] [Finite J]
  [∀ i, Finite (I i)]

/-- The usual affine local factor for a finite tuple. -/
noncomputable def affineLocalFactor {α : Type*} (v : AbsoluteValue F ℝ) (x : α → F) : ℝ :=
  max (⨆ i, v (x i)) 1

private theorem iSup_ulift_eq {α : Type*} (x : α → ℝ) :
    (⨆ i : ULift α, x i.down) = ⨆ i, x i :=
  Equiv.ulift.iSup_congr fun _ => rfl

private theorem logHeightAff_ulift_eq {α : Type*} [Finite α] (x : α → F) :
    logHeightAff (fun i : ULift α => x i.down) = logHeightAff x :=
  logHeightAff_comp_equiv Equiv.ulift x

set_option backward.isDefEq.respectTransparency false in
/-- Local estimates with one derivative radius per block yield a height
penalty depending on the order in each block separately. -/
theorem logHeightAff_blockSection_coefficients_le
    (z : η → MvPowerSeries (Σ i, σ i) F) (a : η → F)
    (x : ∀ i, I i → F) (K : κ → ℝ) (hK : ∀ i, 1 ≤ K i) (E : κ → ℕ)
    (b : η → κ) (R : κ → ℕ) (Q : J → MvPolynomial η F)
    (hQ : ∀ j, ∀ m ∈ (Q j).support, ∀ i, monomialBlockDegree b m i ≤ R i)
    (d : (Σ i, σ i) →₀ ℕ) (C : ℕ)
    (hC : ∀ j, formalPolynomialJetCount (Q j) d ≤ C)
    (hArch : ∀ v ∈ archAbsVal (K := F), ∀ j e,
      v (MvPowerSeries.coeff e (z j)) ≤
        affineLocalFactor v (fun q : {q // b q = b j} => a q.val) *
        Additive.toMul (formalBlockRadius (fun i => K i * affineLocalFactor v (x i) ^ E i) e))
    (hFinite : ∀ v : nonarchAbsVal (K := F), ∀ j e,
      v.val (MvPowerSeries.coeff e (z j)) ≤
        affineLocalFactor v.val (fun q : {q // b q = b j} => a q.val) *
        Additive.toMul (formalBlockRadius (fun i => affineLocalFactor v.val (x i) ^ E i) e)) :
    let c (q : Σ j : J, (Q j).support) := (Q q.1).coeff q.2
    logHeightAff (fun j => MvPowerSeries.coeff d (aeval z (Q j))) ≤
      totalWeight F * Real.log (max 1 (C : ℝ) * ∏ i, K i ^ formalBlockJetDegree i d) +
      logHeightAff c + (∑ i, R i * logHeightAff (fun j : {j // b j = i} => a j.val)) +
      ∑ i, (E i * formalBlockJetDegree i d : ℕ) * logHeightAff (x i) := by
  classical
  intro c
  let L (v : AbsoluteValue F ℝ) (i : κ) := affineLocalFactor v (x i)
  let M (v : AbsoluteValue F ℝ) (i : κ) := affineLocalFactor v (fun j : {j // b j = i} => a j.val)
  let H (v : AbsoluteValue F ℝ) := affineLocalFactor v c
  let n (i : κ) := formalBlockJetDegree i d
  let B₀ := max 1 (C : ℝ) * ∏ i, K i ^ n i
  have hL (v) (i) : 1 ≤ L v i := le_max_right _ _
  have hM (v) (i) : 1 ≤ M v i := le_max_right _ _
  have hH (v) : 0 ≤ H v := zero_le_one.trans (le_max_right _ _)
  have hB₀ : 1 ≤ B₀ := one_le_mul_of_one_le_of_one_le (le_max_left _ _)
    (Finset.one_le_prod₀ fun i _ => one_le_pow₀ (hK i))
  have hCoeff v j m (hm : m ∈ (Q j).support) : v ((Q j).coeff m) ≤ H v :=
    (le_ciSup (Finite.bddAbove_range (fun q => v (c q))) ⟨j, ⟨m, hm⟩⟩).trans (le_max_left _ _)
  let T : Option (κ ⊕ κ) → Type (max uη uI uJ)
    | none => ULift.{max uη uI uJ} (Σ j : J, (Q j).support)
    | Option.some (.inl i) => ULift.{max uη uI uJ} {j : η // b j = i}
    | Option.some (.inr i) => ULift.{max uη uI uJ} (I i)
  have : ∀ j, Finite (T j) := by
    intro j
    rcases j with _ | (i | i) <;> dsimp only [T] <;> infer_instance
  let X : ∀ j, T j → F
    | none, q => c q.down
    | Option.some (.inl _), q => a q.down.val
    | Option.some (.inr i), q => x i q.down
  let α : Option (κ ⊕ κ) → ℕ
    | none => 1
    | Option.some (.inl i) => R i
    | Option.some (.inr i) => E i * n i
  have hFactors (v : AbsoluteValue F ℝ) :
      (∏ i, max (⨆ j, v (X i j)) 1 ^ α i) =
        H v * ((∏ i, M v i ^ R i) * ∏ i, L v i ^ (E i * n i)) := by
    rw [Fintype.prod_option, Fintype.prod_sum_type]
    have h₁ : (⨆ j : T none, v (X none j)) = ⨆ j, v (c j) :=
      iSup_ulift_eq (fun j => v (c j))
    have h₂ (i : κ) : (⨆ j : T (.some (.inl i)), v (X (.some (.inl i)) j)) =
        ⨆ j : {j : η // b j = i}, v (a j.val) :=
      iSup_ulift_eq (fun j : {j : η // b j = i} => v (a j.val))
    have h₃ (i : κ) : (⨆ j : T (.some (.inr i)), v (X (.some (.inr i)) j)) = ⨆ j, v (x i j) :=
      iSup_ulift_eq (fun j => v (x i j))
    simp [α, h₁, h₂, h₃, H, L, M, affineLocalFactor]
  have hHeights :
      (∑ i, α i * logHeightAff (X i)) =
        logHeightAff c + (∑ i, R i * logHeightAff (fun j : {j // b j = i} => a j.val)) +
          ∑ i, (E i * n i : ℕ) * logHeightAff (x i) := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    have h₁ : logHeightAff (X none) = logHeightAff c := logHeightAff_ulift_eq c
    have h₂ (i : κ) : logHeightAff (X (.some (.inl i))) =
        logHeightAff (fun j : {j : η // b j = i} => a j.val) :=
      logHeightAff_ulift_eq (fun j : {j : η // b j = i} => a j.val)
    have h₃ (i : κ) : logHeightAff (X (.some (.inr i))) = logHeightAff (x i) :=
      logHeightAff_ulift_eq (x i)
    simp only [α, Nat.cast_one, one_mul, h₁, h₂, h₃, add_assoc]
  have hp (v : AbsoluteValue F ℝ) :
      Additive.toMul (formalBlockRadius (fun i => K i * L v i ^ E i) d) =
        (∏ i, K i ^ n i) * ∏ i, L v i ^ (E i * n i) := by
    change (∏ i, (K i * L v i ^ E i) ^ n i) = _
    simp only [mul_pow, pow_mul, Finset.prod_mul_distrib]
  have hq (v : AbsoluteValue F ℝ) :
      Additive.toMul (formalBlockRadius (fun i => L v i ^ E i) d) =
        ∏ i, L v i ^ (E i * n i) := by
    change (∏ i, (L v i ^ E i) ^ n i) = _
    simp only [pow_mul]
  have hAr (v : AbsoluteValue F ℝ) (hv : v ∈ archAbsVal (K := F)) (j : J) :
      v (MvPowerSeries.coeff d (aeval z (Q j))) ≤
        B₀ * ∏ i, max (⨆ q, v (X i q)) 1 ^ α i := by
    rw [hFactors]
    let B (i : κ) := K i * L v i ^ E i
    have hB i : 0 ≤ B i := mul_nonneg (zero_le_one.trans (hK i))
      (pow_nonneg (zero_le_one.trans (hL v i)) _)
    have h := abv_coeff_formal_polynomial_section_profile_le v z (Q j) b (M v) R (hM v)
      (formalBlockRadius B) (H v) (formalBlockRadius_nonneg B hB) (hH v) (hArch v hv)
      (hCoeff v j) (hQ j) d
    dsimp only [B] at h
    rw [hp] at h
    refine h.trans ?_
    unfold B₀
    calc
      _ = (formalPolynomialJetCount (Q j) d : ℝ) *
          ((∏ i, K i ^ n i) * (H v * ((∏ i, M v i ^ R i) * ∏ i, L v i ^ (E i * n i)))) := by ring
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr (hC j)).trans (le_max_right _ _))
        exact mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (zero_le_one.trans (hK i)) _)
          (mul_nonneg (hH v) (mul_nonneg
            (Finset.prod_nonneg fun i _ => pow_nonneg (zero_le_one.trans (hM v i)) _)
            (Finset.prod_nonneg fun i _ => pow_nonneg (zero_le_one.trans (hL v i)) _)))
  have hNon (v : nonarchAbsVal (K := F)) (j : J) :
      v.val (MvPowerSeries.coeff d (aeval z (Q j))) ≤
        ∏ i, max (⨆ q, v.val (X i q)) 1 ^ α i := by
    rw [hFactors, ← hq]
    let B (i : κ) := L v.val i ^ E i
    have hB i : 0 ≤ B i := pow_nonneg (zero_le_one.trans (hL v.val i)) _
    exact abv_coeff_formal_polynomial_section_profile_le_of_isNonarchimedean
      v.val (Height.AdmissibleAbsValues.isNonarchimedean _ v.property) z (Q j) b (M v.val) R (hM v.val)
      (formalBlockRadius B) (H v.val) (formalBlockRadius_nonneg B hB) (hH v.val) (hFinite v)
      (hCoeff v.val j) (hQ j) d
  have h := logHeightAff_le_of_local_affineFactors_pow X _ B₀ hB₀ α hAr hNon
  rw [hHeights] at h
  simpa only [B₀, n, add_assoc] using h

end GonalityDensity

#print axioms GonalityDensity.logHeightAff_blockSection_coefficients_le
