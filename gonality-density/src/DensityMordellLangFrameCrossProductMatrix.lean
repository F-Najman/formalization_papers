import DensityMordellLangActualFieldTensorRows
import DensityMordellLangPolynomialColumnTests

/-! # Exact cross-product matrices for the bounded arithmetic frame -/

namespace GonalityDensity

open Matrix Finset Height AdmissibleAbsValues

private def frameCrossCoefficient {k I N W : Type*} [Field k] [DecidableEq I] [DecidableEq N]
    (z : I → W → k) (p : I × I) : Matrix (N × W) (I × N) k := fun l j ↦
  if l.1 = j.2 then (if j.1 = p.1 then z p.2 l.2 else 0) -
    (if j.1 = p.2 then z p.1 l.2 else 0) else 0

private theorem logHeight_frameCrossCoefficient_le {k I N W : Type*}
    [Field k] [NumberField k] [Fintype I] [Fintype N] [Fintype W] [DecidableEq I] [DecidableEq N]
    (z : I → W → k) (p : I × I) :
    (frameCrossCoefficient (N := N) z p).logHeight ≤
      logHeightAff (fun a : I × W ↦ z a.1 a.2) := by
  let c (a : I × W) := z a.1 a.2
  let v (a : (N × W) × (I × N)) := frameCrossCoefficient z p a.1 a.2
  rw [Matrix.logHeight_def]
  have he (w : AbsoluteValue k ℝ) (a) : w (v a) ≤ max (⨆ i, w (c i)) 1 := by
    obtain ⟨⟨t,l⟩,i,j⟩ := a
    have hz (x : I) := coefficient_le_tupleSup w c (Or.inr ⟨(x,l),rfl⟩ : c (x,l) = 0 ∨ ∃ q, c (x,l) = c q)
    change w (if t=j then (if i=p.1 then z p.2 l else 0) -
      (if i=p.2 then z p.1 l else 0) else 0) ≤ _
    split_ifs with h h₁ h₂ h₂
    · have h' : p.1 = p.2 := h₁.symm.trans h₂
      rw [h',sub_self,map_zero]
      exact zero_le_one.trans (le_max_right _ _)
    · rw [sub_zero]
      exact (hz _).trans (le_max_left _ _)
    · rw [zero_sub,AbsoluteValue.map_neg]
      exact (hz _).trans (le_max_left _ _)
    · rw [sub_zero,map_zero]
      exact zero_le_one.trans (le_max_right _ _)
    · rw [map_zero]
      exact zero_le_one.trans (le_max_right _ _)
  have ht := logHeightAff_le_of_local_affineFactor_pow c v 1 le_rfl 1
    (fun w _ a ↦ by simpa only [one_mul,pow_one] using he w a)
    (fun w a ↦ by simpa only [pow_one] using he w.val a)
  exact (Height.logHeight_le_logHeightAff v).trans (by simpa only [Real.log_one,mul_zero,
    zero_add,Nat.cast_one,one_mul] using ht)

/-- One matrix tests compatibility with every entry of the polynomial
frame. Its rows cost the joint height of the frame coefficients once,
plus the row cost of the tensor monomial tests and the logarithm of their
column count. This estimate is uniform in all numerator coefficients. -/
theorem exists_matrix_testing_frame_crossProducts {k T I N W R : Type*}
    [Field k] [NumberField k] [CommRing T] [Algebra k T]
    [Fintype I] [Fintype N] [Fintype W] [Fintype R]
    (v : N → T) (g : W → T) (z : I → W → k)
    (M : Matrix R (N × W) k)
    (hM : ∀ c : N × W → k, M *ᵥ c = 0 ↔
      (∑ t, c t • (v t.1 * g t.2)) = 0) (H : ℝ) (hH : ∀ p, logHeightAff (M.row p) ≤ H) :
    ∃ B : Matrix ((I × I) × R) (I × N) k,
      (∀ r, Height.logHeight (B.row r) ≤ totalWeight k * Real.log (Nat.card (N × W)) +
        H + logHeightAff (fun a : I × W ↦ z a.1 a.2)) ∧
      ∀ c : I × N → k, B *ᵥ c = 0 ↔
        let num (i : I) := ∑ t, c (i,t) • v t
        let frame (i : I) := ∑ l, z i l • g l
        ∀ i j, num i * frame j = num j * frame i := by
  classical
  let P (p : I × I) := frameCrossCoefficient (N := N) z p
  let B : Matrix ((I × I) × R) (I × N) k := fun t j ↦ (M*P t.1) t.2 j
  have ht (r : R) (p : I × I) :
      Height.logHeight ((M*P p).row r) ≤ totalWeight k * Real.log (Nat.card (N × W)) +
        H + logHeightAff (fun a : I × W ↦ z a.1 a.2) := by
    let row : Matrix Unit (N × W) k := fun _ j ↦ M r j
    have hh := Matrix.logHeight_mul_le row (P p)
    have h₁ : row.logHeight = Height.logHeight (M.row r) := by
      rw [Matrix.logHeight_def]
      exact Height.logHeight_comp_equiv (Equiv.punitProd _) (M.row r)
    have h₂ : (row*P p).logHeight = Height.logHeight ((M*P p).row r) := by
      rw [Matrix.logHeight_def]
      exact Height.logHeight_comp_equiv (Equiv.punitProd _) ((M*P p).row r)
    rw [h₁,h₂] at hh
    exact hh.trans (add_le_add (add_le_add le_rfl ((Height.logHeight_le_logHeightAff _).trans (hH _)))
      (logHeight_frameCrossCoefficient_le _ _))
  refine ⟨B,fun r ↦ ht r.2 r.1,?_⟩
  intro c
  let num (i : I) := ∑ t, c (i,t) • v t
  let frame (i : I) := ∑ l, z i l • g l
  change B *ᵥ c = 0 ↔ ∀ i j, num i * frame j = num j * frame i
  have hcol (p : I × I) (j : I × N) :
      (∑ t : N × W, P p t j • (v t.1 * g t.2)) =
        (if j.1 = p.1 then v j.2 * frame p.2 else 0) -
        (if j.1 = p.2 then v j.2 * frame p.1 else 0) := by
    simp only [P,frameCrossCoefficient,Fintype.sum_prod_type,ite_smul,zero_smul,sub_smul,
      Finset.sum_ite_irrel,Finset.sum_sub_distrib,Finset.sum_const_zero,frame,
      Finset.mul_sum,mul_smul_comm]
    simp
  have hrow (p : I × I) : (M*P p) *ᵥ c = 0 ↔ num p.1 * frame p.2 = num p.2 * frame p.1 := by
    rw [mulVec_composedSectionTest_iff _ M hM]
    simp_rw [hcol]
    simp [Fintype.sum_prod_type,smul_sub,Finset.sum_sub_distrib,Finset.sum_ite_irrel,
      num,Finset.sum_mul,sub_eq_zero]
  constructor
  · intro h i j
    apply (hrow (i,j)).mp
    funext r
    exact congrFun h ((i,j),r)
  · intro h
    funext r
    exact congrFun ((hrow r.1).mpr (h r.1.1 r.1.2)) r.2

end GonalityDensity

#print axioms GonalityDensity.exists_matrix_testing_frame_crossProducts
