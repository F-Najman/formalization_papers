import DensityMordellLangRationalLiteralFrameHeight

/-! # The literal frame bound using the actual forward weighted difference -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory MonObj MvPolynomial Finset Height
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
local notation "S" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over S)

set_option backward.isDefEq.respectTransparency false in
/-- For the literal frame on a rational tuple, the forward difference
height gives the same lower estimate after adding its fixed comparison
loss to the cut budget. -/
theorem literalDyadicFrame_forward_height_lower
    (D : AbelianProjectiveHeightData J) (m d : ℕ)
    (Q : ℕ → ℕ → Bool → D.index × D.index × D.index → (Fin d → D.index) →
      MvPolynomial ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) k)
    (hLaw : DyadicFrameTensorEvaluation D m d Q)
    {n N : ℕ} (idx : Fin (N+2) ≃ D.index) {Y : Fin (n+1) → Over S}
    (j : ∀ i, Y i ⟶ J.toOver) (q : U ⟶ ∏ᶜ Y)
    (r : Fin (n+1) → ℕ) (p : ℕ) (b : Fin n → D.index × D.index × D.index)
    (G : (Fin n → Fin (N+2)) → MvPolynomial (Σ _ : Fin (n+1), D.index) k)
    (hG : ∀ f, G f = literalDyadicFrameSigma
      (fun i l => Q (r i.succ) (r i.castSucc) true (b i) (fun _ => l)) p (fun i => idx (f i)))
    (cost : Fin (n+1) → ℝ) (hcost : ∀ i, 1 ≤ cost i) :
    let a (i : Fin (n+1)) : ℕ := 2^r i
    let x (i : Fin (n+1)) := Additive.ofMul (q ≫ Pi.π Y i ≫ j i)
    let z (i : Fin (n+1)) := D.coordinates (x i)
    let g (f : Fin n → Fin (N+2)) :=
      aeval (fun q' : Σ _ : Fin (n+1), D.index => z q'.1 q'.2) (G f)
    let ht (i : Fin (n+1)) := D.pointHeight (x i).toMul
    let T := ∑ i : Fin n, ((a i.castSucc : ℝ)^2*ht i.castSucc + (a i.succ : ℝ)^2*ht i.succ)
    let H := ∑ i, (a i : ℝ)^2*cost i
    let W := 6*D.comparisonBound + (n:ℝ)*(2*D.comparisonBound)
    let Δ := rationalAbelianProductHeight D.pointHeight (q ≫ weightedAbelianDifference j a)
    (∃ f, g f ≠ 0) →
    ((d*p : ℕ) : ℝ)*(2*T-Δ-W*H) ≤ Height.logHeight g := by
  classical
  intro a x z g ht T H W Δ hne
  let eFrame : ULift.{u} (Fin n → Fin (N+2)) ≃ (Fin n → D.index) :=
    Equiv.ulift.trans (Equiv.piCongrRight fun _ => idx)
  have hEval (f : ULift.{u} (Fin n → Fin (N+2))) :
      aeval (fun q' : Σ _ : Fin (n+1), D.index => z q'.1 q'.2)
        (literalDyadicFrameSigma
          (fun i l => Q (r i.succ) (r i.castSucc) true (b i) (fun _ => l)) p (eFrame f)) = g f.down :=
    congrArg (aeval (fun q' : Σ _ : Fin (n+1), D.index => z q'.1 q'.2)) (hG f.down).symm
  have hnz : ∃ f : ULift.{u} (Fin n → Fin (N+2)), aeval
      (fun q' : Σ _ : Fin (n+1), D.index => z q'.1 q'.2)
        (literalDyadicFrameSigma
          (fun i l => Q (r i.succ) (r i.castSucc) true (b i) (fun _ => l)) p (eFrame f)) ≠ 0 := by
    obtain ⟨f,hf⟩ := hne
    exact ⟨⟨f⟩, (hEval ⟨f⟩) ▸ hf⟩
  have hl := literalDyadicFrame_height_at_rational_tuple D m d Q hLaw x r p b z
    (fun _ => 1) (fun _ => one_ne_zero) (by intro i l; simp [z]) eFrame hnz cost hcost
  have hcoord := funext hEval
  have hHeight : Height.logHeight (fun f : ULift.{u} (Fin n → Fin (N+2)) =>
      aeval (fun q' : Σ _ : Fin (n+1), D.index => z q'.1 q'.2)
        (literalDyadicFrameSigma
          (fun i l => Q (r i.succ) (r i.castSucc) true (b i) (fun _ => l)) p (eFrame f))) =
      Height.logHeight g := by
    change Height.logHeight _ = _
    rw [hcoord]
    exact Height.logHeight_comp_equiv Equiv.ulift g
  have hLower := hl.trans_eq hHeight
  have hR : (∑ i : Fin n, D.pointHeight
      (a i.castSucc • x i.castSucc - a i.succ • x i.succ).toMul) ≤
      Δ + n*(2*D.comparisonBound) := reversed_difference_height_le_actual D j a q
  have ha (i : Fin (n+1)) : (1:ℝ) ≤ a i :=
    by exact_mod_cast (show 0 < a i from pow_pos (by decide) _)
  have hH : (1:ℝ) ≤ H :=
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (ha 0)) (hcost 0)).trans
      (Finset.single_le_sum (f := fun i => (a i : ℝ)^2*cost i)
        (fun i _ => mul_nonneg (sq_nonneg _) (zero_le_one.trans (hcost i))) (Finset.mem_univ _))
  have he := mul_le_mul_of_nonneg_left hH
    (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) D.comparisonBound_nonnegative))
  apply le_trans _ hLower
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change 2*T-Δ-W*H ≤ 2*T -
    (∑ i : Fin n, D.pointHeight (a i.castSucc • x i.castSucc - a i.succ • x i.succ).toMul) -
    6*D.comparisonBound*H
  dsimp only [W]
  nlinarith only [hR,he]

#print axioms literalDyadicFrame_forward_height_lower

end GonalityDensity
