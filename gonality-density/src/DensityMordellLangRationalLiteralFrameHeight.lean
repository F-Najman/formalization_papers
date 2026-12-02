import DensityMordellLangLiteralDyadicFrame
import DensityMordellLangDyadicFrameTensorEvaluation
import DensityMordellLangConcretePureFrameHeight
import DensityMordellLangAbelianVojtaGap

/-! # Evaluation of the literal dyadic frame at the original rational point -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory MonObj MvPolynomial Finset Height
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
local notation "S" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over S)
local notation "T" => Additive (U ⟶ J.toOver)

set_option maxHeartbeats 1300000 in
/-- A fixed choice of dyadic addition laws that survives at the rational
tuple has the height of the actual pure frame of adjacent sums. This uses
the same choice that supplied the generic compatibility equations. -/
theorem literalDyadicFrame_height_at_rational_tuple
    (D : AbelianProjectiveHeightData J) (m d : ℕ)
    (Q : ℕ → ℕ → Bool → D.index × D.index × D.index → (Fin d → D.index) →
      MvPolynomial ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) k)
    (hLaw : DyadicFrameTensorEvaluation D m d Q) {n : ℕ}
    (x : Fin (n+1) → T) (r : Fin (n+1) → ℕ) (p : ℕ)
    (b : Fin n → D.index × D.index × D.index)
    (V : Fin (n+1) → D.index → k) (t : Fin (n+1) → k)
    (ht : ∀ i, t i ≠ 0) (hV : ∀ i a, V i a = t i * D.coordinates (x i) a)
    {I : Type u} [Finite I] (e : I ≃ (Fin n → D.index)) :
    let P (i : Fin n) (j : D.index) := Q (r i.succ) (r i.castSucc) true (b i) (fun _ ↦ j)
    let g (j : I) := aeval (fun q : Σ _ : Fin (n+1), D.index ↦ V q.1 q.2)
      (literalDyadicFrameSigma P p (e j))
    (∃ j, g j ≠ 0) →
      ∀ (cost : Fin (n+1) → ℝ), (∀ i, 1 ≤ cost i) →
      let w (i : Fin (n+1)) : ℕ := 2 ^ r i
      ((d*p : ℕ) : ℝ)*(2*(∑ i : Fin n,
        ((w i.castSucc : ℝ)^2*D.pointHeight (x i.castSucc).toMul +
          (w i.succ : ℝ)^2*D.pointHeight (x i.succ).toMul)) -
        (∑ i : Fin n, D.pointHeight (w i.castSucc • x i.castSucc - w i.succ • x i.succ).toMul) -
        (6*D.comparisonBound)*∑ i, (w i : ℝ)^2*cost i) ≤ Height.logHeight g := by
  classical
  intro P g ⟨j₀,hj₀⟩ cost hcost w
  have law := hLaw (AlgHom.id k k)
  have he : Spec.algebraMap k k = 𝟙 S := by
    simp only [Spec.algebraMap,Algebra.algebraMap_self,CommRingCat.ofHom_id,Spec.map_id]
  dsimp only at law
  rw [he] at law
  have rep (y : T) : y.toMul.left ≫ D.embedding =
      polynomialProjectivePointOver (k:=k) (D.coordinates y) (D.coordinates_nonzero y) := by
    rw [polynomialProjectivePointOver_self,D.representsPoint]
  obtain ⟨all,_⟩ := law D.coordinates D.coordinates_nonzero rep x r V t ht hV
  let evalP (i : Fin n) (a : D.index) : k :=
    aeval (Sum.elim (fun v : Fin (m+1) → D.index ↦ ∏ j, V i.succ (v j))
      (fun v : Fin (m+1) → D.index ↦ ∏ j, V i.castSucc (v j))) (P i a)
  choose c hc using fun i : Fin n ↦ all i (b i)
  have eqP (i : Fin n) (a : D.index) : evalP i a = c i *
      D.coordinates (w i.castSucc • x i.castSucc + w i.succ • x i.succ) a ^ d := by
    rw [add_comm (w i.castSucc • x i.castSucc) (w i.succ • x i.succ)]
    simpa only [evalP,P,w,AlgHom.id_apply] using hc i a
  have eqg (j : I) : g j = ∏ i, (evalP i (e j i))^p :=
    aeval_literalDyadicFrameSigma P p (e j) _
  let c₀ := ∏ i, (c i)^p
  have hframe (j : I) : g j = c₀ * ∏ i, (D.coordinates
      (w i.castSucc • x i.castSucc + w i.succ • x i.succ) (e j i))^(d*p) := by
    rw [eqg]
    simp only [eqP,mul_pow,← pow_mul,Finset.prod_mul_distrib,c₀]
  have hc₀ : c₀ ≠ 0 := by
    intro hz
    exact hj₀ (by rw [hframe,hz,zero_mul])
  exact projectiveHeight_pure_sum_frame_lower_of_coordinates D w (fun _ ↦ pow_pos (by decide) _) x
    (d*p) c₀ hc₀ cost hcost e g hframe

/-- Reversing all adjacent differences in projective height costs at most
twice the canonical-height comparison error per edge. -/
theorem reversed_difference_height_le_actual
    (D : AbelianProjectiveHeightData J) {n : ℕ} {Y : Fin (n+1) → Over S}
    (j : ∀ i, Y i ⟶ J.toOver) (w : Fin (n+1) → ℕ) (p : U ⟶ ∏ᶜ Y) :
    let x (i : Fin (n+1)) : T := Additive.ofMul (p ≫ Pi.π Y i ≫ j i)
    (∑ i : Fin n, D.pointHeight (w i.castSucc • x i.castSucc - w i.succ • x i.succ).toMul) ≤
      rationalAbelianProductHeight D.pointHeight (p ≫ weightedAbelianDifference j w) +
        n * (2*D.comparisonBound) := by
  intro x
  have h (u v : T) : D.pointHeight (u-v).toMul ≤ D.pointHeight (v-u).toMul + 2*D.comparisonBound := by
    have hu := (abs_le.mp (D.height_comparison (u-v))).1
    have hv := (abs_le.mp (D.height_comparison (v-u))).2
    rw [D.quadraticHeight.map_sub u v] at hu
    change -D.comparisonBound ≤ D.quadraticHeight (v-u) - D.pointHeight (u-v).toMul at hu
    change D.quadraticHeight (v-u) - D.pointHeight (v-u).toMul ≤ D.comparisonBound at hv
    linarith
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin n) _ ↦ h (w i.castSucc • x i.castSucc) (w i.succ • x i.succ))
  rw [Finset.sum_add_distrib] at hs
  have hterm (i : Fin n) : (w i.succ • x i.succ - w i.castSucc • x i.castSucc).toMul =
      (p ≫ weightedAbelianDifference j w ≫ Pi.π (fun _ : Fin n ↦ J.toOver) i) := by
    rw [comp_weightedAbelianDifference_π]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_pow,x]
    rfl
  simpa only [rationalAbelianProductHeight,Category.assoc,hterm,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hs

end GonalityDensity

#print axioms GonalityDensity.literalDyadicFrame_height_at_rational_tuple
#print axioms GonalityDensity.reversed_difference_height_le_actual
