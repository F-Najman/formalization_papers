import DensityMordellLangDyadicFrameHeight
import DensityMordellLangSelectedChartPointHeight

/-! # Sharp point heights on the normalized charts in the Vojta inequality -/

open Finset Height AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

/-- Normalizing the image of a projective point by any nonzero linear
coordinate gives an affine height bound with leading coefficient one. -/
theorem logHeightAff_linear_ratio_center_le_sharp
    {k α β : Type*} [Field k] [NumberField k] [Fintype α] [Finite β]
    (x : α → k) (ℓ : α → k) (M : β → α → k)
    (hℓ : (∑ j, ℓ j * x j) ≠ 0) :
    logHeightAff (fun i ↦ (∑ j, M i j * x j) / ∑ j, ℓ j * x j) ≤
      totalWeight k * Real.log (Nat.card α) +
        Height.logHeight (fun b : Option β × α ↦ b.1.elim ℓ M b.2) + Height.logHeight x := by
  let L (b : Option β × α) := b.1.elim ℓ M b.2
  let y (b : Option β) := ∑ j, L (b,j) * x j
  have hn : y none ≠ 0 := hℓ
  have he : (fun b : Option β ↦ b.elim 1 (fun i ↦ (∑ j, M i j * x j) / ∑ j, ℓ j * x j)) =
      (y none)⁻¹ • y := by
    funext b
    cases b <;> simp [y,L,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul,hℓ]
  rw [logHeightAff_eq_log_mulHeightAff, mulHeightAff_def, ← logHeight_eq_log_mulHeight, he,
      logHeight_smul_eq_logHeight _ (inv_ne_zero hn)]
  exact logHeight_linearMap_apply_le L x

universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
local notation "T" => Additive ((𝟙_ (Over (Spec (CommRingCat.of k)))) ⟶ J.toOver)

/-- The pure powers used as generators of the complementary line have
height exactly the ray parameter times the sum of the adjacent point heights.
A common nonzero choice of trivialization does not affect the result. -/
theorem projectiveHeight_pure_sum_frame (D : AbelianProjectiveHeightData J)
    {n : ℕ} (a : Fin (n+1) → ℕ) (x : Fin (n+1) → T) (s : ℕ)
    (c : k) (hc : c ≠ 0) :
    letI := D.finiteIndex
    let z (i : Fin n) := a i.castSucc • x i.castSucc + a i.succ • x i.succ
    Height.logHeight (fun j : Fin n → D.index ↦ c * ∏ i, (D.coordinates (z i) (j i))^s) =
      (s : ℝ) * ∑ i, D.pointHeight (z i).toMul := by
  classical
  let := D.finiteIndex
  intro z
  let v (j : Fin n → D.index) := ∏ i, D.coordinates (z i) (j i)
  have he : (fun j : Fin n → D.index ↦ c * ∏ i, (D.coordinates (z i) (j i))^s) = c • v^s := by
    funext j
    simp [v,Finset.prod_pow]
  rw [he,Height.logHeight_smul_eq_logHeight _ hc,Height.logHeight_pow]
  exact congrArg ((s:ℝ)*·) (logHeight_fun_prod_eq (fun i ↦ D.coordinates_nonzero (z i)))

/-- The projective parallelogram inequalities summed over the adjacent
pairs, with a weight-only error. -/
theorem projectiveHeight_adjacent_sum_lower (D : AbelianProjectiveHeightData J)
    {n : ℕ} (a : Fin (n+1) → ℕ) (x : Fin (n+1) → T) :
    2 * (∑ i : Fin n, ((a i.castSucc : ℝ)^2*D.pointHeight (x i.castSucc).toMul +
      (a i.succ : ℝ)^2*D.pointHeight (x i.succ).toMul)) ≤
      (∑ i : Fin n, D.pointHeight (a i.castSucc • x i.castSucc + a i.succ • x i.succ).toMul) +
      (∑ i : Fin n, D.pointHeight (a i.castSucc • x i.castSucc - a i.succ • x i.succ).toMul) +
      2*D.comparisonBound*(∑ i : Fin n, ((a i.castSucc : ℝ)^2+(a i.succ : ℝ)^2+1)) := by
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ ↦
    projectiveHeight_weighted_parallelogram D (a i.castSucc) (a i.succ) (x i.castSucc) (x i.succ))
  simp only [Finset.sum_add_distrib] at h
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  exact h

end GonalityDensity

#print axioms GonalityDensity.logHeightAff_linear_ratio_center_le_sharp
#print axioms GonalityDensity.projectiveHeight_pure_sum_frame
#print axioms GonalityDensity.projectiveHeight_adjacent_sum_lower
