import DensityMordellLangAbelianVojtaGap

/-!
# Transfer of the abelian Vojta inequality between equivalent heights
-/

open CategoryTheory Limits AlgebraicGeometry Finset
open MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k]
variable {J : AbelianVariety k} {X : Over (Spec (CommRingCat.of k))}

local notation "B" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over B)
local notation "G" => J.toOver
local notation "Jpt" => (U ⟶ G)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- A bounded change of the point height preserves the actual weighted
Vojta inequality, with an explicit increase of its error coefficient. -/
theorem rationalAbelianVojtaHeightLowerBound_transfer_boundedHeight
    (e : X ⟶ G) (h h' : Jpt → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hClose : ∀ t : Jpt, |h' t - h t| ≤ D)
    (hLower : RationalAbelianVojtaHeightLowerBound e h) :
    RationalAbelianVojtaHeightLowerBound e h' := by
  obtain ⟨n, C, A, b, hn, hA, hb, V, hV, hVne, hLower⟩ := hLower
  refine ⟨n, C, A, b + (A + 1) * D, hn, hA, by positivity, V, hV, hVne, ?_⟩
  intro p hp a haEnd haPos haRatio
  let W : ℝ := ∑ i : Fin (n + 1), (a i : ℝ) ^ 2
  let d := p ≫ weightedAbelianDifference (fun _ ↦ e) a
  have hLeft : rationalAbelianFactorHeight e h' a p ≤ rationalAbelianFactorHeight e h a p + D * W := by
    unfold rationalAbelianFactorHeight W
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    let t : Jpt := p ≫ Pi.π (fun _ : Fin (n + 1) ↦ X) i ≫ e
    have ht : h' t ≤ h t + D := by linarith only [(abs_le.mp (hClose t)).2]
    have hmul := mul_le_mul_of_nonneg_left ht (sq_nonneg (a i : ℝ))
    simpa only [t, mul_add, mul_comm] using hmul
  have hDiff : rationalAbelianProductHeight h d ≤ rationalAbelianProductHeight h' d + (n : ℝ) * D := by
    have hsum : (n : ℝ) * D = ∑ _ : Fin n, D := by simp [nsmul_eq_mul]
    rw [hsum, rationalAbelianProductHeight, rationalAbelianProductHeight, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    let t : Jpt := d ≫ Pi.π (fun _ : Fin n ↦ G) i
    change h t ≤ h' t + D
    linarith only [(abs_le.mp (hClose t)).1]
  have hW : (n : ℝ) ≤ W := by
    calc
      (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      _ = ∑ _ : Fin (n + 1), (1 : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ W := by
        unfold W
        apply sum_le_sum
        intro i _
        have hi : (1 : ℝ) ≤ a i := by exact_mod_cast haPos i
        simpa only [one_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ (1 : ℝ)) hi 2
  have hRight : rationalAbelianProductHeight h d ≤ rationalAbelianProductHeight h' d + D * W := by
    rw [mul_comm (n : ℝ) D] at hDiff
    exact hDiff.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hW hD))
  calc
    rationalAbelianFactorHeight e h' a p ≤ rationalAbelianFactorHeight e h a p + D * W := hLeft
    _ ≤ (A * rationalAbelianProductHeight h d + b * W) + D * W :=
      add_le_add (hLower p hp a haEnd haPos haRatio) (le_refl _)
    _ ≤ (A * (rationalAbelianProductHeight h' d + D * W) + b * W) + D * W := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hRight hA) (le_refl _)) (le_refl _)
    _ = A * rationalAbelianProductHeight h' d + (b + (A + 1) * D) * W := by ring

#print axioms rationalAbelianVojtaHeightLowerBound_transfer_boundedHeight

end
end GonalityDensity
