import DensityMordellLangProjectiveVojtaReduction
import Mathlib.Algebra.Order.Chebyshev

/-! # The weighted Vojta inequality from control of one coordinate -/

open AlgebraicGeometry CategoryTheory Limits Finset MonoidalCategory
open CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

/-- All squared norms of a finite chain are controlled by any one squared
norm and the sum of squared lengths of the adjacent differences. -/
theorem sum_norm_sq_le_of_coordinate_and_adjacent {E : Type*} [NormedAddCommGroup E]
    {n : ℕ} (u : Fin (n+1) → E) (j : Fin (n+1)) :
    ∑ i, ‖u i‖ ^ 2 ≤ 2 * ((n : ℝ) + 1)^2 *
      (‖u j‖ ^ 2 + ∑ i : Fin n, ‖u i.succ - u i.castSucc‖ ^ 2) := by
  let s (i : Fin n) : ℝ := ‖u i.succ - u i.castSucc‖
  let f := finiteTupleExtend u
  have hedge (i : ℕ) (hi : i < n) :
      dist (f i) (f (i+1)) = s ⟨i,hi⟩ := by
    have h₀ : f i = u (⟨i,hi⟩ : Fin n).castSucc := finiteTupleExtend_coe u (⟨i,hi⟩ : Fin n).castSucc
    have h₁ : f (i+1) = u (⟨i,hi⟩ : Fin n).succ := finiteTupleExtend_coe u (⟨i,hi⟩ : Fin n).succ
    rw [h₀,h₁,dist_comm,dist_eq_norm]
  have hsum : ∑ l ∈ range n, dist (f l) (f (l+1)) = ∑ l, s l := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun l _ ↦ hedge l.val l.isLt
  have hpath (i j : Fin (n+1)) (hij : i.val ≤ j.val) :
      dist (u i) (u j) ≤ ∑ l, s l := by
    rw [← finiteTupleExtend_coe u i, ← finiteTupleExtend_coe u j, ← hsum]
    refine (dist_le_Ico_sum_dist f hij).trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · intro l hl
      exact mem_range.mpr ((mem_Ico.mp hl).2.trans_le (Nat.le_of_lt_succ j.isLt))
    · exact fun _ _ _ ↦ dist_nonneg
  have hnorm (i : Fin (n+1)) : ‖u i‖ ≤ ‖u j‖ + ∑ l, s l := by
    have hd : dist (u i) (u j) ≤ ∑ l, s l := by
      rcases le_total i.val j.val with h | h
      · exact hpath i j h
      · rw [dist_comm]; exact hpath j i h
    rw [dist_eq_norm] at hd
    calc
      ‖u i‖ = ‖(u i - u j) + u j‖ := by rw [sub_add_cancel]
      _ ≤ ‖u i - u j‖ + ‖u j‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hsq : (∑ i, s i)^2 ≤ (n : ℝ) * ∑ i, (s i)^2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := s))
  have hs₀ : 0 ≤ ∑ i, (s i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hn : (0 : ℝ) ≤ n := by positivity
  have hterm (i : Fin (n+1)) : ‖u i‖^2 ≤
      2 * ((n : ℝ) + 1) * (‖u j‖^2 + ∑ l, (s l)^2) := by
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hnorm i) 2
    have h₂ : (‖u j‖ + ∑ l, s l)^2 ≤ 2 * (‖u j‖^2 + (∑ l, s l)^2) := by
      nlinarith [sq_nonneg (‖u j‖ - ∑ l, s l)]
    have h₃ := mul_nonneg hn (sq_nonneg ‖u j‖)
    linarith only [h₁,h₂,hsq,hs₀,h₃]
  calc
    ∑ i, ‖u i‖^2 ≤ ∑ _ : Fin (n+1), 2 * ((n : ℝ) + 1) *
        (‖u j‖^2 + ∑ l, (s l)^2) := sum_le_sum fun i _ ↦ hterm i
    _ = _ := by simp [nsmul_eq_mul, s]; ring

noncomputable section

universe u

variable {k : Type u} [Field k]
variable {J : AbelianVariety k} {X : Over (Spec (CommRingCat.of k))}

local notation "B" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over B)
local notation "G" => J.toOver
local notation "Jpt" => (U ⟶ G)

/-- A single coordinate, allowed to depend on the point and the weights,
satisfies the weighted height inequality on a common nonempty open. -/
def RationalAbelianOneCoordinateHeightBound (e : X ⟶ G) (h : Jpt → ℝ) : Prop :=
  ∃ (n C : ℕ) (A b : ℝ), 0 < n ∧ 0 ≤ A ∧ 0 ≤ b ∧
    ∃ V : Set ((∏ᶜ fun _ : Fin (n + 1) ↦ X) : Over B).left,
      IsOpen V ∧ V.Nonempty ∧
        ∀ (p : U ⟶ (∏ᶜ fun _ : Fin (n + 1) ↦ X)) (_ : rationalSectionValue p ∈ V)
          (a : Fin (n + 1) → ℕ) (_ : a (Fin.last n) = 1) (_ : ∀ i, 0 < a i)
          (_ : ∀ i : Fin n, (C : ℝ) ≤ (a i.castSucc : ℝ) / (a i.succ : ℝ)),
          ∃ j : Fin (n+1),
            (a j : ℝ)^2 * h (p ≫ Pi.π (fun _ : Fin (n+1) ↦ X) j ≫ e) ≤
            A * rationalAbelianProductHeight h (p ≫ weightedAbelianDifference (fun _ ↦ e) a) +
              b * (∑ i, (a i : ℝ)^2)

set_option backward.isDefEq.respectTransparency false in
/-- A Euclidean realization converts the weighted inequality for one
coordinate into the full abelian Vojta inequality. -/
theorem rationalAbelianVojtaHeightLowerBound_of_oneCoordinate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : X ⟶ G) (h : Jpt → ℝ) (v : Additive Jpt →+ E)
    (hNorm : ∀ t : Jpt, ‖v (Additive.ofMul t)‖ ^ 2 = h t)
    (hOne : RationalAbelianOneCoordinateHeightBound e h) :
    RationalAbelianVojtaHeightLowerBound e h := by
  obtain ⟨n,C,A,b,hn,hA,hb,V,hV,hVne,hOne⟩ := hOne
  let K := 2 * ((n : ℝ) + 1)^2
  have hK : 0 ≤ K := by positivity
  refine ⟨n,C,K*(A+1),K*b,hn,by positivity,by positivity,V,hV,hVne,?_⟩
  intro p hp a haEnd haPos haRatio
  obtain ⟨j,hj⟩ := hOne p hp a haEnd haPos haRatio
  let t (i : Fin (n+1)) : Jpt := p ≫ Pi.π (fun _ : Fin (n+1) ↦ X) i ≫ e
  let u (i : Fin (n+1)) : E := (a i : ℝ) • v (Additive.ofMul (t i))
  let d := p ≫ weightedAbelianDifference (fun _ ↦ e) a
  have hTerm (i : Fin (n+1)) : ‖u i‖ ^ 2 = (a i : ℝ)^2 * h (t i) := by
    dsimp only [u]
    rw [norm_smul, Real.norm_natCast, mul_pow, hNorm]
  have hDiff : ∑ i : Fin n, ‖u i.succ - u i.castSucc‖ ^ 2 =
      rationalAbelianProductHeight h d := by
    unfold rationalAbelianProductHeight
    apply sum_congr rfl
    intro i _
    have hD : d ≫ Pi.π (fun _ : Fin n ↦ G) i =
        (t i.succ ^ a i.succ) / (t i.castSucc ^ a i.castSucc) := by
      dsimp only [d,t]
      rw [Category.assoc, comp_weightedAbelianDifference_π]
    rw [hD, ← hNorm, ofMul_div, ofMul_pow, ofMul_pow,
      map_sub, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ]
  have hsum := sum_norm_sq_le_of_coordinate_and_adjacent u j
  simp_rw [hDiff, hTerm] at hsum
  change rationalAbelianFactorHeight e h a p ≤ K * (_ + _) at hsum
  refine hsum.trans ((mul_le_mul_of_nonneg_left (add_le_add hj (le_refl _)) hK).trans_eq ?_)
  ring

set_option backward.isDefEq.respectTransparency false in
/-- A uniformly bounded change of point height preserves the one-coordinate bound. -/
theorem rationalAbelianOneCoordinateHeightBound_transfer_boundedHeight
    (e : X ⟶ G) (h h' : Jpt → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hClose : ∀ t : Jpt, |h' t - h t| ≤ D)
    (hOne : RationalAbelianOneCoordinateHeightBound e h) :
    RationalAbelianOneCoordinateHeightBound e h' := by
  obtain ⟨n,C,A,b,hn,hA,hb,V,hV,hVne,hOne⟩ := hOne
  refine ⟨n,C,A,b + (A+1)*D,hn,hA,by positivity,V,hV,hVne,?_⟩
  intro p hp a haEnd haPos haRatio
  obtain ⟨j,hj⟩ := hOne p hp a haEnd haPos haRatio
  let W : ℝ := ∑ i : Fin (n+1), (a i : ℝ)^2
  let d := p ≫ weightedAbelianDifference (fun _ ↦ e) a
  let t : Jpt := p ≫ Pi.π (fun _ : Fin (n+1) ↦ X) j ≫ e
  have hWj : (a j : ℝ)^2 ≤ W :=
    single_le_sum (f := fun i ↦ (a i : ℝ)^2) (fun i _ ↦ sq_nonneg _) (mem_univ j)
  have hLeft : (a j : ℝ)^2 * h' t ≤ (a j : ℝ)^2 * h t + D * W := by
    have ht : h' t ≤ h t + D := by linarith only [(abs_le.mp (hClose t)).2]
    calc
      _ ≤ (a j : ℝ)^2 * (h t + D) := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
      _ ≤ _ := by
        rw [mul_add, mul_comm ((a j : ℝ)^2) D]
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hWj hD)
  have hDiff : rationalAbelianProductHeight h d ≤ rationalAbelianProductHeight h' d + (n : ℝ) * D := by
    have hsum : (n : ℝ) * D = ∑ _ : Fin n, D := by simp [nsmul_eq_mul]
    rw [hsum, rationalAbelianProductHeight, rationalAbelianProductHeight, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    let tᵢ : Jpt := d ≫ Pi.π (fun _ : Fin n ↦ G) i
    change h tᵢ ≤ h' tᵢ + D
    linarith only [(abs_le.mp (hClose tᵢ)).1]
  have hWn : (n : ℝ) ≤ W := by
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
    exact hDiff.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hWn hD))
  refine ⟨j, hLeft.trans ?_⟩
  calc
    _ ≤ A * rationalAbelianProductHeight h d + b * W + D * W :=
      add_le_add hj (le_refl _)
    _ ≤ A * (rationalAbelianProductHeight h' d + D * W) + b * W + D * W := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hRight hA) (le_refl _)) (le_refl _)
    _ = _ := by ring

/-- On a symmetric projective model, the canonical quadratic height and the
bounded height comparison give the full projective inequality. -/
theorem rationalAbelianVojtaHeightLowerBound_of_projectiveOneCoordinate
    [NumberField k] (e : X ⟶ G) (D : AbelianProjectiveHeightData J)
    (hOne : RationalAbelianOneCoordinateHeightBound e D.pointHeight) :
    RationalAbelianVojtaHeightLowerBound e D.pointHeight := by
  have : Northcott D.quadraticHeight := D.northcott
  have : Module.Finite ℤ (Additive Jpt) :=
    moduleFinite_rationalPointGroup_of_quadraticNorthcott J D.quadraticHeight D.height_nonnegative
  let q : Jpt → ℝ := fun t ↦ D.quadraticHeight (Additive.ofMul t)
  have hClose (t : Jpt) : |q t - D.pointHeight t| ≤ D.comparisonBound :=
    D.height_comparison (Additive.ofMul t)
  have hq := rationalAbelianOneCoordinateHeightBound_transfer_boundedHeight e D.pointHeight
    q D.comparisonBound D.comparisonBound_nonnegative hClose hOne
  obtain ⟨r,v,_,hv⟩ := exists_euclideanRealization_of_northcottQuadratic D.quadraticHeight
  have hFull := rationalAbelianVojtaHeightLowerBound_of_oneCoordinate e q v
    (fun t ↦ hv (Additive.ofMul t)) hq
  refine rationalAbelianVojtaHeightLowerBound_transfer_boundedHeight e q D.pointHeight
    D.comparisonBound D.comparisonBound_nonnegative ?_ hFull
  intro t
  rw [abs_sub_comm]
  exact hClose t

/-- The projective one-coordinate hypothesis on every positive-dimensional
geometrically integral reduced subvariety with finite translation stabilizer. -/
def NumberFieldFiniteStabilizerOneCoordinateHeightBounds
    (k L : Type u) [Field k] [NumberField k] [Field L] [Algebra k L] : Prop :=
  ∀ (J : AbelianVariety k) (Z : Set J.toScheme) (hZ : IsClosed Z),
    GeometricallyIntegral (mordellLangReducedSubvariety J Z hZ).hom →
    ¬ Z.Subsingleton →
    (translationStabilizerLocus (J.baseChange L)
      (pullback.fst J.toOver.hom (Spec.algebraMap k L) ⁻¹' Z)).Finite →
    ∃ D : AbelianProjectiveHeightData J,
      RationalAbelianOneCoordinateHeightBound (mordellLangReducedInclusion J Z hZ) D.pointHeight

theorem numberFieldFiniteStabilizerVojtaLowerBounds_of_oneCoordinate
    {L : Type u} [Field L] [Algebra k L] [NumberField k]
    (hOne : NumberFieldFiniteStabilizerOneCoordinateHeightBounds k L) :
    NumberFieldFiniteStabilizerVojtaLowerBounds k L := by
  intro J Z hZ hInt hPos hStab
  obtain ⟨D,hD⟩ := hOne J Z hZ hInt hPos hStab
  exact ⟨D,rationalAbelianVojtaHeightLowerBound_of_projectiveOneCoordinate _ D hD⟩

end
end GonalityDensity

#print axioms GonalityDensity.sum_norm_sq_le_of_coordinate_and_adjacent
#print axioms GonalityDensity.rationalAbelianVojtaHeightLowerBound_of_oneCoordinate

#print axioms GonalityDensity.rationalAbelianOneCoordinateHeightBound_transfer_boundedHeight
#print axioms GonalityDensity.rationalAbelianVojtaHeightLowerBound_of_projectiveOneCoordinate
#print axioms GonalityDensity.numberFieldFiniteStabilizerVojtaLowerBounds_of_oneCoordinate
