import DensityMordellLangVojtaOrderedGap
import DensityMordellLangWeightedDifference

/-!
# From an actual abelian height inequality to an ordered gap
-/

open CategoryTheory Limits AlgebraicGeometry Finset
open MonoidalCategory CartesianMonoidalCategory MonObj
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
/-- Evaluating the weighted difference morphism gives the corresponding
division of weighted points in the abelian group. -/
theorem comp_weightedAbelianDifference_π {n : ℕ} {Y : Fin (n + 1) → Over B}
    (e : ∀ i, Y i ⟶ G) (a : Fin (n + 1) → ℕ) {T : Over B} (p : T ⟶ ∏ᶜ Y) (i : Fin n) :
    p ≫ weightedAbelianDifference e a ≫ Pi.π (fun _ : Fin n ↦ G) i =
      ((p ≫ Pi.π Y i.succ ≫ e i.succ) ^ a i.succ) /
        ((p ≫ Pi.π Y i.castSucc ≫ e i.castSucc) ^ a i.castSucc) := by
  rw [weightedAbelianDifference, variedAbelianDifference, Pi.lift_comp_π, GrpObj.comp_div]
  congr 1
  · simp only [← Category.assoc, MonObj.comp_pow, Category.comp_id]
  · simp only [← Category.assoc, MonObj.comp_pow, Category.comp_id]

/-- The sum of the heights of the coordinates of a rational point of a power of the abelian variety. -/
def rationalAbelianProductHeight {n : ℕ} (h : Jpt → ℝ)
    (p : U ⟶ (∏ᶜ fun _ : Fin n ↦ G)) : ℝ :=
  ∑ i, h (p ≫ Pi.π (fun _ : Fin n ↦ G) i)

/-- The weighted height of the factors of a rational tuple embedded in an abelian variety. -/
def rationalAbelianFactorHeight {n : ℕ} (e : X ⟶ G) (h : Jpt → ℝ)
    (a : Fin n → ℕ) (p : U ⟶ (∏ᶜ fun _ : Fin n ↦ X)) : ℝ :=
  ∑ i, (a i : ℝ) ^ 2 * h (p ≫ Pi.π (fun _ : Fin n ↦ X) i ≫ e)

/-- The weighted inequality on a nonempty open of a scheme product, stated
using the actual abelian difference morphism and the ordinary sum over factors. -/
def RationalAbelianVojtaHeightLowerBound (e : X ⟶ G) (h : Jpt → ℝ) : Prop :=
  ∃ (n C : ℕ) (A b : ℝ), 0 < n ∧ 0 ≤ A ∧ 0 ≤ b ∧
    ∃ V : Set ((∏ᶜ fun _ : Fin (n + 1) ↦ X) : Over B).left,
      IsOpen V ∧ V.Nonempty ∧
        ∀ (p : U ⟶ (∏ᶜ fun _ : Fin (n + 1) ↦ X)) (_ : rationalSectionValue p ∈ V)
          (a : Fin (n + 1) → ℕ) (_ : a (Fin.last n) = 1) (_ : ∀ i, 0 < a i)
          (_ : ∀ i : Fin n, (C : ℝ) ≤ (a i.castSucc : ℝ) / (a i.succ : ℝ)),
          rationalAbelianFactorHeight e h a p ≤
            A * rationalAbelianProductHeight h (p ≫ weightedAbelianDifference (fun _ ↦ e) a) +
              b * (∑ i, (a i : ℝ) ^ 2)

private theorem adjacent_sum_bounds {n : ℕ} (hn : 0 < n)
    (s : Fin (n + 1) → ℝ) (hs : ∀ i, 0 ≤ s i) :
    (∑ i, s i) ≤ (∑ i : Fin n, (s i.castSucc + s i.succ)) ∧
      (∑ i : Fin n, (s i.castSucc + s i.succ)) ≤ 2 * (∑ i, s i) := by
  rw [sum_add_distrib]
  have hHead := Fin.sum_univ_succ s
  have hTail := Fin.sum_univ_castSucc s
  refine ⟨?_, ?_⟩
  · have hz : s 0 ≤ ∑ i : Fin n, s i.castSucc := by
      let i : Fin n := ⟨0, hn⟩
      have h := single_le_sum (f := fun j : Fin n ↦ s j.castSucc)
        (fun j _ ↦ hs j.castSucc) (mem_univ i)
      exact h
    linarith only [hHead, hz]
  · linarith only [hHead, hTail, hs 0, hs (Fin.last n)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A Euclidean realization of the abelian height transfers an actual
variety's weighted difference lower bound to the Euclidean cone criterion. -/
theorem rationalVojtaHeightLowerBound_of_abelian
    (e : X ⟶ G) (h : Jpt → ℝ) (v : Additive Jpt →+ E)
    (hNorm : ∀ t : Jpt, ‖v (Additive.ofMul t)‖ ^ 2 = h t)
    (hLower : RationalAbelianVojtaHeightLowerBound e h) :
    RationalVojtaHeightLowerBound X (fun x ↦ v (Additive.ofMul (x ≫ e))) := by
  obtain ⟨n, C, A, b, hn, hA, hb, V, hV, hVne, hLower⟩ := hLower
  refine ⟨n, C, 2 * A, 2 * b, hn, by positivity, by positivity, V, hV, hVne, ?_⟩
  intro p hp a ha ha₀ haRatio
  let w (i : Fin (n + 1)) : ℕ := a i.val
  let point (i : Fin (n + 1)) : Jpt := p ≫ Pi.π (fun _ : Fin (n + 1) ↦ X) i ≫ e
  let x : ℕ → E := finiteTupleExtend (fun i ↦ v (Additive.ofMul (point i)))
  let s (i : Fin (n + 1)) : ℝ := ‖(w i : ℝ) • v (Additive.ofMul (point i))‖ ^ 2
  let t (i : Fin (n + 1)) : ℝ := (w i : ℝ) ^ 2
  let d : U ⟶ (∏ᶜ fun _ : Fin n ↦ G) := p ≫ weightedAbelianDifference (fun _ ↦ e) w
  have hX (i : Fin (n + 1)) : x i.val = v (Additive.ofMul (point i)) := finiteTupleExtend_coe _ i
  have hTotal : vojtaWeightedTupleHeight n a x =
      ∑ i : Fin n, (s i.castSucc + s i.succ) := by
    rw [vojtaWeightedTupleHeight, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    have h₀ : x i.val = v (Additive.ofMul (point i.castSucc)) := hX i.castSucc
    have h₁ : x (i.val + 1) = v (Additive.ofMul (point i.succ)) := hX i.succ
    simp only [h₀, h₁, s, w, Fin.val_castSucc, Fin.val_succ]
  have hFact : rationalAbelianFactorHeight e h w p = ∑ i, s i := by
    unfold rationalAbelianFactorHeight
    apply sum_congr rfl
    intro i _
    dsimp only [s, point]
    rw [norm_smul, Real.norm_natCast, mul_pow, hNorm]
  have hWeights : vojtaAdjacentWeightSquareSum n a = ∑ i : Fin n, (t i.castSucc + t i.succ) := by
    rw [vojtaAdjacentWeightSquareSum, ← Fin.sum_univ_eq_sum_range]
    rfl
  have hDiff : vojtaWeightedDifferenceHeight n a x = rationalAbelianProductHeight h d := by
    rw [vojtaWeightedDifferenceHeight, ← Fin.sum_univ_eq_sum_range, rationalAbelianProductHeight]
    apply sum_congr rfl
    intro i _
    have hD : d ≫ Pi.π (fun _ : Fin n ↦ G) i =
        (point i.succ ^ w i.succ) / (point i.castSucc ^ w i.castSucc) := by
      change (p ≫ weightedAbelianDifference (fun _ ↦ e) w) ≫ Pi.π (fun _ : Fin n ↦ G) i = _
      rw [Category.assoc, comp_weightedAbelianDifference_π]
    rw [hD, ← hNorm, ofMul_div, ofMul_pow, ofMul_pow,
      map_sub, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ]
    have h₀ : x i.val = v (Additive.ofMul (point i.castSucc)) := hX i.castSucc
    have h₁ : x (i.val + 1) = v (Additive.ofMul (point i.succ)) := hX i.succ
    simp only [h₀, h₁, w, Fin.val_castSucc, Fin.val_succ, norm_sub_rev]
  have hLower' := hLower p hp w ha (fun i ↦ ha₀ i.val (Nat.le_of_lt_succ i.isLt))
    (fun i ↦ haRatio i.val i.isLt)
  change rationalAbelianFactorHeight e h w p ≤ A * rationalAbelianProductHeight h d + b * ∑ i, t i
    at hLower'
  have hS := (adjacent_sum_bounds hn s (fun _ ↦ sq_nonneg _)).2
  have hW := (adjacent_sum_bounds hn t (fun _ ↦ sq_nonneg _)).1
  calc
    vojtaWeightedTupleHeight n a x ≤ 2 * rationalAbelianFactorHeight e h w p :=
      hTotal.symm ▸ hFact.symm ▸ hS
    _ ≤ 2 * (A * rationalAbelianProductHeight h d + b * ∑ i, t i) :=
      mul_le_mul_of_nonneg_left hLower' (by positivity)
    _ ≤ (2 * A) * vojtaWeightedDifferenceHeight n a x + (2 * b) * vojtaAdjacentWeightSquareSum n a := by
      rw [hDiff, hWeights]
      linarith only [mul_le_mul_of_nonneg_left hW (show 0 ≤ 2 * b by positivity)]

set_option backward.isDefEq.respectTransparency false in
/-- The actual abelian weighted inequality for a Northcott quadratic
height gives the ordered gap on every embedded closed subvariety to
which the inequality applies. -/
theorem rationalOrderedHeightGap_of_abelianVojtaLowerBound
    (e : X ⟶ G) [Mono e] [Module.Finite ℤ (Additive Jpt)]
    (H : QuadraticMap ℤ (Additive Jpt) ℝ) [Northcott H]
    (hVojta : RationalAbelianVojtaHeightLowerBound e (fun t ↦ H (Additive.ofMul t))) :
    Nonempty (RationalOrderedHeightGap X) := by
  obtain ⟨n, v, _, hv⟩ := exists_euclideanRealization_of_northcottQuadratic H
  let j (a : U ⟶ X) : Additive Jpt := Additive.ofMul (a ≫ e)
  have hj : Function.Injective j := fun _ _ h ↦ (cancel_mono e).mp (Additive.ofMul.injective h)
  have hFinite (r : ℝ) : {a : U ⟶ X | ‖v (j a)‖ ≤ r}.Finite := by
    apply ((Northcott.finite_le (h := H) (r ^ 2)).preimage hj.injOn).subset
    intro a ha
    change H (j a) ≤ r ^ 2
    rw [← hv]
    exact pow_le_pow_left₀ (norm_nonneg _) ha 2
  exact rationalOrderedHeightGap_of_vojtaHeightLowerBound (fun a ↦ v (j a)) hFinite
    (rationalVojtaHeightLowerBound_of_abelian e _ v (fun t ↦ hv (Additive.ofMul t)) hVojta)

#print axioms comp_weightedAbelianDifference_π
#print axioms rationalVojtaHeightLowerBound_of_abelian
#print axioms rationalOrderedHeightGap_of_abelianVojtaLowerBound

end
end GonalityDensity
