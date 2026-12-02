import DensityMordellLangOrderedPowerGeometry
import DensityMordellLangVojtaHeightSeparation
import DensityMordellLangEuclideanHeight

/-!
# An ordered height gap from a weighted inequality on a scheme power
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory Set
open scoped InnerProductSpace

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

local notation "B" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over B)

/-- A nonempty finite tuple, extended to natural indices by repeating its last entry. -/
def finiteTupleExtend {α : Type*} {n : ℕ} (x : Fin (n + 1) → α) (i : ℕ) : α :=
  x ⟨min i n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem finiteTupleExtend_of_le {α : Type*} {n : ℕ} (x : Fin (n + 1) → α) {i : ℕ} (hi : i ≤ n) :
    finiteTupleExtend x i = x ⟨i, Nat.lt_succ_of_le hi⟩ := by
  unfold finiteTupleExtend
  congr 1
  exact Fin.ext (min_eq_left hi)

@[simp]
theorem finiteTupleExtend_coe {α : Type*} {n : ℕ} (x : Fin (n + 1) → α) (i : Fin (n + 1)) :
    finiteTupleExtend x i.val = x i :=
  finiteTupleExtend_of_le x (Nat.le_of_lt_succ i.isLt)

/-- The weighted lower bound is needed on one nonempty open of one product.
The same open and the constants apply to all positive admissible weights. -/
def RationalVojtaHeightLowerBound (X : Over B) (v : (U ⟶ X) → E) : Prop :=
  ∃ (n C : ℕ) (A b : ℝ), 0 < n ∧ 0 ≤ A ∧ 0 ≤ b ∧
    ∃ V : Set ((∏ᶜ fun _ : Fin (n + 1) ↦ X) : Over B).left,
      IsOpen V ∧ V.Nonempty ∧
        ∀ (p : U ⟶ (∏ᶜ fun _ : Fin (n + 1) ↦ X)) (_ : rationalSectionValue p ∈ V)
          (a : ℕ → ℕ) (_ : a n = 1) (_ : ∀ i ≤ n, 0 < a i)
          (_ : ∀ i < n, (C : ℝ) ≤ (a i : ℝ) / (a (i + 1) : ℝ)),
          let x := finiteTupleExtend (fun i : Fin (n + 1) ↦ v (p ≫ Pi.π (fun _ : Fin (n + 1) ↦ X) i))
          vojtaWeightedTupleHeight n a x ≤
            A * vojtaWeightedDifferenceHeight n a x + b * vojtaAdjacentWeightSquareSum n a

set_option maxHeartbeats 1050000 in
set_option backward.isDefEq.respectTransparency false in
/-- The weighted lower bound on the actual scheme product implies the
ordered height gap used in finite-stabilizer non-density. -/
theorem rationalOrderedHeightGap_of_vojtaHeightLowerBound {X : Over B} (v : (U ⟶ X) → E)
    (hFinite : ∀ r : ℝ, {a : U ⟶ X | ‖v a‖ ≤ r}.Finite)
    (hLower : RationalVojtaHeightLowerBound X v) : Nonempty (RationalOrderedHeightGap X) := by
  obtain ⟨n, C₀, A, b, hn, hA, hb, V, hV, hVne, hLower⟩ := hLower
  let C := C₀ + ⌈A + 1⌉₊ + 1
  have hCpos : 0 < C := Nat.zero_lt_succ _
  have hC₁ : (1 : ℝ) ≤ C := by exact_mod_cast hCpos
  have hC₀ : (C₀ : ℝ) ≤ C := by exact_mod_cast (show C₀ ≤ C from by dsimp [C]; omega)
  have hCceil : ((⌈A + 1⌉₊ : ℕ) : ℝ) ≤ C := by
    exact_mod_cast (show ⌈A + 1⌉₊ ≤ C from by dsimp [C]; omega)
  have hCsize : A + 1 ≤ (C : ℝ) ^ 2 := by
    refine ((Nat.le_ceil (A + 1)).trans hCceil).trans ?_
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hC₁ (Nat.cast_nonneg C)
  let r := 1 + Real.sqrt (4 * b)
  have hR : 0 < r := by dsimp [r]; positivity
  have hRsize : 4 * b ≤ r ^ 2 := by
    dsimp only [r]
    nlinarith only [Real.sq_sqrt (show 0 ≤ 4 * b by positivity), Real.sqrt_nonneg (4 * b)]
  let c := 16 * (A + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  let ε := Real.sqrt (2 / c) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  let D := Metric.closedBall (0 : E) 1
  let normHeight : (U ⟶ X) → ℝ := fun a ↦ ‖v a‖
  let direction : (U ⟶ X) → E := fun a ↦ normalizedHeightDirection (v a)
  let I := orderedSchemePowerIsoProduct X (n + 1)
  let W := I.hom.left ⁻¹' V
  have Iiso : IsIso I.hom.left := (Over.forget B).map_isIso I.hom
  have hW : IsOpen W := hV.preimage I.hom.left.continuous
  have hWne : W.Nonempty := hVne.preimage I.hom.left.homeomorph.surjective
  apply RationalOrderedHeightGap.of_compact_directions D (isCompact_closedBall _ _) ε hε
    direction (fun a ↦ normalizedHeightDirection_mem_closedBall (v a)) normHeight hFinite
  intro z
  let S : Set (U ⟶ X) := {a | direction a ∈ Metric.ball (z : E) ε}
  let next : ℝ → ℝ := fun t ↦ (C : ℝ) * t
  refine ⟨n + 1, r, next, W, hW, hWne, Set.disjoint_left.mpr ?_⟩
  rintro _ hx ⟨p, hp, rfl⟩
  let w (i : Fin (n + 1)) : U ⟶ X := p ≫ orderedSchemeProjection X (n + 1) i
  let x : ℕ → E := finiteTupleExtend (fun i ↦ v (w i))
  have hXeq (i : Fin (n + 1)) : x i.val = v (w i) :=
    finiteTupleExtend_coe _ i
  have hGrowthStrict (i : ℕ) (hi : i < n) : (C : ℝ) * ‖x i‖ < ‖x (i + 1)‖ := by
    let j : Fin n := ⟨i, hi⟩
    have h := orderedLargeSections_adjacent_lt normHeight next S hp j
    change (C : ℝ) * ‖v (w j.castSucc)‖ < ‖v (w j.succ)‖ at h
    rw [← hXeq j.castSucc, ← hXeq j.succ] at h
    exact h
  have hLarge (i : ℕ) (hi : i ≤ n) : r < ‖x i‖ := by
    induction i with
    | zero =>
      have h0 : x 0 = v (w (0 : Fin (n + 1))) := hXeq 0
      rw [h0]
      exact orderedLargeSections_first_lt normHeight next S hp
    | succ i ih =>
      have hI := ih (Nat.le_of_succ_le hi)
      have hNonneg : 0 ≤ ‖x i‖ := (hR.trans hI).le
      have hScale := mul_le_mul_of_nonneg_right hC₁ hNonneg
      rw [one_mul] at hScale
      exact hI.trans (hScale.trans_lt (hGrowthStrict i hi))
  have hPos (i : ℕ) (hi : i ≤ n) : 0 < ‖x i‖ := hR.trans (hLarge i hi)
  have hBig (i : ℕ) (hi : i ≤ n) : 4 * b ≤ ‖x i‖ ^ 2 :=
    hRsize.trans (pow_le_pow_left₀ hR.le (hLarge i hi).le 2)
  have hDirection (i : Fin (n + 1)) : normalizedHeightDirection (x i.val) ∈ Metric.ball (z : E) ε := by
    rw [hXeq i]
    exact orderedLargeSections_projection_mem normHeight next S hp i
  have hAngle (i : ℕ) (hi : i < n) :
      (1 - 1 / (16 * (A + 1))) * ‖x i‖ * ‖x (i + 1)‖ ≤ ⟪x i, x (i + 1)⟫_ℝ := by
    have hi₀ := norm_ne_zero_iff.mp (hPos i hi.le).ne'
    have hi₁ := norm_ne_zero_iff.mp (hPos (i + 1) hi).ne'
    exact vojta_angle_of_mem_normalizedHeightDirection_ball hc hi₀ hi₁
      (hDirection ⟨i, Nat.lt_succ_of_le hi.le⟩) (hDirection ⟨i + 1, Nat.lt_succ_of_le hi⟩)
  obtain ⟨a, haEnd, haPos, haRatio, hContradiction⟩ :=
    exists_weights_violating_vojta_height_lower_bound n C A b x hn hCpos hA hCsize hPos hBig
      (fun i hi ↦ (hGrowthStrict i hi).le) hAngle
  let p' := p ≫ I.hom
  have hp' : rationalSectionValue p' ∈ V := hx
  have hCoordinate (i : Fin (n + 1)) :
      p' ≫ Pi.π (fun _ : Fin (n + 1) ↦ X) i = w i := by
    change (p ≫ I.hom) ≫ Pi.π (fun _ : Fin (n + 1) ↦ X) i = _
    rw [Category.assoc, orderedSchemePowerIsoProduct_hom_π]
  have hVector : (fun i : Fin (n + 1) ↦ v (p' ≫ Pi.π (fun _ : Fin (n + 1) ↦ X) i)) =
      fun i ↦ v (w i) := funext fun i ↦ congrArg v (hCoordinate i)
  have hBound := hLower p' hp' a haEnd haPos
    (fun i hi ↦ hC₀.trans (haRatio i hi))
  rw [hVector] at hBound
  exact (not_lt_of_ge hBound) hContradiction

#print axioms finiteTupleExtend_of_le
#print axioms rationalOrderedHeightGap_of_vojtaHeightLowerBound

end
end GonalityDensity
