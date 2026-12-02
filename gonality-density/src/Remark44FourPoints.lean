import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The point count in Remark 4.4

Over a field of cardinality four, every nonzero x has x³ = 1. The fibres of
y² + y over 0 and 1 each have two elements, so the curve has eight finite points
and its point at infinity.
-/

namespace Remark44

private def fourPointCurve (K : Type*) [Field K] : WeierstrassCurve K :=
  ⟨0, 0, 1, 2, 0⟩

private theorem fourPointCurve_nonsingular_iff {K : Type*} [Field K] [CharP K 2]
    (x y : K) :
    (fourPointCurve K).toAffine.Nonsingular x y ↔ y ^ 2 + y = x ^ 3 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
  simp [fourPointCurve, WeierstrassCurve.toAffine, CharP.ofNat_eq_zero (R := K) 2]

private theorem quadratic_fibre {K : Type*} [Field K] [CharP K 2] {a b y : K}
    (ha : a ^ 2 + a = b) : y ^ 2 + y = b ↔ y = a ∨ y = a + 1 := by
  have htwo : (2 : K) = 0 := CharP.ofNat_eq_zero K 2
  constructor
  · intro hy
    have hfactor : (y - a) * (y + a + 1) = 0 := by
      linear_combination hy - ha
    rcases mul_eq_zero.mp hfactor with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · right
      linear_combination h - (a + 1) * htwo
  · rintro (rfl | rfl)
    · exact ha
    · linear_combination ha + (a + 1) * htwo

private theorem exists_other_element {K : Type*} [Field K] [Fintype K]
    (hK : Fintype.card K = 4) : ∃ a : K, a ≠ 0 ∧ a ≠ 1 := by
  classical
  by_contra! h
  let f : Bool → K := fun b => cond b 1 0
  have hf : Function.Surjective f := by
    intro x
    by_cases hx : x = 0
    · exact ⟨false, hx.symm⟩
    · exact ⟨true, (h x hx).symm⟩
  have hcard := Fintype.card_le_of_surjective f hf
  simp [hK] at hcard

private noncomputable def fourPointFibreEquiv {K : Type*} [Field K] [CharP K 2]
    [Fintype K] (hK : Fintype.card K = 4) :
    {xy : K × K // (fourPointCurve K).toAffine.Nonsingular xy.1 xy.2} ≃ K × Bool := by
  classical
  let a := (exists_other_element hK).choose
  have ha := (exists_other_element hK).choose_spec
  have hcube (x : K) (hx : x ≠ 0) : x ^ 3 = 1 := by
    simpa [hK] using FiniteField.pow_card_sub_one_eq_one x hx
  have ha_factor : (a - 1) * (a ^ 2 + a + 1) = 0 := by
    linear_combination hcube a ha.1
  have ha_quad : a ^ 2 + a = 1 := by
    have h := (mul_eq_zero.mp ha_factor).resolve_left (sub_ne_zero.mpr ha.2)
    linear_combination h - CharP.ofNat_eq_zero K 2
  let root : K → K := fun x => if x = 0 then 0 else a
  have hroot (x : K) : root x ^ 2 + root x = x ^ 3 := by
    by_cases hx : x = 0
    · simp [root, hx]
    · simp [root, hx, ha_quad, hcube x hx]
  have hclassify (x y : K) :
      (fourPointCurve K).toAffine.Nonsingular x y ↔ y = root x ∨ y = root x + 1 :=
    (fourPointCurve_nonsingular_iff x y).trans (quadratic_fibre (hroot x))
  refine
    { toFun := fun xy => (xy.1.1, if xy.1.2 = root xy.1.1 then false else true)
      invFun := fun xb =>
        ⟨(xb.1, cond xb.2 (root xb.1 + 1) (root xb.1)),
          (hclassify _ _).mpr (by cases xb.2 <;> simp)⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨x, y⟩, hxy⟩
    apply Subtype.ext
    rcases (hclassify x y).mp hxy with hy | hy
    · simp [hy]
    · simp [hy]
  · rintro ⟨x, b⟩
    cases b <;> simp

/-- The reduced 77.a1 equation has nine points over any field of order four,
including its point at infinity. -/
theorem card_points_of_card_four (K : Type*) [Field K] [CharP K 2] [Fintype K]
    (hK : Fintype.card K = 4) :
    Nat.card (⟨0, 0, 1, 2, 0⟩ : WeierstrassCurve K).toAffine.Point = 9 := by
  change Nat.card (fourPointCurve K).toAffine.Point = 9
  let e := (WeierstrassCurve.Affine.nonsingularPointEquiv (fourPointCurve K).toAffine).trans
    (fourPointFibreEquiv hK).optionCongr
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp [hK]

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The point count for the standard finite field with four elements. -/
theorem card_points_galoisField_four :
    Nat.card (⟨0, 0, 1, 2, 0⟩ : WeierstrassCurve (GaloisField 2 2)).toAffine.Point = 9 := by
  let : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  apply card_points_of_card_four
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 2 (by decide)

/-- The Hasse denominator at q = 4. -/
theorem hasse_denominator_four : (Real.sqrt 4 + 1) ^ 2 = 9 := by
  have h : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  rw [h]
  norm_num

/-- The lower-bound expression in Remark 4.4 for q = 4. -/
theorem point_count_div_hasse_denominator_four :
    (Nat.card (⟨0, 0, 1, 2, 0⟩ : WeierstrassCurve (GaloisField 2 2)).toAffine.Point : ℝ) /
      (Real.sqrt 4 + 1) ^ 2 = 1 := by
  rw [card_points_galoisField_four, hasse_denominator_four]
  norm_num

end Remark44
