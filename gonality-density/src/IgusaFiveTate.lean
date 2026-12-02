import IgusaLevelFourComponent
import TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Roots

/-! # The Tate curve with a rational point of order five -/

attribute [local instance] Classical.decEq

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace IgusaLevelFive

noncomputable section

abbrev equation {F : Type*} [Field F] (b : F) : WeierstrassCurve F :=
  tateNormalForm (1 + b) b

theorem discriminant {F : Type*} [Field F] (b : F) :
    (equation b).Δ = -b ^ 5 * (b ^ 2 + 11 * b - 1) := by
  rw [tateNormalForm_Δ]
  ring

theorem cInvariant {F : Type*} [Field F] (b : F) :
    (equation b).c₄ = b ^ 4 + 12 * b ^ 3 + 14 * b ^ 2 - 12 * b + 1 := by
  simp only [equation, c₄, b₂, b₄, tateNormalForm]
  ring

variable {K : Type*} [Field K]

def tateParameter (a c : K) : RatFunc K :=
  (RatFunc.C a * RatFunc.X ^ 5 + RatFunc.C c) / (RatFunc.X ^ 5 + 1)

private theorem polynomial_ne_of_eval_ne {q : K[X]} {a : K} (ha : q.eval a ≠ 0) : q ≠ 0 :=
  fun h ↦ ha (by rw [h, eval_zero])

theorem tateParameter_transcendental {a c : K} (hac : a ≠ c) :
    Transcendental K (tateParameter a c) := by
  let t : RatFunc K := RatFunc.X
  have ht := transcendental_iff_injective.mp (RatFunc.transcendental_X (K := K))
  have hd : t ^ 5 + 1 ≠ 0 := by
    have H := ht.ne (polynomial_ne_of_eval_ne (q := X ^ 5 + 1) (a := 0) (by simp))
    simpa [t] using H
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨k, hk⟩
  have h := (div_eq_iff hd).mp hk
  have hP : C a * X ^ 5 + C c = C k * (X ^ 5 + 1) := ht (by
    simpa only [map_add, map_mul, map_pow, map_one, aeval_C, aeval_X,
      RatFunc.algebraMap_eq_C] using h)
  have h0 := congrArg (Polynomial.eval (0 : K)) hP
  have h1 := congrArg (Polynomial.eval (1 : K)) hP
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, zero_pow (by decide : 5 ≠ 0),
    mul_zero, zero_add, one_pow, mul_one] at h0 h1
  exact hac (by rw [← h0] at h1; linear_combination h1)

theorem elliptic_of_transcendental {b : RatFunc K} (hb : Transcendental K b) :
    (equation b).IsElliptic := by
  have hb₀ : b ≠ 0 := fun h ↦ hb (h ▸ isAlgebraic_zero)
  have hp : b ^ 2 + 11 * b - 1 ≠ 0 := by
    intro h
    apply hb
    refine ⟨X ^ 2 + C 11 * X - 1, ?_, ?_⟩
    · exact polynomial_ne_of_eval_ne (a := 0) (by simp)
    · simpa only [map_add, map_sub, map_pow, map_mul, map_one, aeval_C, aeval_X, map_ofNat] using h
  exact ⟨isUnit_iff_ne_zero.mpr (by rw [discriminant]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hb₀)) hp)⟩

theorem j_transcendental {b : RatFunc K} (hb : Transcendental K b) [(equation b).IsElliptic] :
    Transcendental K (equation b).j := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨a, ha⟩
  rw [j, Units.val_inv_eq_inv_val, coe_Δ', mul_comm, ← div_eq_mul_inv, div_eq_iff (equation b).isUnit_Δ.ne_zero,
    discriminant, cInvariant] at ha
  have hP : (X ^ 4 + C (12 : K) * X ^ 3 + C (14 : K) * X ^ 2 - C (12 : K) * X + 1) ^ 3 =
      C a * (-(X ^ 5) * (X ^ 2 + C (11 : K) * X - 1)) :=
    (transcendental_iff_injective.mp hb) (by
      simpa only [map_add, map_sub, map_pow, map_mul, map_neg, map_one, aeval_C,
        aeval_X, RatFunc.algebraMap_eq_C, map_ofNat] using ha)
  have h0 := congrArg (Polynomial.eval (0 : K)) hP
  simp at h0

variable {F : Type*} [Field F] (b : F) [(equation b).IsElliptic]

theorem tatePoint_nonsingular : (equation b).toAffine.Nonsingular 0 0 := by
  apply (equation_iff_nonsingular_of_Δ_ne_zero (equation b).isUnit_Δ.ne_zero).mp
  simp [Equation, polynomial, equation, tateNormalForm, evalEval_C]


/-- The distinguished rational point in the Tate equation. -/
def tatePoint : (equation b).toAffine.Point := .some 0 0 (tatePoint_nonsingular b)

omit [(equation b).IsElliptic] in
private theorem eval_prePsi_five (x : F) :
    ((equation b).preΨ 5).eval x =
      ((equation b).preΨ₄.eval x) * ((equation b).Ψ₂Sq.eval x)^2 - ((equation b).Ψ₃.eval x)^3 := by
  rw [show (5 : ℤ) = 2 * 2 + 1 by decide, preΨ_odd]
  norm_num [preΨ_four, preΨ_three, preΨ_two, preΨ_one]

theorem tatePoint_five_smul : 5 • tatePoint b = 0 := by
  have h : ((equation b).preΨ 5).eval 0 = 0 := by
    rw [eval_prePsi_five]
    simp [preΨ₄, Ψ₃, Ψ₂Sq, b₂, b₄, b₆, b₈, equation, tateNormalForm]
    ring
  have h' := (eval_preΨ_eq_zero_iff_zsmul_eq_zero_of_odd (equation b) (by decide) (tatePoint_nonsingular b)).mp h
  exact zsmul_fromAffine_eq_zero_iff.mp h'

theorem tatePoint_ne_zero : tatePoint b ≠ 0 := Point.some_ne_zero _

end
end IgusaLevelFive
