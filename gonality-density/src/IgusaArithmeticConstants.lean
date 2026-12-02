import IgusaArithmeticClosedImage
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Degree
import Mathlib.FieldTheory.AlgebraicClosure

/-! # Extending the constants in the arithmetic index bound -/
open TauCeti
open scoped IntermediateField WeierstrassCurve
namespace IgusaArithmetic
noncomputable section

variable {k C F G : Type} [Field k] [Field C] [Field F] [Field G]
    [Algebra k C] [Algebra k F] [Algebra k G] [Algebra C G] [Algebra F G]
    [IsScalarTower k C G] [IsScalarTower k F G] [Algebra.IsAlgebraic k C]

/-- Passing to the compositum with algebraic constants preserves
nonisotriviality and does not increase gonality, including for imperfect constants. -/
theorem constantCompositum_gonality_and_j (hG : constantCompositum F C G = ⊤)
    (hF : IsFunctionField k F) (E : WeierstrassCurve F) [E.IsElliptic] (hE : Transcendental k E.j) :
    IsFunctionField C G ∧ gonality C G ≤ gonality k F ∧ Transcendental C (E⁄G).j := by
  obtain ⟨x,hx,hdeg⟩ := exists_finrank_adjoin_eq_gonality hF
  let _ := hF.finiteDimensional_adjoin hx
  let y := algebraMap F G x
  have ht : Transcendental C y := (Algebra.IsAlgebraic.transcendental_iff k C).mp
    ((transcendental_algebraMap_iff (algebraMap F G).injective).mpr hx)
  let _ := finiteDimensional_adjoin_simple_of_constantCompositum_eq_top (k := k) hG x
  refine ⟨⟨y,ht,inferInstance⟩, (gonality_le_finrank_adjoin ht).trans ?_, ?_⟩
  · exact (finrank_over_adjoin_simple_le_of_constantCompositum_eq_top (k := k) hG x).trans_eq hdeg
  · change Transcendental C (E.map (algebraMap F G)).j
    rw [WeierstrassCurve.map_j]
    exact (Algebra.IsAlgebraic.transcendental_iff k C).mp
      ((transcendental_algebraMap_iff (algebraMap F G).injective).mpr hE)

section Closure
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
local notation "C₀" => algebraicClosure k Ω
local notation "F₀" => constantCompositum F C₀ Ω

/-- Inside any common algebraically closed overfield, the compositum of F with
the algebraic closure of k has the degree and j-invariant hypotheses needed by
the geometric-constant bound. -/
theorem geometricConstantField_data [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] (E : WeierstrassCurve F) [E.IsElliptic]
    (hE : Transcendental k E.j) :
    letI := constantCompositumAlgebra F C₀ Ω
    IsAlgClosed C₀ ∧ IsFunctionField C₀ F₀ ∧ gonality C₀ F₀ ≤ Module.finrank (RatFunc k) F ∧
      Transcendental C₀ (E⁄F₀).j := by
  let _ := constantCompositumAlgebra F C₀ Ω
  let _ := isScalarTower_constantCompositum F C₀ Ω
  let _ := isScalarTower_base_constantCompositum k F C₀ Ω
  have hcomp := (constantCompositum_eq_top_iff F C₀ Ω F₀).mpr rfl
  have hr : IsFunctionField k (RatFunc k) := isFunctionField_iff_functionField.mpr inferInstance
  obtain ⟨hF,hg,hj⟩ := constantCompositum_gonality_and_j hcomp hr.finite_extension E hE
  have h := gonality_le_finrank_mul_gonality (F' := F) hr
  rw [gonality_ratFunc, mul_one] at h
  exact ⟨IsAlgClosure.isAlgClosed k,hF,hg.trans h,hj⟩
end Closure

#print axioms constantCompositum_gonality_and_j
#print axioms geometricConstantField_data
end
end IgusaArithmetic
