import Remark35ComplexGeometry
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.PointSeparation
import TauCeti.FieldTheory.RatFunc.Transcendental

/-! The complex gonality bound obtained from the level-five quotient in Remark 3.5. -/

open TauCeti TauCeti.RiemannSurface CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise Manifold IntermediateField

namespace Remark35Complex
open Theorem12
open MeromorphicFunction
noncomputable section

/-- A finite map to the Riemann sphere has the same degree as the field extension it defines. -/
theorem finrank_adjoin_eq_map_degree {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (f : FiniteHolomorphicMap X (OnePoint ℂ)) :
    let x := comap f f.holomorphic f.nonconstant coordinate
    Transcendental ℂ x ∧ Module.finrank ℂ⟮x⟯ (MeromorphicFunction X) = degree f := by
  let F := MeromorphicFunction X
  let x := comap f f.holomorphic f.nonconstant coordinate
  let ι := (comapₐ f f.holomorphic f.nonconstant).comp ratFuncEquiv.toAlgHom
  let : Algebra (RatFunc ℂ) F := ι.toRingHom.toAlgebra
  let : IsScalarTower ℂ (RatFunc ℂ) F := isScalarTower_ratFunc f rfl
  have hx : algebraMap (RatFunc ℂ) F RatFunc.X = x := by
    change comap f f.holomorphic f.nonconstant (ratFuncEquiv RatFunc.X) = x
    rw [ratFuncEquiv_X]
  constructor
  · change Transcendental ℂ x
    rw [← hx]
    exact (transcendental_algebraMap_iff
      (FaithfulSMul.algebraMap_injective (RatFunc ℂ) F)).mpr RatFunc.transcendental_X
  · change Module.finrank ℂ⟮x⟯ F = degree f
    rw [← hx, finrank_adjoin_algebraMap_X]
    exact finrank_ratFunc_eq_degree f rfl

/-- The least degree of a nonconstant meromorphic function is attained by a finite sphere map. -/
theorem exists_map_degree_eq_gonality {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X] :
    ∃ f : FiniteHolomorphicMap X (OnePoint ℂ), degree f = gonality ℂ (MeromorphicFunction X) := by
  classical
  obtain ⟨x, ht, hd⟩ := exists_finrank_adjoin_eq_gonality (MeromorphicFunction.isFunctionField (X := X))
  have hnc : ∃ a b, x a ≠ x b := by
    apply exists_apply_ne_of_notMem_range_algebraMap
    rintro ⟨c, rfl⟩
    exact ht (isAlgebraic_algebraMap (R := ℂ) (A := MeromorphicFunction X) c)
  let f : FiniteHolomorphicMap X (OnePoint ℂ) := .ofMDifferentiable x.mdifferentiable hnc
  have he : comap f f.holomorphic f.nonconstant coordinate = x := by
    apply MeromorphicFunction.ext
    intro b
    rw [comap_apply, coordinate_apply]
    rfl
  have hm := (finrank_adjoin_eq_map_degree f).2
  rw [he, hd] at hm
  exact ⟨f, hm.symm⟩

/-- The analytic function field of any congruence subgroup contained in a positive rational
conjugate of the principal level-five group has gonality at most DΓ / 60. -/
theorem gonality_analytic_le_div_sixty {N : ℕ} [NeZero N] {Γ H : Subgroup SL(2, ℤ)}
    (hΓ : Gamma N ≤ Γ) (hle : Γ ≤ H) (a : GL(2, ℚ)⁺)
    (h : ConjAct.toConjAct a.val • (Gamma 5).map (mapGL ℚ) = H.map (mapGL ℚ)) :
    gonality ℂ (MeromorphicFunction (analyticCurve Γ)) ≤ modularIndex Γ / 60 := by
  let : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hΓ
  let : CompactSpace (analyticCurve Γ) :=
    (Subgroup.isCofinite_map_sl2zToPSL2R Γ).compactSpace_compactifiedQuotient
  obtain ⟨_, hb⟩ := projectiveConj_of_ratConj a h
  obtain ⟨f, hf⟩ := exists_map_degree_div_sixty hΓ hle hb
  obtain ⟨ht, he⟩ := finrank_adjoin_eq_map_degree f
  rw [← hf, Nat.mul_div_cancel _ (by decide : 0 < 60)]
  exact (gonality_le_finrank_adjoin ht).trans_eq he

#print axioms finrank_adjoin_eq_map_degree
#print axioms exists_map_degree_eq_gonality
#print axioms gonality_analytic_le_div_sixty

end
end Remark35Complex
