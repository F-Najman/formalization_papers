import ModularCanonicalThreeAgreement
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-! # Comparison of the generic arithmetic model with the smooth proper
completion of the rational fine moduli curve at the levels of Theorem 1.5. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry RationalYOneCompactification GonalityIsogenyClass SporadicIsogenyDescent

namespace NajmanSupersingular.YOneModel

/-- The field used by the geometric isogeny tower is a model of the
algebraic closure of the rationals. -/
theorem sexticClosure_isAlgClosure_rat : IsAlgClosure ℚ SexticClosure := by
  let : IsScalarTower ℚ XOne37Sextic.Sextic SexticClosure := IsScalarTower.rat
  exact ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ XOne37Sextic.Sextic SexticClosure⟩

/-- The levels in the formal endpoint are exactly the levels with
a positive two-power exponent in the paper. -/
theorem theorem15_levels_iff_positive_exponent (N : ℕ) :
    (∃ n : ℕ, level n = N) ↔ (∃ k : ℕ, 1 ≤ k ∧ N = 37 * 2^k) := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n+1, Nat.succ_le_succ (Nat.zero_le n), rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k-1, ?_⟩
    unfold level
    rw [Nat.sub_add_cancel hk]

set_option backward.isDefEq.respectTransparency false in
/-- The arithmetic generic fibre is the smooth proper completion of the
fine modular open at level `37 * 2^(n+1)`. The comparison fixes that open. -/
theorem exists_theorem15_smoothCompletionIso (n : ℕ) :
    ∃ hI : IsIntegral (rationalYOne (level n)),
      let := hI
      ∃ e : normalizedCurve (level n) (four_le_level n) ≅ densityModularThreeGeneric n,
        openToNormalizedCurve (level n) (four_le_level n) ≫ e.hom = densityModularThreeGenericOpen n ∧
        e.hom ≫ densityModularThreeGenericStructure n =
          normalizedCurve (level n) (four_le_level n) ↘ Spec (.of ℚ) := by
  let p := densityModularThreeStructure n
  let q := densityModularThreeGenericStructure n
  let X := densityModularThreeGeneric n
  have : IsProper p := (densityModularThreeStructure_good n).2.1
  have : SmoothOfRelativeDimension 1 p := (densityModularThreeStructure_good n).1
  have : GeometricallyIntegral p := (densityModularThreeStructure_good n).2.2
  have : IsProper q := inferInstanceAs (IsProper (pullback.fst densityThreeGenericBase p))
  have : SmoothOfRelativeDimension 1 q :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst densityThreeGenericBase p))
  have : GeometricallyIntegral q :=
    inferInstanceAs (GeometricallyIntegral (pullback.fst densityThreeGenericBase p))
  let : X.Over (Spec (.of ℚ)) := ⟨q⟩
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : IsProper (X ↘ Spec (.of ℚ)) := inferInstanceAs (IsProper q)
  have : Smooth q := SmoothOfRelativeDimension.smooth (n := 1) (f := q)
  have : X.IsCurveOver ℚ := ⟨topologicalKrullDim_eq_of_smoothOfRelativeDimension q⟩
  have : IsRegular X := IsRegular.of_smooth q
  let j := densityModularThreeGenericOpen n
  have : IsOpenImmersion j := densityModularThreeGenericOpen_isOpenImmersion n
  have : Nonempty (rationalYOne (level n)) := by
    obtain ⟨y, _, _⟩ := theorem15_closed_points n
    exact ⟨y⟩
  have hI : IsIntegral (rationalYOne (level n)) := isIntegral_of_isOpenImmersion j
  have hj : j ≫ (X ↘ Spec (.of ℚ)) = rationalStructureMap (level n) :=
    densityModularThreeGenericOpen_comp n
  let e := normalizedCurveIsoOfOpen (level n) (four_le_level n) j hj
  have : e.hom.IsOver (Spec (.of ℚ)) := by
    dsimp [e, normalizedCurveIsoOfOpen]
    infer_instance
  exact ⟨hI, e, openToNormalizedCurve_comp_isoOfOpen (level n) (four_le_level n) j hj,
    HomIsOver.comp_over⟩

end NajmanSupersingular.YOneModel

#print axioms NajmanSupersingular.YOneModel.exists_theorem15_smoothCompletionIso

#print axioms NajmanSupersingular.YOneModel.sexticClosure_isAlgClosure_rat

#print axioms NajmanSupersingular.YOneModel.theorem15_levels_iff_positive_exponent
