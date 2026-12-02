import IgusaAuxiliaryCommonFixed
import IgusaAuxiliaryTameDescent
import IgusaAuxiliaryOrdinaryDescent
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AntiEquivalence

/-! # Proper quotient curves presented by a fine auxiliary Igusa level -/
open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.RegularProperCurveCat
open IgusaGonality IgusaMarkedTower IgusaAuxiliaryModuli
namespace IgusaAuxiliaryCurve
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {N M p : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero M] (T : Mark K p M) (hNM : N ∣ M)

omit [IsAlgClosed K] in
private theorem fixed_isFunctionField {L : Type} [Field L] [Algebra K L] (hL : IsFunctionField K L)
    {G : Type} [Group G] [Finite G] (ρ : G →* (L ≃ₐ[K] L)) (H : Subgroup G) :
    IsFunctionField K (IntermediateField.fixedField (H.map ρ)) := by
  let A := H.map ρ
  let : Finite A := Finite.of_surjective _ (ρ.subgroupMap_surjective H)
  let : Fintype A := Fintype.ofFinite _
  let : Algebra.IsAlgebraic (IntermediateField.fixedField A) L :=
    inferInstanceAs (Algebra.IsAlgebraic (FixedPoints.subfield A L) L)
  exact hL.of_isAlgebraic_top

/-- At exponent zero the coarse quotient uses the tame component. At positive exponent
it uses the primitive cover and the joint action of the Igusa units and tame basis changes. -/
def quotientField : (e : ℕ) → Subgroup (LevelGroup p e N) → FunctionFieldCat K
  | 0, H =>
    let ρ := T.tameFieldAction (Theorem12.tameComponent_stable T)
    let H' := H.comap (tameReduction p 0 hNM)
    FunctionFieldCat.of (IntermediateField.fixedField (H'.map ρ)) (fixed_isFunctionField T.base_oneVariable ρ H')
  | n+1, H =>
    let ρ := T.jointFieldAction (Theorem12.tameComponent_stable T) n
    let H' := H.comap (tameReduction p (n+1) hNM)
    FunctionFieldCat.of (IntermediateField.fixedField (H'.map ρ)) (fixed_isFunctionField (T.oneVariable n) ρ H')

/-- The regular proper curve over the ground field associated with the geometric quotient field. -/
def quotientCurve (e : ℕ) (H : Subgroup (LevelGroup p e N)) : RegularProperCurveCat K :=
  (twoChartModelFunctor K).obj (op (quotientField T hNM e H))

def quotientCurveFunctionField (e : ℕ) (H : Subgroup (LevelGroup p e N)) :
    (quotientCurve T hNM e H).toScheme.functionField ≃ₐ[K] (quotientField T hNM e H) :=
  twoChartModel.functionFieldEquiv (transcendental_modelGenerator (quotientField T hNM e H))

/-- Theorem 7.5 for the smooth proper model of every fine presentation of the tame level. -/
theorem presentation_bound (e : ℕ) (H : Subgroup (LevelGroup p e N)) (hH : diagonalSign p e N ∈ H) :
    (p-1)*H.index ≤ 12*(p^2+1)*gonality K (quotientCurve T hNM e H).toScheme.functionField := by
  cases e with
  | zero =>
    rw [(quotientCurveFunctionField T hNM 0 H).gonality_eq]
    change _ ≤ _ * gonality K (T.tameFixed _ (H.comap (tameReduction p 0 hNM)))
    simpa only [tameReduction_index_comap] using
      IgusaAllTame.theorem_7_5_tame T (H.comap (tameReduction p 0 hNM))
        ((diagonalSign_mem_comap_tameReduction hNM H).mpr hH)
  | succ n =>
    rw [(quotientCurveFunctionField T hNM (n+1) H).gonality_eq]
    change _ ≤ _ * gonality K (T.jointFixed _ n (H.comap (tameReduction p (n+1) hNM)))
    simpa only [tameReduction_index_comap] using
      IgusaAllTame.theorem_7_5_positive T n (H.comap (tameReduction p (n+1) hNM))
        ((diagonalSign_mem_comap_tameReduction hNM H).mpr hH)

/-- An equivalence of quotient fields gives an isomorphism of their proper models over K. -/
def isoOfFieldEquiv {F G : FunctionFieldCat K} (a : F ≃ₐ[K] G) :
    (twoChartModelFunctor K).obj (op F) ≅ (twoChartModelFunctor K).obj (op G) :=
  (twoChartModelFunctor K).mapIso (FunctionFieldCat.isoMk a).symm.op

/-- The proper curve is independent, up to K-isomorphism, of both the auxiliary tame level
and the chosen supersingular mark presenting the retained level one or two. -/
def small_presentation_iso {B : ℕ} [NeZero B] (U : Mark K p B) (hNB : N ∣ B)
    (hN₀ : 0 < N) (hN₂ : N ≤ 2) (e : ℕ) (H : Subgroup (LevelGroup p e N)) :
    quotientCurve T hNM e H ≅ quotientCurve U hNB e H := by
  apply isoOfFieldEquiv
  cases e with
  | zero =>
    exact (IgusaAuxiliaryCommon.tame_pulledBack_comparison T U hNM hNB hN₀ hN₂ H).some
  | succ n =>
    exact (IgusaAuxiliaryCommon.positive_pulledBack_comparison T U hNM hNB hN₀ hN₂ n H).some

#print axioms small_presentation_iso
#print axioms presentation_bound
end
end IgusaAuxiliaryCurve
