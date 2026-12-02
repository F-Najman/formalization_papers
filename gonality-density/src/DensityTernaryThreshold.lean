import DensityTernaryModular

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable (k : ℕ) {C₀ : Scheme} (c₀ : C₀ ⟶ baseField TernaryNine)
  (i₀ : geometricCurve (towerLevel k) TernaryNine ⟶ C₀)
  (hi₀ : i₀ ≫ c₀ = structureMap (towerLevel k) TernaryNine)

include hi₀ in
/-- The characteristic-three gonality bound transfers from the fine open to any integral
geometric compactification that contains it. -/
theorem ternaryCompactificationGonality [IsOpenImmersion i₀]
    [IsIntegral (pullback c₀ ternaryBaseChange)] :
    letI : (pullback c₀ ternaryBaseChange).Over (baseField TernaryGeom) :=
      ⟨pullback.snd c₀ ternaryBaseChange⟩
    (ArithmeticFunction.jordanTotient 2 (towerLevel k) : ℚ) / 120 ≤
      (gonality TernaryGeom (pullback c₀ ternaryBaseChange).functionField : ℚ) := by
  let _ : (pullback c₀ ternaryBaseChange).Over (baseField TernaryGeom) :=
    ⟨pullback.snd c₀ ternaryBaseChange⟩
  let Y := geometricCurve (towerLevel k) TernaryGeom
  let j : Y ⟶ pullback c₀ ternaryBaseChange :=
    (ternaryComparison k).hom ≫ ternaryOpenImmersion k c₀ i₀ hi₀
  have : IsOpenImmersion j := by
    change IsOpenImmersion ((ternaryComparison k).hom ≫ ternaryOpenImmersion k c₀ i₀ hi₀)
    infer_instance
  obtain ⟨t₀⟩ : Nonempty (ternaryAgreementPoints k) := by
    apply Finite.card_pos_iff.mp
    rw [card_ternaryAgreementPoints]
    positivity
  have : Nonempty Y := ⟨ternarySection k t₀ (IsLocalRing.closedPoint TernaryGeom)⟩
  have : IsIntegral Y := AlgebraicGeometry.isIntegral_of_isOpenImmersion j
  have : j.IsOver (baseField TernaryGeom) := ⟨by
    change ((ternaryComparison k).hom ≫ ternaryOpenImmersion k c₀ i₀ hi₀) ≫
      pullback.snd c₀ ternaryBaseChange = structureMap (towerLevel k) TernaryGeom
    rw [Category.assoc, ternaryOpenImmersion_snd]
    exact (isPullback_baseChangeProjection (towerLevel k)
      ternaryBaseChange).isoPullback_hom_snd⟩
  let e : (pullback c₀ ternaryBaseChange).functionField ≃ₐ[TernaryGeom] Y.functionField :=
    AlgEquiv.ofRingEquiv (f := j.functionFieldEquiv) (j.functionFieldMap_algebraMap TernaryGeom)
  simpa only [e.gonality_eq] using
    (jordanTotient_div_120_le_gonality_char_three
      (K := TernaryGeom) (towerLevel_ge_four k) (towerLevel_coprime_three k))

include hi₀ in
/-- The numerical threshold in Theorem 1.3(a) is below geometric gonality, as required in
the low-degree divisor argument. -/
theorem ternaryCompactification_degree_lt_gonality [IsOpenImmersion i₀]
    [IsIntegral (pullback c₀ ternaryBaseChange)] (d : ℕ)
    (hd : 96 * (d : ℚ) < (ArithmeticFunction.jordanTotient 2 (towerLevel k) : ℚ) / 2) :
    letI : (pullback c₀ ternaryBaseChange).Over (baseField TernaryGeom) :=
      ⟨pullback.snd c₀ ternaryBaseChange⟩
    d < gonality TernaryGeom (pullback c₀ ternaryBaseChange).functionField := by
  let _ : (pullback c₀ ternaryBaseChange).Over (baseField TernaryGeom) :=
    ⟨pullback.snd c₀ ternaryBaseChange⟩
  have h := ternaryCompactificationGonality k c₀ i₀ hi₀
  have hq : (d : ℚ) < (gonality TernaryGeom (pullback c₀ ternaryBaseChange).functionField : ℚ) := by
    linarith [show (0 : ℚ) ≤ d by positivity]
  exact_mod_cast hq

#print axioms ternaryCompactificationGonality
#print axioms ternaryCompactification_degree_lt_gonality

end

end NajmanSupersingular.YOneModel
