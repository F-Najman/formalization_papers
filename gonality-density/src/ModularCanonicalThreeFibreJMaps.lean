import ModularCanonicalThreeGonality

/-!
# Finite j maps on the actual field fibres of the three-local canonical model
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

local notation "DVR3" => modularThreeDVR

set_option backward.isDefEq.respectTransparency false

section FieldFibre

variable (n : ℕ) {K : Type} [Field K] (a : DVR3 →+* K)

local notation "b" => Spec.map (CommRingCat.ofHom a)
local notation "f" => densityModularThreeStructure n
local notation "X" => pullback b f
local notation "p" => pullback.fst b f
local notation "g" => pullback.snd b f

/-- The canonical map to the field j-line obtained by changing coefficients in the finite
j-map of the three-local model. -/
def densityModularThreeFieldJMap : X ⟶ projectiveLine K :=
  let : Algebra DVR3 K := a.toAlgebra
  (projectiveLine.isPullback_baseChangeProjection DVR3 K).lift
    (g ≫ densityModularThreeJMap n) p (by
      rw [Category.assoc, densityModularThreeJMap_comp]
      have h : p ≫ b = g ≫ f := pullback.condition
      exact h.symm)

@[reassoc]
theorem densityModularThreeFieldJMap_comp :
    densityModularThreeFieldJMap n a ≫ (projectiveLine K ↘ Spec (.of K)) = p := by
  let : Algebra DVR3 K := a.toAlgebra
  exact (projectiveLine.isPullback_baseChangeProjection DVR3 K).lift_snd _ _ _

/-- The square defining the field j-map is Cartesian over the original three-local j-map. -/
theorem isPullback_densityModularThreeFieldJMap :
    let : Algebra DVR3 K := a.toAlgebra
    IsPullback g (densityModularThreeFieldJMap n a) (densityModularThreeJMap n)
      (projectiveLine.baseChangeProjection DVR3 K) := by
  let : Algebra DVR3 K := a.toAlgebra
  let e := projectiveLine.isPullback_baseChangeProjection DVR3 K
  refine IsPullback.of_bot (v₂₁ := projectiveLine K ↘ Spec (.of K))
    (v₂₂ := projectiveLine DVR3 ↘ Spec (.of DVR3)) ?_ ?_ e
  · rw [densityModularThreeFieldJMap_comp, densityModularThreeJMap_comp]
    exact (IsPullback.of_hasPullback b f).flip
  · exact (e.lift_fst _ _ _).symm

theorem densityModularThreeFieldJMap_isFinite :
    IsFinite (densityModularThreeFieldJMap n a) := by
  let : Algebra DVR3 K := a.toAlgebra
  exact MorphismProperty.of_isPullback (isPullback_densityModularThreeFieldJMap n a)
    (densityModularThreeJMap_isFinite n)

end FieldFibre

private abbrev densityNineReduction : DVR3 →+* TernaryNine :=
  (algebraMap (ZMod 3) TernaryNine).comp modularThreeResidueMap

/-- The finite j-map of the actual `𝔽₉` model used for the ninth-power Frobenius argument. -/
def densityModularThreeNineJMap (n : ℕ) : densityModularThreeNine n ⟶ projectiveLine TernaryNine :=
  densityModularThreeFieldJMap n densityNineReduction

theorem densityModularThreeNineJMap_isFinite (n : ℕ) :
    IsFinite (densityModularThreeNineJMap n) := densityModularThreeFieldJMap_isFinite n densityNineReduction

@[reassoc]
theorem densityModularThreeNineJMap_comp (n : ℕ) :
    densityModularThreeNineJMap n ≫ (projectiveLine TernaryNine ↘ baseField TernaryNine) =
      densityModularThreeNineStructure n := densityModularThreeFieldJMap_comp n densityNineReduction

instance densityModularThreeNineOver (n : ℕ) :
    (densityModularThreeNine n).Over (baseField TernaryNine) := ⟨densityModularThreeNineStructure n⟩

theorem densityModularThreeNineJMap_isOver (n : ℕ) :
    (densityModularThreeNineJMap n).IsOver (baseField TernaryNine) :=
  ⟨densityModularThreeNineJMap_comp n⟩

theorem densityModularThreeNineStructure_smoothOfRelativeDimension (n : ℕ) :
    SmoothOfRelativeDimension 1 (densityModularThreeNineStructure n) :=
  (densityModularThreeNineStructure_good n).1

theorem densityModularThreeNineStructure_isProper (n : ℕ) :
    IsProper (densityModularThreeNineStructure n) :=
  (densityModularThreeNineStructure_good n).2.1

theorem densityModularThreeNineStructure_geometricallyIntegral (n : ℕ) :
    GeometricallyIntegral (densityModularThreeNineStructure n) :=
  (densityModularThreeNineStructure_good n).2.2

/-- The finite j-map of the actual rational generic model. -/
def densityModularThreeGenericJMap (n : ℕ) : densityModularThreeGeneric n ⟶ projectiveLine ℚ :=
  densityModularThreeFieldJMap n (algebraMap DVR3 ℚ)

theorem densityModularThreeGenericJMap_isFinite (n : ℕ) :
    IsFinite (densityModularThreeGenericJMap n) := densityModularThreeFieldJMap_isFinite n (algebraMap DVR3 ℚ)

@[reassoc]
theorem densityModularThreeGenericJMap_comp (n : ℕ) :
    densityModularThreeGenericJMap n ≫ (projectiveLine ℚ ↘ baseField ℚ) =
      densityModularThreeGenericStructure n := densityModularThreeFieldJMap_comp n (algebraMap DVR3 ℚ)

instance densityModularThreeGenericOver (n : ℕ) :
    (densityModularThreeGeneric n).Over (baseField ℚ) := ⟨densityModularThreeGenericStructure n⟩

theorem densityModularThreeGenericJMap_isOver (n : ℕ) :
    (densityModularThreeGenericJMap n).IsOver (baseField ℚ) :=
  ⟨densityModularThreeGenericJMap_comp n⟩

#print axioms isPullback_densityModularThreeFieldJMap
#print axioms densityModularThreeNineJMap_isFinite
#print axioms densityModularThreeNineJMap_isOver
#print axioms densityModularThreeNineStructure_smoothOfRelativeDimension
#print axioms densityModularThreeNineStructure_isProper
#print axioms densityModularThreeNineStructure_geometricallyIntegral
#print axioms densityModularThreeGenericJMap_isFinite
#print axioms densityModularThreeGenericJMap_isOver

end
end NajmanSupersingular.YOneModel
