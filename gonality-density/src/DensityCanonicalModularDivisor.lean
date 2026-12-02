import DensityProjectiveDivisorRepresentative
import ModularJLineFinite

/-!
# Relative divisor schemes for the canonical modular model

After arbitrary affine base change, the canonical prime-to-level normalization
is finite over the projective j-line over the new base. This supplies the
proper degree-divisor representative once the curve hypotheses hold.
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry NajmanSupersingular.YOneModel

namespace GonalityDensity

noncomputable section

variable (N : ℕ) [NeZero N] (R : Type) [CommRing R] [Algebra (PrimeToLevelRing N) R]

local notation "B" => PrimeToLevelRing N
local notation "s" => Spec.algebraMap B R
local notation "X" => pullback (modularNormalizationStructure N) s
local notation "p" => pullback.fst (modularNormalizationStructure N) s
local notation "c" => pullback.snd (modularNormalizationStructure N) s
local notation "J" => modularNormalizationToJLine N
local notation "j" => projectiveLine.baseChangeProjection B R

/-- The j-map of the canonical modular model after affine base change. -/
def baseChangedModularNormalizationToJLine : X ⟶ projectiveLine R :=
  (projectiveLine.isPullback_baseChangeProjection B R).lift (p ≫ J) c (by
    rw [Category.assoc]
    exact pullback.condition)

@[reassoc] theorem baseChangedModularNormalizationToJLine_comp :
    baseChangedModularNormalizationToJLine N R ≫ (projectiveLine R ↘ Spec (.of R)) = c :=
  (projectiveLine.isPullback_baseChangeProjection B R).lift_snd _ _ _

/-- The j-map after base change is the pullback of the canonical arithmetic j-map. -/
theorem isPullback_baseChangedModularNormalizationToJLine :
    IsPullback p (baseChangedModularNormalizationToJLine N R) J j := by
  refine IsPullback.of_bot (v₂₁ := projectiveLine R ↘ Spec (.of R))
    (v₂₂ := projectiveLine B ↘ Spec (.of B)) ?_ ?_
    (projectiveLine.isPullback_baseChangeProjection B R)
  · rw [baseChangedModularNormalizationToJLine_comp]
    exact IsPullback.of_hasPullback _ _
  · exact ((projectiveLine.isPullback_baseChangeProjection B R).lift_fst _ _ _).symm

theorem baseChangedModularNormalizationToJLine_isFinite (hN : 4 ≤ N) :
    IsFinite (baseChangedModularNormalizationToJLine N R) :=
  MorphismProperty.of_isPullback (isPullback_baseChangedModularNormalizationToJLine N R)
    (modularNormalizationToJLine_isFinite N hN)

theorem baseChangedModularNormalizationStructure_isProper (hN : 4 ≤ N) : IsProper c :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _)
    (modularNormalizationStructure_isProper N hN)

private theorem exists_proper_representative_of_finite_to_jLine
    {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (.of R))] {T : Scheme}
    (f : T ⟶ projectiveLine R) [IsFinite f] (g : T ⟶ Spec (.of R)) [IsProper g]
    [SmoothOfRelativeDimension 1 g] [GeometricallyIntegral g]
    (h : f ≫ (projectiveLine R ↘ Spec (.of R)) = g) (d : ℕ) :
    ∃ H : Over (Spec (.of R)), IsProper H.hom ∧
      Nonempty ((relativeEffectiveCartierDegreeSubfunctor g d).toFunctor.RepresentableBy H) := by
  subst g
  exact ⟨finiteToProjectiveDegreeDivisorScheme R f d, inferInstance,
    ⟨finiteToProjectiveDegreeDivisorSchemeRepresentableBy R f d⟩⟩

/-- A proper representative of the actual degree-divisor functor on the base-changed
canonical modular curve. In particular the coefficient ring can be a DVR at three. -/
theorem exists_proper_baseChangedModularDegreeDivisorRepresentative
    [IsLocallyNoetherian (Spec (.of R))]
    [hcSmooth : SmoothOfRelativeDimension 1 c] [hcIntegral : GeometricallyIntegral c]
    (hN : 4 ≤ N) (d : ℕ) :
    letI := baseChangedModularNormalizationStructure_isProper N R hN
    ∃ H : Over (Spec (.of R)), IsProper H.hom ∧
      Nonempty ((relativeEffectiveCartierDegreeSubfunctor c d).toFunctor.RepresentableBy H) := by
  let := baseChangedModularNormalizationStructure_isProper N R hN
  let f := baseChangedModularNormalizationToJLine N R
  have hf : IsFinite f := baseChangedModularNormalizationToJLine_isFinite N R hN
  exact exists_proper_representative_of_finite_to_jLine f c
    (baseChangedModularNormalizationToJLine_comp N R) d

#print axioms isPullback_baseChangedModularNormalizationToJLine
#print axioms baseChangedModularNormalizationToJLine_isFinite
#print axioms exists_proper_baseChangedModularDegreeDivisorRepresentative

end

end GonalityDensity
