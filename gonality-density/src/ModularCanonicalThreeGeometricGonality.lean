import ModularCanonicalThreeGonality
import GeometricGonalitySpecialization
import DensityTernaryAbel
import DensityProjectiveDivisorRepresentative

/-!
# The geometric gonality threshold on every field fibre of the canonical modular curve
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity GonalitySpecialization

namespace NajmanSupersingular.YOneModel

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

local notation "DVR3" => modularThreeDVR

private theorem char_three_of_specialization_field {K : Type} [Field K]
    (g : Spec (.of K) ⟶ Spec (.of DVR3)) (hg : g default = closedPoint DVR3) : CharP K 3 := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective g
  have hg' : PrimeSpectrum.comap a.hom (default : Spec (.of K)) = closedPoint DVR3 :=
    (Spec.map_apply (f := a) _).symm.trans hg
  have hbot : (default : Spec (.of K)) = (⊥ : PrimeSpectrum K) := Subsingleton.elim _ _
  rw [hbot] at hg'
  have hker : RingHom.ker a.hom = maximalIdeal DVR3 := congrArg PrimeSpectrum.asIdeal hg'
  let e : ZMod 3 →+* K := (Ideal.Quotient.lift (maximalIdeal DVR3) a.hom hker.ge).comp
    modularThreeResidueFieldIso.symm.toRingHom
  exact charP_of_injective_ringHom e.injective 3

local instance (n : ℕ) {K : Type} [Field K] (g : Spec (.of K) ⟶ Spec (.of DVR3)) :
    GeometricallyIntegral (pullback.fst g (densityModularThreeStructure n)) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback g (densityModularThreeStructure n)).flip
    (densityModularThreeStructure_good n).2.2

/-- On every algebraically closed field fibre above the closed point at three, the numerical
threshold lies below gonality. -/
theorem densityModularThree_degree_lt_gonality_of_geometricClosedPoint
    (n d : ℕ) (hd : 96 * d < 684 * (3 * 4 ^ n))
    {K : Type} [Field K] [IsAlgClosed K]
    (g : Spec (.of K) ⟶ Spec (.of DVR3)) (hg : g default = closedPoint DVR3) :
    d < fieldMorphismGonality (pullback.fst g (densityModularThreeStructure n)) := by
  have : CharP K 3 := char_three_of_specialization_field g hg
  obtain ⟨a, rfl⟩ := Spec.map_surjective g
  let g := Spec.map a
  let c := pullback.fst g (densityModularThreeStructure n)
  let hK := towerLevel_nonzero_char_three n K
  let i := modularCanonicalThreeFiberOpen (towerLevel n) (primeThreeLevel_nonzero n) a.hom hK
  have hi : IsOpenImmersion i := modularCanonicalThreeFiberOpen_isOpenImmersion
    (towerLevel n) (towerLevel_ge_four n) (primeThreeLevel_nonzero n) a.hom hK
  have hic : i ≫ c = structureMap (towerLevel n) K := modularCanonicalThreeFiberOpen_comp ..
  let b : baseField K ⟶ baseField K := 𝟙 _
  let c' := pullback.snd c b
  have h := (IsPullback.of_hasPullback g (densityModularThreeStructure n)).flip
  obtain ⟨hs, hp, hI⟩ := densityModularThreeStructure_good n
  have hSc : SmoothOfRelativeDimension 1 c := MorphismProperty.of_isPullback h hs
  have hPc : IsProper c := MorphismProperty.of_isPullback h hp
  have hIc : GeometricallyIntegral c := MorphismProperty.of_isPullback h hI
  have hIc' : GeometricallyIntegral c' := MorphismProperty.of_isPullback (IsPullback.of_hasPullback c b) hIc
  have : IsIntegral (pullback c b) := GeometricallyIntegral.isIntegral_of_subsingleton c'
  have hgon := ternaryCompactificationGonality_after_baseChange n c i hic b
  let _ : (pullback c b).Over (baseField K) := ⟨c'⟩
  have hLt : d < fieldMorphismGonality c' := by
    have hq := densityThreshold_lt_ternaryJordanTotient_half n d hd
    have hd' : (d : ℚ) < (gonality K (pullback c b).functionField : ℚ) := by
      linarith [show (0 : ℚ) ≤ d by positivity]
    exact_mod_cast hd'
  have : IsIso b := by dsimp [b]; infer_instance
  exact (fieldMorphismGonality_eq_of_isPullback_iso (IsPullback.of_hasPullback c b)) ▸ hLt

private theorem exists_properDegreeDivisorRepresentative_of_comp
    {X : Scheme} (j : X ⟶ projectiveLine DVR3) [IsFinite j]
    (f : X ⟶ Spec (.of DVR3)) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyIntegral f] (h : j ≫ (projectiveLine DVR3 ↘ Spec (.of DVR3)) = f) (d : ℕ) :
    ∃ H : Over (Spec (.of DVR3)), IsProper H.hom ∧
      Nonempty ((relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H) := by
  subst f
  exact ⟨finiteToProjectiveDegreeDivisorScheme DVR3 j d, inferInstance,
    ⟨finiteToProjectiveDegreeDivisorSchemeRepresentableBy DVR3 j d⟩⟩

/-- The proper relative divisor scheme on the very same three-local canonical model. -/
theorem densityModularThree_exists_properDegreeDivisorRepresentative (n d : ℕ) :
    letI := (densityModularThreeStructure_good n).2.1
    letI := (densityModularThreeStructure_good n).1
    ∃ H : Over (Spec (.of DVR3)), IsProper H.hom ∧
      Nonempty ((relativeEffectiveCartierDegreeSubfunctor (densityModularThreeStructure n) d).toFunctor.RepresentableBy H) := by
  let := (densityModularThreeStructure_good n).2.1
  have := (densityModularThreeStructure_good n).1
  have := (densityModularThreeStructure_good n).2.2
  have := densityModularThreeJMap_isFinite n
  exact exists_properDegreeDivisorRepresentative_of_comp (densityModularThreeJMap n)
    (densityModularThreeStructure n) (densityModularThreeJMap_comp n) d

/-- At the paper's threshold, every field-valued fibre of the canonical three-local modular
curve has gonality greater than the degree, including after arbitrary field extension. -/
theorem densityModularThree_degree_lt_gonality_of_fieldPoint
    (n d : ℕ) (hd : 96 * d < 684 * (3 * 4 ^ n))
    {K : Type} [Field K] (g : Spec (.of K) ⟶ Spec (.of DVR3)) :
    d < fieldMorphismGonality (pullback.fst g (densityModularThreeStructure n)) := by
  let X := densityModularThreeModel n
  let c := densityModularThreeStructure n
  let : X.Over (Spec (.of DVR3)) := ⟨c⟩
  let j := densityModularThreeJMap n
  have : IsFinite j := densityModularThreeJMap_isFinite n
  have : j.IsOver (Spec (.of DVR3)) := ⟨densityModularThreeJMap_comp n⟩
  obtain ⟨hs, hp, hi⟩ := densityModularThreeStructure_good n
  have hs' : SmoothOfRelativeDimension 1 (X ↘ Spec (.of DVR3)) := hs
  have hp' : IsProper (X ↘ Spec (.of DVR3)) := hp
  have hi' : GeometricallyIntegral (X ↘ Spec (.of DVR3)) := hi
  exact degree_lt_gonality_of_properDivisors_of_closedPoint j d
    (fun e _ ↦ densityModularThree_exists_properDegreeDivisorRepresentative n e)
    (fun g' hg' ↦ densityModularThree_degree_lt_gonality_of_geometricClosedPoint n d hd g' hg') g

#print axioms densityModularThree_degree_lt_gonality_of_geometricClosedPoint
#print axioms densityModularThree_exists_properDegreeDivisorRepresentative
#print axioms densityModularThree_degree_lt_gonality_of_fieldPoint

end
end NajmanSupersingular.YOneModel
