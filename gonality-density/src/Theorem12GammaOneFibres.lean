import Theorem12GammaOne
import SectionFiveGoodPrimeGonality
import Theorem12GammaOneGoodModel
import SectionFiveGoodPrimeGeneric

/-! # The Γ₁ gonality bound on the field fibres of the canonical model -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalitySpecialization
open NajmanSupersingular.YOneModel SectionFive SectionFive.GoodPrime

namespace TheoremTwelve
noncomputable section

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (hp : ¬ p ∣ N)

/-- The supersingular bound specializes to every field fibre of the smooth proper
arithmetic normalization at a good prime. -/
theorem gammaOne_fieldFibre_gonality_bound_of_good (hN : 4 ≤ N)
    [SmoothOfRelativeDimension 1 (modelStructure p N hp)]
    [IsProper (modelStructure p N hp)] [GeometricallyIntegral (modelStructure p N hp)]
    {K : Type} [Field K] (a : DVR p →+* K) :
    (p-1) * primitiveCount N ≤
      (24*(p^2+1)) * fieldMorphismGonality (fieldFibreStructure p N hp a) := by
  by_contra! h
  have H := degree_lt_gonality_of_scaled_special_bound p N hp hN (p-1) (24*(p^2+1))
    (fieldMorphismGonality (fieldFibreStructure p N hp a)) h
    (fun L _ _ _ _ ↦ gammaOne_gonality_bound N p hN hp L) (fieldBase p a)
  exact (lt_irrefl _ H)

/-- The bound holds on every field fibre at a prime away from the level. -/
theorem gammaOne_fieldFibre_gonality_bound (hN : 4 ≤ N) {K : Type} [Field K]
    (a : DVR p →+* K) :
    letI : GeometricallyIntegral (modelStructure p N hp) := (gammaOne_model_good N p hN hp).2.2
    (p-1) * primitiveCount N ≤
      (24*(p^2+1)) * fieldMorphismGonality (fieldFibreStructure p N hp a) := by
  obtain ⟨hs, hp', hi⟩ := gammaOne_model_good N p hN hp
  exact gammaOne_fieldFibre_gonality_bound_of_good N p hp hN a

include hp in
/-- The projective j-line normalization over a field agrees with the corresponding
field fibre of the good-prime arithmetic model. -/
theorem gammaOne_canonicalField_geometricallyIntegral (hN : 4 ≤ N) {K : Type} [Field K]
    (a : DVR p →+* K) (hK : (N : K) ≠ 0) :
    GeometricallyIntegral (modularJLineFiberStructure N K hK) := by
  let _ := (gammaOne_model_good N p hN hp).2.2
  let e := fieldFibreIso p N hp a hK
  exact MorphismProperty.of_isPullback (IsPullback.of_horiz_isIso
    (show CommSq e.inv (modularJLineFiberStructure N K hK) (fieldFibreStructure p N hp a)
        (𝟙 _) from ⟨by
          rw [← fieldFibreIso_comp p N hp a hK, Iso.inv_hom_id_assoc, Category.comp_id]⟩))
    (inferInstance : GeometricallyIntegral (fieldFibreStructure p N hp a))

include hp in
/-- The bound on the canonical projective curve over the given coefficient field. -/
theorem gammaOne_canonicalField_gonality_bound (hN : 4 ≤ N) {K : Type} [Field K]
    (a : DVR p →+* K) (hK : (N : K) ≠ 0) :
    letI := gammaOne_canonicalField_geometricallyIntegral N p hp hN a hK
    (p-1) * primitiveCount N ≤
      (24*(p^2+1)) * fieldMorphismGonality (modularJLineFiberStructure N K hK) := by
  obtain ⟨hs, hp', hi⟩ := gammaOne_model_good N p hN hp
  let _ := gammaOne_canonicalField_geometricallyIntegral N p hp hN a hK
  let e := fieldFibreIso p N hp a hK
  have he : e.inv ≫ fieldFibreStructure p N hp a = modularJLineFiberStructure N K hK := by
    rw [← fieldFibreIso_comp p N hp a hK, Iso.inv_hom_id_assoc]
  rw [fieldMorphismGonality_eq_of_isoOver e.symm he]
  exact gammaOne_fieldFibre_gonality_bound N p hp hN a

/-- The good-prime model base-changed to the complex numbers. -/
abbrev complexCoefficientMap : DVR p →+* ℂ :=
  (algebraMap ℚ ℂ).comp (algebraMap (DVR p) ℚ)

/-- The geometric special fibre of the good-prime model over an algebraic closure. -/
abbrev geometricSpecialCoefficientMap : DVR p →+* AlgebraicClosure (ZMod p) :=
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).comp (reduction p)

theorem gammaOne_complex_gonality_bound (hN : 4 ≤ N) :
    letI : GeometricallyIntegral (modelStructure p N hp) := (gammaOne_model_good N p hN hp).2.2
    (p-1) * primitiveCount N ≤
      (24*(p^2+1)) * fieldMorphismGonality
        (fieldFibreStructure p N hp (complexCoefficientMap p)) :=
  gammaOne_fieldFibre_gonality_bound N p hp hN (complexCoefficientMap p)

theorem gammaOne_geometricSpecial_gonality_bound (hN : 4 ≤ N) :
    letI : GeometricallyIntegral (modelStructure p N hp) := (gammaOne_model_good N p hN hp).2.2
    (p-1) * primitiveCount N ≤
      (24*(p^2+1)) * fieldMorphismGonality
        (fieldFibreStructure p N hp (geometricSpecialCoefficientMap p)) :=
  gammaOne_fieldFibre_gonality_bound N p hp hN (geometricSpecialCoefficientMap p)

#print axioms gammaOne_fieldFibre_gonality_bound_of_good
#print axioms gammaOne_fieldFibre_gonality_bound
#print axioms gammaOne_canonicalField_geometricallyIntegral
#print axioms gammaOne_canonicalField_gonality_bound
#print axioms gammaOne_complex_gonality_bound
#print axioms gammaOne_geometricSpecial_gonality_bound

end
end TheoremTwelve
