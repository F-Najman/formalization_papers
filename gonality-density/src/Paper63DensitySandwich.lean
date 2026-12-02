import Paper63DensitySandwichLower
import Paper63DensityUpper

/-! # The two-sided estimate for minimum density degree in equation (1.1) -/

open AlgebraicGeometry CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry GonalitySpecialization

namespace Paper63
noncomputable section

/-- Both instances of gonality in (1.1) are over ℚ. -/
theorem equation11 {C : Scheme} (f : C ⟶ Spec (.of ℚ)) [IsProper f]
    [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f] :
    (fieldMorphismGonality f : ℚ) / 2 ≤ minimumDensityDegree f ∧
      minimumDensityDegree f ≤ fieldMorphismGonality f := by
  refine ⟨(div_le_iff₀ (by norm_num : (0 : ℚ) < 2)).mpr ?_, minimumDensityDegree_le_gonality f⟩
  have h := rationalGonality_le_twice_degree_of_infinite f _ (isLeast_minimumDensityDegree f).1.2
  rw [Nat.mul_comm] at h
  exact_mod_cast h

end
end Paper63

#print axioms Paper63.equation11
