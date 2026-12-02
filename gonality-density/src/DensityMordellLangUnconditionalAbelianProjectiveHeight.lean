import DensityCubeAbelianProjectivityInfiniteField
import DensityMordellLangActualProjectiveHeight

/-! # Projective and canonical height models over every number field -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [NumberField k] (A : AbelianVariety k)

/-- Every abelian variety over a number field carries projective coordinates
and their canonical quadratic height on its actual rational points. -/
theorem nonempty_abelianProjectiveHeightData :
    Nonempty (AbelianProjectiveHeightData A) := by
  letI : A.toScheme.Over (Spec (.of k)) := ⟨A.toOver.hom⟩
  letI : A.toScheme.IsProjectiveOver k := isProjectiveOver_abelianVariety_of_infinite A
  exact nonempty_abelianProjectiveHeightData_of_projective A

/-- Mordell–Weil finite generation holds for the actual rational point group
of a native abelian variety without a projectivity premise. -/
theorem moduleFinite_rationalPointGroup_abelianVariety :
    Module.Finite ℤ (Additive ((𝟙_ (Over (Spec (.of k)))) ⟶ A.toOver)) := by
  letI : A.toScheme.Over (Spec (.of k)) := ⟨A.toOver.hom⟩
  letI : A.toScheme.IsProjectiveOver k := isProjectiveOver_abelianVariety_of_infinite A
  exact moduleFinite_rationalPointGroup_of_projectiveAbelianVariety A

#print axioms nonempty_abelianProjectiveHeightData
#print axioms moduleFinite_rationalPointGroup_abelianVariety

end GonalityDensity
