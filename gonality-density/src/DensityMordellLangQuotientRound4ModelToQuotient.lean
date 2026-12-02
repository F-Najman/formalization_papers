import DensityMordellLangQuotientRound4FieldStageModel
import DensityMordellLangQuotientRound4StageKernelCriterion
import DensityMordellLangQuotientRound4FieldStageModelKernel

/-!
# Arithmetic abelian quotients from a finite-stage model and its projection
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [CharZero k]

local notation "FC" => fieldStageCone k Ω
local notation "g" => Spec.algebraMap k Ω

set_option maxHeartbeats 400000 in
/-- Given a finite-stage model and its exact kernel-pair comparison, the
geometric abelian quotient descends to the ground field. -/
theorem exists_abelianSubvarietySchemeQuotient_of_fieldStageModel
    {J C : AbelianVariety k} (i : C.toOver ⟶ J.toOver)
    (hi : IsMonHom i) (hCI : IsClosedImmersion i.left)
    {P : Over (FC).pt} (q : (Over.pullback g).obj J.toOver ⟶ P)
    (M : SchemeMapStageModel FC (fieldStageGround k Ω) g (fieldStageCone_ground k Ω) q)
    (hFlat : Flat q.left) (hSurj : Surjective q.left) (hLFP : LocallyOfFinitePresentation q.left)
    (hK : IsKernelPair q
      ((Over.pullback g).map (cosetSliceFst i (𝟙 J.toOver)))
      ((Over.pullback g).map (cosetSliceSnd i (𝟙 J.toOver)))) :
    ∃ (A : AbelianVariety k) (w : J.toOver ⟶ A.toOver) (_ : IsMonHom w),
      Surjective w.left ∧ IsPullback i (toUnit C.toOver) w η[A.toOver] := by
  obtain ⟨hf, hu, hp, hK₀⟩ :=
    @fieldStageModel_fppf_kernelPair k Ω _ _ _ (cosetSliceRelation i (𝟙 J.toOver)) J.toOver
      (cosetSliceFst i (𝟙 J.toOver)) (cosetSliceSnd i (𝟙 J.toOver)) P q M hFlat hSurj hLFP hK
  exact @exists_abelianSubvarietySchemeQuotient_of_fieldStage k Ω _ _ _ _ M.index
    J C i hi hCI M.target M.map hf hu hp hK₀

#print axioms exists_abelianSubvarietySchemeQuotient_of_fieldStageModel

end
end GonalityDensity
