import DensityMordellLangQuotientRound4FieldStageDiagram
import DensityMordellLangQuotientRound4ModelCertificate

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]

local notation "Ground" => Spec (CommRingCat.of k)
local notation "Stage" => (TauCeti.IntermediateField.FiniteSubextension k Ω)ᵒᵖ
local notation "FD" => fieldStageDiagram k Ω
local notation "FC" => fieldStageCone k Ω

set_option maxHeartbeats 100000 in
set_option linter.defProp false in
set_option warn.classDefReducibility false in
/-- The finite-subextension diagram supplies a model of both the target
scheme and a morphism from a ground-field scheme. -/
def nonempty_fieldStageModel (i₀ : Stage) :=
  @nonempty_schemeMapStageModel Stage _ FD Ground inferInstance (fun f ↦ fieldStageAffine k Ω f)
    (fieldStageCompact k Ω) (fieldStageQS k Ω) FC (fieldStageLimit k Ω)
    (fieldStageGround k Ω) (Spec.algebraMap k Ω) (fieldStageCone_ground k Ω) i₀

#print axioms nonempty_fieldStageModel

end
end GonalityDensity
