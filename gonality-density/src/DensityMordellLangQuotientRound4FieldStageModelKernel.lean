import DensityMordellLangQuotientRound4FieldStageDiagram
import DensityMordellLangQuotientRound4ModelKernel

/-!
# Fppf and kernel-pair data of a finite-stage scheme model
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω]

local notation "Ground" => Spec (CommRingCat.of k)
local notation "Stage" => (TauCeti.IntermediateField.FiniteSubextension k Ω)ᵒᵖ
local notation "FD" => fieldStageDiagram k Ω
local notation "FC" => fieldStageCone k Ω
local notation "g" => Spec.algebraMap k Ω

set_option maxHeartbeats 350000 in
/-- The model of an fppf projection inherits the original kernel pair
after base change to its finite subextension. -/
theorem fieldStageModel_fppf_kernelPair {R X : Over Ground} (p₁ p₂ : R ⟶ X)
    {P : Over (FC).pt} (q : (Over.pullback g).obj X ⟶ P)
    (M : SchemeMapStageModel FC (fieldStageGround k Ω) g (fieldStageCone_ground k Ω) q)
    (hFlat : Flat q.left) (hSurj : Surjective q.left) (hLFP : LocallyOfFinitePresentation q.left)
    (hK : IsKernelPair q ((Over.pullback g).map p₁) ((Over.pullback g).map p₂)) :
    Flat M.map.left ∧ Surjective M.map.left ∧ LocallyOfFinitePresentation M.map.left ∧
      IsKernelPair M.map
        ((Over.pullback ((fieldStageGround k Ω).app M.index)).map p₁)
        ((Over.pullback ((fieldStageGround k Ω).app M.index)).map p₂) := by
  let L := M.index.unop.val
  have hs : Surjective ((FC).π.app M.index) :=
    inferInstanceAs (Surjective (Spec.algebraMap L Ω))
  have hf : Flat ((FC).π.app M.index) := inferInstanceAs (Flat (Spec.algebraMap L Ω))
  have hq : QuasiCompact ((FC).π.app M.index) :=
    inferInstanceAs (QuasiCompact (Spec.algebraMap L Ω))
  exact @SchemeMapStageModel.fppfKernelPair Stage _ FD Ground FC (fieldStageGround k Ω)
    g (fieldStageCone_ground k Ω) R X p₁ p₂ P q M hs hf hq hFlat hSurj hLFP hK

#print axioms fieldStageModel_fppf_kernelPair

end
end GonalityDensity
