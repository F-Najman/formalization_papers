import DensityMordellLangQuotientRound4FiniteStageProjection

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω]

local notation "Ground" => Spec (CommRingCat.of k)
local notation "Omega" => Spec (CommRingCat.of Ω)
local notation "Stage" => (TauCeti.IntermediateField.FiniteSubextension k Ω)ᵒᵖ

abbrev fieldStageDiagram : Stage ⥤ Scheme.{u} := quotientFiniteExtensionDiagram k Ω

local notation "FD" => fieldStageDiagram k Ω

def fieldStageCone : Cone FD where
  pt := Omega
  π :=
    { app i := (quotientFiniteExtensionCone k Ω).π.app i
      naturality _ _ f := (quotientFiniteExtensionCone k Ω).π.naturality f }

local notation "FC" => fieldStageCone k Ω

def fieldStageGround : FD ⟶ (Functor.const Stage).obj Ground where
  app i := Spec.algebraMap k i.unop.val
  naturality _ _ f := (quotientStageStructure_comp k Ω f).trans (Category.comp_id _).symm

def fieldStageLimit [Algebra.IsAlgebraic k Ω] : IsLimit FC where
  lift s := (quotientFiniteExtensionLimit k Ω).lift s
  fac s j := (quotientFiniteExtensionLimit k Ω).fac s j
  uniq s m h := (quotientFiniteExtensionLimit k Ω).uniq s m h

private theorem fieldStageCone_π (i : Stage) :
    (FC).π.app i = (quotientFiniteExtensionCone k Ω).π.app i := rfl

private theorem fieldStageGround_app (i : Stage) :
    (fieldStageGround k Ω).app i = quotientStageStructure k Ω i := rfl

theorem fieldStageCone_ground (i : Stage) :
    (FC).π.app i ≫ (fieldStageGround k Ω).app i = Spec.algebraMap k Ω := by
  rw [fieldStageCone_π, fieldStageGround_app]
  exact quotientStageProjection_comp k Ω i

theorem fieldStageAffine {i j : Stage} (f : i ⟶ j) : IsAffineHom ((FD).map f) := by
  change IsAffineHom (Spec.map _)
  infer_instance

theorem fieldStageCompact (i : Stage) : CompactSpace ((FD).obj i) :=
  inferInstanceAs (CompactSpace (Spec (CommRingCat.of i.unop.val)))

theorem fieldStageQS (i : Stage) : QuasiSeparatedSpace ((FD).obj i) :=
  inferInstanceAs (QuasiSeparatedSpace (Spec (CommRingCat.of i.unop.val)))


#print axioms fieldStageLimit
#print axioms fieldStageCone_ground

end
end GonalityDensity
