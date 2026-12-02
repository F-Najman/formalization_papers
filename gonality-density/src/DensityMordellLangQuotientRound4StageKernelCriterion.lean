import DensityMordellLangQuotientRound4FieldStageDiagram
import DensityMordellLangQuotientRound4KernelDescent
import DensityMordellLangQuotientRound4FiniteKernel

/-!
# Quotient-kernel descent specialized to the finite-field diagram
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω]

local notation "Ground" => Spec (CommRingCat.of k)
local notation "Stage" => (TauCeti.IntermediateField.FiniteSubextension k Ω)ᵒᵖ
local notation "FD" => fieldStageDiagram k Ω
local notation "FC" => fieldStageCone k Ω

set_option maxHeartbeats 110000 in
set_option linter.defProp false in
/-- An exact quotient projection at a finite field stage gives the ordinary
abelian quotient over the ground field. -/
private def fieldStageAbelianQuotientFn [CharZero k] (j : Stage) :=
  @exists_abelianSubvarietySchemeQuotient_of_finiteExtension_kernelPair k j.unop.val
    _ _ _ _ j.unop.property

set_option maxHeartbeats 250000 in
/-- Apply the finite-extension quotient criterion to the diagram's structure
map, with the quotient and kernel pair expressed on the diagram itself. -/
theorem exists_abelianSubvarietySchemeQuotient_of_fieldStage [CharZero k] (j : Stage)
    {J C : AbelianVariety k} (i : C.toOver ⟶ J.toOver)
    (hi : IsMonHom i) (hCI : IsClosedImmersion i.left) (Q : Over ((FD).obj j)) :
    ∀ (q₀ : (Over.pullback ((fieldStageGround k Ω).app j)).obj J.toOver ⟶ Q),
      Flat q₀.left → Surjective q₀.left → LocallyOfFinitePresentation q₀.left →
      IsKernelPair q₀
        ((Over.pullback ((fieldStageGround k Ω).app j)).map (cosetSliceFst i (𝟙 J.toOver)))
        ((Over.pullback ((fieldStageGround k Ω).app j)).map (cosetSliceSnd i (𝟙 J.toOver))) →
      ∃ (A : AbelianVariety k) (q : J.toOver ⟶ A.toOver) (_ : IsMonHom q),
        Surjective q.left ∧ IsPullback i (toUnit C.toOver) q η[A.toOver] := by
  have h : (fieldStageGround k Ω).app j = quotientStageStructure k Ω j := rfl
  rw [h]
  exact @fieldStageAbelianQuotientFn k Ω _ _ _ _ j J C i hi hCI Q

#print axioms fieldStageAbelianQuotientFn
#print axioms exists_abelianSubvarietySchemeQuotient_of_fieldStage

end
end GonalityDensity
