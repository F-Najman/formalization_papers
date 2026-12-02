import DensityModularHenselFibreComparison
import DensityClosedParameterDVR

/-! # Specialization through the ordinary Henselization -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open NajmanSupersingular.YOneModel

namespace GonalityDensity

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

local notation "Rₕ" => modularThreeHenselDVR
local notation "Sₕ" => Spec (CommRingCat.of modularThreeHenselDVR)
local notation "S" => Spec (CommRingCat.of modularThreeDVR)
local notation "K" => modularThreeHenselFraction
local notation "κ" => IsLocalRing.ResidueField modularThreeHenselDVR
local notation "b" => densityThreeHenselBase
local notation "ηₕ" => densityThreeHenselGenericBase

local instance : IsDiscreteValuationRing Rₕ := modularThreeHenselDVR_isDiscreteValuationRing
local instance : Finite κ :=
  Finite.of_injective modularThreeHenselResidueFieldIso modularThreeHenselResidueFieldIso.injective

/-- The actual field with nine elements as an extension of the Henselian residue field. -/
def modularHenselResidueToNine : κ →+* TernaryNine :=
  (algebraMap (ZMod 3) TernaryNine).comp modularThreeHenselResidueFieldIso.toRingHom

local instance : Algebra κ TernaryNine := modularHenselResidueToNine.toAlgebra

local notation "s" => Spec.algebraMap modularThreeHenselDVR
  (IsLocalRing.ResidueField modularThreeHenselDVR)

theorem modularHenselResidueExtension_comp :
    (Spec.algebraMap κ TernaryNine ≫ s) ≫ b = densityThreeNineBase := by
  have h₁ : Spec.algebraMap κ TernaryNine ≫ s = densityThreeHenselNineBase := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    rfl
  rw [h₁, densityThreeHenselNineBase_comp]

set_option maxHeartbeats 5500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A generic translate in the closed image of the Henselian Abel morphism gives a
positive-dimensional abelian parameter admitting a closed immersion into the original
divisor scheme after reduction to F₉. -/
theorem exists_threeNine_divisorParameter_of_henselTranslate
    (G P : Grp (Over Sₕ)) [IsProper G.X.hom] (u : G.X ⟶ P.X)
    [IsClosedImmersion u.left] (A : AbelianVariety K)
    (i : Grp.mk A.toOver ⟶ (Over.pullback ηₕ).mapGrp.obj G)
    [IsClosedImmersion i.hom.hom.left] (hDim : 0 < A.dim)
    {H : Over S} [IsProper H.hom] (β : (Over.pullback b).obj H ⟶ P.X)
    [IsClosedImmersion β.left]
    (y : 𝟙_ (Over (Spec (.of K))) ⟶ (Over.pullback ηₕ).obj ((Over.pullback b).obj H))
    (hGen :
      let a : 𝟙_ (Over (Spec (.of K))) ⟶ ((Over.pullback ηₕ).mapGrp.obj P).X :=
        y ≫ (Over.pullback ηₕ).map β
      Set.range ((i.hom.hom ≫ (Over.pullback ηₕ).map u) ≫ (leftTranslation a).hom).left ⊆
        Set.range ((Over.pullback ηₕ).map β).left) :
    ∃ (B : AbelianVariety TernaryNine)
      (w : B.toOver ⟶ (Over.pullback densityThreeNineBase).obj H),
      0 < B.dim ∧ IsClosedImmersion w.left := by
  exact exists_closedParameter_of_genericTranslate_of_pullback
    (L := TernaryNine) b densityThreeNineBase modularHenselResidueExtension_comp
    G P u A i hDim β y hGen

#print axioms modularHenselResidueExtension_comp
#print axioms exists_threeNine_divisorParameter_of_henselTranslate

end
end GonalityDensity
