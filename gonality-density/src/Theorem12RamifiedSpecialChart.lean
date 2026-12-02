import Theorem12ArithmeticFullPrincipal
import Theorem12ArithmeticFullDVRBaseChange

/-! The special full-level chart after a finite extension of the arithmetic DVR. -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open IgusaPrincipalMass

namespace TheoremTwelve.ArithmeticFull
noncomputable section

variable (R S : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S]

local instance ramifiedResidueAlgebra : Algebra R (residueConstants S) :=
  Algebra.compHom (residueConstants S) (algebraMap R S)

local instance ramifiedResidueTower : IsScalarTower R S (residueConstants S) :=
  .of_algebraMap_eq fun _ ↦ rfl

variable (N : ℕ) [NeZero N] (hu : IsUnit (N : R)) (h4 : 4 ≤ N)

local notation "κS" => residueConstants S
local notation "f" => EllObj.structureMap (arithmeticFamily R N hu h4)

variable (x : (arithmeticFamily R N hu h4).base)

local notation "a" => totalStructure f x
local notation "t" => Spec.algebraMap R κS

include hu in
omit [IsDomain R] [IsDiscreteValuationRing R] [NeZero N] in
theorem ramifiedResidueLevel_ne_zero : (N : κS) ≠ 0 :=
  (show IsUnit (N : κS) by simpa only [map_natCast] using hu.map (algebraMap R κS)).ne_zero

private abbrev h3 : 3 ≤ N := (by decide : 3 ≤ 4).trans h4

/-- The chosen arithmetic component after scalar extension to the new DVR. -/
abbrev ramifiedComponentStructure := (genericFiber R S a).hom

local notation "aS" => ramifiedComponentStructure R S N hu h4 x

private abbrev specialFullIso :=
  fieldIso N (affineLevel_nonzero N hu) t (ramifiedResidueLevel_ne_zero R S N hu) (h3 N h4)

/-- The special fibre of the base-changed arithmetic component includes into the actual
full-level scheme over the extended residue field. -/
def ramifiedSpecialInclusion :
    pullback aS (Spec.algebraMap S κS) ⟶ fullLevelScheme κS N :=
  (genericFiberTowerIso R S κS a).hom ≫
    changedComponentInclusion f t x ≫ (specialFullIso R S N hu h4).hom

instance ramifiedSpecialInclusion_open : IsOpenImmersion (ramifiedSpecialInclusion R S N hu h4 x) := by
  unfold ramifiedSpecialInclusion
  infer_instance

instance ramifiedSpecialInclusion_closed : IsClosedImmersion (ramifiedSpecialInclusion R S N hu h4 x) := by
  unfold ramifiedSpecialInclusion
  infer_instance

theorem ramifiedSpecialInclusion_over :
    ramifiedSpecialInclusion R S N hu h4 x ≫
      (fullLevelSchemeOver κS N (ramifiedResidueLevel_ne_zero R S N hu) (h3 N h4)).hom =
      pullback.snd aS (Spec.algebraMap S κS) := by
  let e := genericFiberTowerIso R S κS a
  let i := changedComponentInclusion f t x
  let j := specialFullIso R S N hu h4
  let m : fullLevelScheme κS N ⟶ Spec (.of κS) :=
    (fullLevelSchemeOver κS N (ramifiedResidueLevel_ne_zero R S N hu) (h3 N h4)).hom
  have hj : j.hom ≫ m = pullback.snd f t := fieldIso_over N (affineLevel_nonzero N hu) t _ _
  have hi : i ≫ pullback.snd f t = pullback.snd a t := changedComponentInclusion_over f t x
  change (e.hom ≫ i ≫ j.hom) ≫ m = pullback.snd aS (Spec.algebraMap S κS)
  rw [Category.assoc, Category.assoc, hj, hi]
  exact genericFiberTowerIso_hom_hom R S κS a

/-- A section of the original arithmetic component supplies a point after the iterated
ramified base change and special reduction. -/
theorem ramifiedSpecial_nonempty_of_section (s : Spec (.of R) ⟶ totalComponent f x)
    (hs : s ≫ a = 𝟙 _) :
    Nonempty (↑(pullback aS (Spec.algebraMap S κS) : Scheme) : Type) := by
  let g : Spec (.of κS) ⟶ pullback a t :=
    pullback.lift (t ≫ s) (𝟙 _) (by simp [hs])
  exact ⟨(genericFiberTowerIso R S κS a).inv (g default)⟩

#print axioms ramifiedSpecialInclusion_open
#print axioms ramifiedSpecialInclusion_closed
#print axioms ramifiedSpecialInclusion_over
#print axioms ramifiedSpecial_nonempty_of_section

end
end TheoremTwelve.ArithmeticFull
