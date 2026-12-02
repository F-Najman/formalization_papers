import Paper63Standalone34RationalOpen
import Theorem13bCompactInvariantArithmetic
import Theorem13bCriterionDimension

/-! # The rational generic curve and transport of its scalar diamond -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open SectionFive.GoodPrime Theorem13
open scoped MatrixGroups

namespace Paper63Standalone34

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
  (hg : ¬ p ∣ N) (hl : 4 ≤ N)

local notation "R" => DVR p
local notation "η" => Spec.algebraMap R ℚ
local notation "f" => arithmeticXGStructure N p G hg hl
local notation "C" => pullback η f
local notation "c" => pullback.fst η f
local notation "S" => Spec (CommRingCat.of ℚ)
local notation "i" => rationalCoarseToGeneric N p G hg hl

/-- The good-prime generic fibre is a regular proper rational curve. -/
theorem rationalGenericCurveProperties (hd : G.map Matrix.GeneralLinearGroup.det = ⊤) :
    let X : Scheme := C
    let _ : X.Over S := ⟨c⟩
    X.IsCurveOver ℚ ∧ IsRegular X := by
  let X := C
  let _ : X.Over S := ⟨c⟩
  have hProper : IsProper f := arithmeticXG_proper N p G hg hl
  have hIntegral : GeometricallyIntegral c :=
    arithmeticXG_generic_geometricallyIntegral N p G hg hl hd
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton c
  have : IsProper (X ↘ S) := inferInstanceAs (IsProper c)
  have hs : Smooth (pullback.snd f (Spec.algebraMap R (ResidueField R))) :=
    arithmeticXG_special_smooth N p G hg hl
  have hrel : SmoothOfRelativeDimension 1 f :=
    arithmeticXG_smoothOfRelativeDimension_of_closed_smooth N p G hg hl hd
  have : SmoothOfRelativeDimension 1 (X ↘ S) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback η f).flip hrel
  have : Smooth (X ↘ S) := SmoothOfRelativeDimension.smooth 1 _
  exact ⟨Scheme.IsCurveOver.of_smooth ℚ X, IsRegular.of_smooth (X ↘ S)⟩

/-- Transport along a comparison preserving the rational modular open keeps the diamond
over ℚ and gives the prescribed scalar on that open. -/
theorem rationalDiamond_transport {X : Scheme} (r : X ⟶ S)
    (j : rationalCoarseOpen N G hl ⟶ X) (e : X ≅ C)
    (he : e.hom ≫ c = r) (hj : j ≫ e.hom = i) :
    (e ≪≫ rationalDiamond N p G hg hl ≪≫ e.symm).hom ≫ r = r ∧
      j ≫ (e ≪≫ rationalDiamond N p G hg hl ≪≫ e.symm).hom =
        (coarseDiamond (hnQ N) (h3 N hl) G (u N p hg)).hom ≫ j := by
  have hInv : e.inv ≫ r = c := by rw [← he, Iso.inv_hom_id_assoc]
  constructor
  · simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hInv, rationalDiamond_over, he]
  · let δ := (coarseDiamond (hnQ N) (h3 N hl) G (u N p hg)).hom
    let d := rationalDiamond N p G hg hl
    change j ≫ (e ≪≫ d ≪≫ e.symm).hom = δ ≫ j
    calc
      _ = i ≫ d.hom ≫ e.inv := by
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hj]
      _ = (δ ≫ i) ≫ e.inv := by
        rw [← Category.assoc, rationalDiamond_on_coarse]
      _ = _ := by
        simp only [← hj, Category.assoc, Iso.hom_inv_id, Category.comp_id]

#print axioms rationalGenericCurveProperties
#print axioms rationalDiamond_transport

end
end Paper63Standalone34
