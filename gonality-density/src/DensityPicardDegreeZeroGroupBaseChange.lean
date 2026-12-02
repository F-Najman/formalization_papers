import DensityPicardDegreeZeroBaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Monoid

/-!
# Group-law compatibility of the degree-zero Picard fibre comparison

The additive comparison of the relative Picard sheaves and the
base-change adjunction both preserve the group law.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open scoped Obj

namespace GonalityDensity

noncomputable section

universe u

section AdditiveRepresentation

variable {X S : Scheme.{u}} (f : X ⟶ S)
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  [HasPicardComponent f 0]

private abbrev picardDegreeZeroAddRepresentableBy :=
  (picardComponentRepresentableBy f 0).ofIso (relativePicardDegreeZeroFppfSheafIso f).symm

set_option backward.isDefEq.respectTransparency false in
private theorem picardDegreeZeroAddRepresentableBy_zero (T : Over S) :
    (picardDegreeZeroAddRepresentableBy f).homEquiv (1 : T ⟶ picardComponent f 0) = 0 := by
  let e := (relativePicardDegreeZeroFppfSheafIso f).app (op T)
  apply e.toEquiv.injective
  apply Subtype.ext
  change (e.hom ((picardDegreeZeroAddRepresentableBy f).homEquiv
      (1 : T ⟶ picardComponent f 0))).val = (e.hom 0).val
  change (e.hom (e.inv ((picardComponentRepresentableBy f 0).homEquiv
      (1 : T ⟶ picardComponent f 0)))).val = _
  rw [Iso.inv_hom_id_apply, picardComponentRepresentableBy_homEquiv_one_val]
  exact ((relativePicardDegreeZeroFppfSheafι f).hom.app (op T)).hom.map_zero.symm

set_option backward.isDefEq.respectTransparency false in
private theorem picardDegreeZeroAddRepresentableBy_add {T : Over S}
    (a b : T ⟶ picardComponent f 0) :
    (picardDegreeZeroAddRepresentableBy f).homEquiv (a * b) =
      (picardDegreeZeroAddRepresentableBy f).homEquiv a +
        (picardDegreeZeroAddRepresentableBy f).homEquiv b := by
  let e := (relativePicardDegreeZeroFppfSheafIso f).app (op T)
  apply e.toEquiv.injective
  apply Subtype.ext
  change (e.hom (e.inv ((picardComponentRepresentableBy f 0).homEquiv (a * b)))).val =
    (e.hom ((picardDegreeZeroAddRepresentableBy f).homEquiv a +
      (picardDegreeZeroAddRepresentableBy f).homEquiv b)).val
  rw [Iso.inv_hom_id_apply, picardComponentRepresentableBy_homEquiv_mul_val]
  change _ = (relativePicardDegreeZeroFppfSheafι f).hom.app (op T)
    ((picardDegreeZeroAddRepresentableBy f).homEquiv a +
      (picardDegreeZeroAddRepresentableBy f).homEquiv b)
  rw [map_add]
  exact congrArg₂ (· + ·)
    (relativePicardDegreeZeroFppfSheafι_hom_app_relativePicardDegreeZeroFppfSheafIso_inv_app
      f ((picardComponentRepresentableBy f 0).homEquiv a)).symm
    (relativePicardDegreeZeroFppfSheafι_hom_app_relativePicardDegreeZeroFppfSheafIso_inv_app
      f ((picardComponentRepresentableBy f 0).homEquiv b)).symm

end AdditiveRepresentation

section Comparison

variable {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  [HasPicardComponent f 0]

local notation "q" => pullback.fst g f

private abbrev picardZeroGroup := Grp.mk (picardComponent f 0)

private abbrev baseChangedPicardZeroGroup := (Over.pullback g).mapGrp.obj (picardZeroGroup f)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
private theorem picardDegreeZero_addBaseChange_repr {T : Over S'}
    (ψ : T ⟶ (Over.pullback g).obj (picardComponent f 0)) :
    (relativePicardDegreeZeroFppfSheafBaseChangeIso f g).hom.hom.app (op T)
      ((picardDegreeZeroAddRepresentableBy q).homEquiv
        (ψ ≫ (picardDegreeZeroComponentBaseChangeIso f g).inv)) =
      (picardDegreeZeroAddRepresentableBy f).homEquiv
        (((Over.mapPullbackAdj g).homEquiv T (picardComponent f 0)).symm ψ) := by
  let r := picardDegreeZeroAddRepresentableBy f
  let r' := relativePicardDegreeZeroFppfSheafBaseChangeRepresentableBy f g r
  let e := relativePicardDegreeZeroFppfSheafIso q
  let a := picardDegreeZeroComponentBaseChangeIso f g
  have h : (picardComponentRepresentableBy q 0).homEquiv (ψ ≫ a.inv) =
      (picardDegreeZeroComponentBaseChangeRepresentableBy f g).homEquiv ψ :=
    picardDegreeZeroComponentBaseChangeIso_inv_homEquiv f g ψ
  change (relativePicardDegreeZeroFppfSheafBaseChangeIso f g).hom.hom.app (op T)
    (e.inv.app (op T) ((picardComponentRepresentableBy q 0).homEquiv (ψ ≫ a.inv))) = _
  rw [h]
  change (relativePicardDegreeZeroFppfSheafBaseChangeIso f g).hom.hom.app (op T)
    (e.inv.app (op T) (e.hom.app (op T) (r'.homEquiv ψ))) = _
  rw [Iso.hom_inv_id_app_apply]
  exact relativePicardDegreeZeroFppfSheafBaseChangeRepresentableBy_homEquiv f g r ψ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1050000 in
/-- The canonical comparison from the base-changed Picard scheme to the
Picard scheme of the fibre preserves the group law. -/
theorem isMonHom_picardDegreeZeroComponentBaseChangeIso_inv :
    IsMonHom (M := (baseChangedPicardZeroGroup f g).X)
      (picardDegreeZeroComponentBaseChangeIso f g).inv := by
  let P := (baseChangedPicardZeroGroup f g).X
  let a := (picardDegreeZeroComponentBaseChangeIso f g).inv
  let E := relativePicardDegreeZeroFppfSheafBaseChangeIso f g
  let r := picardDegreeZeroAddRepresentableBy q
  have hrepr {T : Over S'} (ψ : T ⟶ P) :
      E.hom.hom.app (op T) (r.homEquiv (ψ ≫ a)) =
        (picardDegreeZeroAddRepresentableBy f).homEquiv
          (GroupScheme.baseChangePointMulEquiv g (picardZeroGroup f) T ψ) :=
    picardDegreeZero_addBaseChange_repr f g ψ
  have h1 (T : Over S') : (1 : T ⟶ P) ≫ a = 1 := by
    apply r.homEquiv.injective
    apply (ConcreteCategory.bijective_of_isIso (E.hom.hom.app (op T))).1
    rw [hrepr, map_one, picardDegreeZeroAddRepresentableBy_zero,
      picardDegreeZeroAddRepresentableBy_zero, map_zero]
  have hmul {T : Over S'} (x y : T ⟶ P) : (x * y) ≫ a = (x ≫ a) * (y ≫ a) := by
    apply r.homEquiv.injective
    apply (ConcreteCategory.bijective_of_isIso (E.hom.hom.app (op T))).1
    rw [hrepr, map_mul, picardDegreeZeroAddRepresentableBy_add,
      picardDegreeZeroAddRepresentableBy_add, map_add, hrepr, hrepr]
  constructor
  · simpa only [MonObj.one_eq_one] using h1 (𝟙_ (Over S'))
  · have h := hmul (fst P P) (snd P P)
    rw [Hom.mul_def, lift_fst_snd, Category.id_comp, Hom.mul_def, ← lift_map, lift_fst_snd,
      Category.id_comp] at h
    exact h

end Comparison

#print axioms isMonHom_picardDegreeZeroComponentBaseChangeIso_inv

end
end GonalityDensity
