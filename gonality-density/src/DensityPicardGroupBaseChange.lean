import DensityPicardDegreeZeroGroupBaseChange
import DensityAbelSpecialization

/-! # The group structure of the full Picard scheme under base change -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open scoped Obj

namespace GonalityDensity

noncomputable section

universe u

variable {X S U : Scheme.{u}} (f : X ⟶ S) (g : U ⟶ S) [HasPicardScheme f]

local notation "Fibre" => pullback.fst g f
private abbrev fullPicardGroup := Grp.mk (picardScheme f)
private abbrev fibrePicardGroup := (Over.pullback g).mapGrp.obj (fullPicardGroup f)

set_option backward.isDefEq.respectTransparency false in
/-- Representing a point of the base-changed Picard scheme agrees with first
projecting its class along the base-change adjunction. -/
theorem picardSchemeBaseChange_homEquiv_inv {T : Over U} (b : T ⟶ (fibrePicardGroup f g).X) :
    (relativePicardFppfSheafBaseChangeIso f g).hom.hom.app (op T)
      ((picardSchemeRepresentableBy Fibre).homEquiv (b ≫ (picardSchemeBaseChangeIso f g).inv)) =
        (picardSchemeRepresentableBy f).homEquiv (GroupScheme.baseChangePointMulEquiv g (fullPicardGroup f) T b) := by
  rw [picardSchemeRepresentableBy_homEquiv_comp_baseChangeIso_inv]
  let E := relativePicardFppfSheafBaseChangeIso f g
  let a := ((Over.mapPullbackAdj g).homEquiv T (picardScheme f)).symm b
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun m ↦ m.hom) E.inv_hom_id) (op T))
    ((picardSchemeRepresentableBy f).homEquiv a)
  exact h

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison to the Picard scheme of the fibre preserves the
group law on the full Picard scheme, in every degree. -/
theorem isMonHom_picardSchemeBaseChangeIso_inv :
    IsMonHom (M := (fibrePicardGroup f g).X) (picardSchemeBaseChangeIso f g).inv := by
  let P := (fibrePicardGroup f g).X
  let a := (picardSchemeBaseChangeIso f g).inv
  let E := relativePicardFppfSheafBaseChangeIso f g
  let r := picardSchemeRepresentableBy Fibre
  have hrepr {T : Over U} (ψ : T ⟶ P) :
      E.hom.hom.app (op T) (r.homEquiv (ψ ≫ a)) =
        (picardSchemeRepresentableBy f).homEquiv
          (GroupScheme.baseChangePointMulEquiv g (fullPicardGroup f) T ψ) :=
    picardSchemeBaseChange_homEquiv_inv f g ψ
  have h1 (T : Over U) : (1 : T ⟶ P) ≫ a = 1 := by
    apply r.homEquiv.injective
    apply (ConcreteCategory.bijective_of_isIso (E.hom.hom.app (op T))).1
    rw [hrepr, map_one, picardSchemeRepresentableBy_homEquiv_one,
      picardSchemeRepresentableBy_homEquiv_one, map_zero]
  have hmul {T : Over U} (x y : T ⟶ P) : (x * y) ≫ a = (x ≫ a) * (y ≫ a) := by
    apply r.homEquiv.injective
    apply (ConcreteCategory.bijective_of_isIso (E.hom.hom.app (op T))).1
    rw [hrepr, map_mul, picardSchemeRepresentableBy_homEquiv_mul,
      picardSchemeRepresentableBy_homEquiv_mul, map_add, hrepr, hrepr]
  constructor
  · simpa only [MonObj.one_eq_one] using h1 (𝟙_ (Over U))
  · have h := hmul (fst P P) (snd P P)
    rw [Hom.mul_def, lift_fst_snd, Category.id_comp, Hom.mul_def, ← lift_map, lift_fst_snd,
      Category.id_comp] at h
    exact h

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison of full Picard schemes also preserves
the group law in the direction from the fibre's Picard scheme to the pullback. -/
theorem isMonHom_picardSchemeBaseChangeIso_hom :
    IsMonHom (N := (fibrePicardGroup f g).X) (picardSchemeBaseChangeIso f g).hom := by
  let e := picardSchemeBaseChangeIso f g
  have h : IsMonHom (M := (fibrePicardGroup f g).X) e.inv := isMonHom_picardSchemeBaseChangeIso_inv f g
  constructor
  · apply (cancel_mono e.inv).mp
    rw [Category.assoc, e.hom_inv_id, Category.comp_id, IsMonHom.one_hom]
  · apply (cancel_mono e.inv).mp
    change (μ[picardScheme Fibre] ≫ e.hom) ≫ e.inv =
      ((e.hom ⊗ₘ e.hom) ≫ μ[(fibrePicardGroup f g).X]) ≫ e.inv
    rw [Category.assoc, e.hom_inv_id, Category.comp_id, Category.assoc, h.mul_hom]
    have ht : (e.hom ⊗ₘ e.hom) ≫ (e.inv ⊗ₘ e.inv) = 𝟙 _ := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, e.hom_inv_id, id_tensorHom_id]
    rw [← Category.assoc, ht, Category.id_comp]

#print axioms picardSchemeBaseChange_homEquiv_inv
#print axioms isMonHom_picardSchemeBaseChangeIso_inv
#print axioms isMonHom_picardSchemeBaseChangeIso_hom

end
end GonalityDensity
