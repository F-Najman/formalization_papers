import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.RelativeGroupLawGrpObj
import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-! # Comparison of NYLL relative group laws with Mathlib group objects -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MonObj NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace Lemma42NYLL

noncomputable section

universe u

private theorem isMonHom_iff_mul_points {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {A B : C} [GrpObj A] [GrpObj B] (f : A ⟶ B) :
    IsMonHom f ↔ ∀ (T : C) (a b : T ⟶ A), (a * b) ≫ f = (a ≫ f) * (b ≫ f) := by
  constructor
  · intro _ _ a b
    exact MonObj.mul_comp a b f
  · intro h
    constructor
    · have h₁ := h (𝟙_ C) (1 : 𝟙_ C ⟶ A) 1
      rw [_root_.one_mul] at h₁
      simpa only [MonObj.one_eq_one] using (mul_eq_left.mp h₁.symm)
    · have h₂ := h (A ⊗ A) (fst A A) (snd A A)
      simpa only [Hom.mul_def, lift_fst_snd, Category.id_comp, ← lift_map] using h₂

variable {R : Type u} [CommRing R] {A B : Scheme.{u}}
  {f : A ⟶ Spec (.of R)} {g : B ⟶ Spec (.of R)}

private theorem overPoint_comp (T : Over (Spec (.of R)))
    (a : T ⟶ Over.mk f) (i : Over.mk f ⟶ Over.mk g) :
    overHomEquivSchemeHomOver T g (a ≫ i) =
      NeronModelInfra.schemeHomOverComp (overHomEquivSchemeHomOver T f a)
        (overHomToSchemeHomOver i) := rfl

/-- A Mathlib group homomorphism preserves the induced NYLL relative group law. -/
theorem relativeIsHom_of_isMonHom [GrpObj (Over.mk f)] [GrpObj (Over.mk g)]
    (i : Over.mk f ⟶ Over.mk g) [IsMonHom i] :
    (relativeGroupLawOfGrpObj R f).IsHom (relativeGroupLawOfGrpObj R g)
      (overHomToSchemeHomOver i) := by
  intro T t a b
  let x := schemeHomOverToOverHom a
  let y := schemeHomOverToOverHom b
  have ha : overHomToSchemeHomOver x = a := overHomToSchemeHomOver_schemeHomOverToOverHom a
  have hb : overHomToSchemeHomOver y = b := overHomToSchemeHomOver_schemeHomOverToOverHom b
  rw [← ha, ← hb]
  simp only [relativeGroupLawOfGrpObj_mul, schemeHomOverToOverHom_overHomToSchemeHomOver]
  exact congrArg overHomToSchemeHomOver (MonObj.mul_comp x y i)

/-- A morphism preserving a NYLL relative group law is a homomorphism of
its represented Mathlib group objects. -/
theorem isMonHom_of_relativeIsHom (L : RelativeGroupLaw R f) (M : RelativeGroupLaw R g)
    (i : SchemeHomOver f g) (hi : L.IsHom M i) :
    let _ := L.grpObjOverMk
    let _ := M.grpObjOverMk
    IsMonHom (schemeHomOverToOverHom i) := by
  intro _ _
  apply (isMonHom_iff_mul_points (schemeHomOverToOverHom i)).mpr
  intro T a b
  apply (overHomEquivSchemeHomOver T g).injective
  rw [overPoint_comp, L.overHomEquivSchemeHomOver_mul, M.overHomEquivSchemeHomOver_mul,
    overPoint_comp, overPoint_comp, overHomToSchemeHomOver_schemeHomOverToOverHom]
  exact hi T.hom _ _

/-- Reconstructing the represented group object from its relative law recovers the
original group-object structure on the very same scheme. -/
theorem grpObjOverMk_relativeGroupLawOfGrpObj (G : GrpObj (Over.mk f)) :
    (@relativeGroupLawOfGrpObj R _ A f G).grpObjOverMk = G := by
  let _ := G
  apply GrpObj.ext
  apply MonObj.ext
  let T := Over.mk f ⊗ Over.mk f
  apply (overHomEquivSchemeHomOver T f).injective
  rw [RelativeGroupLaw.grpObjOverMk_mul_eq, relativeGroupLawOfGrpObj_mul]
  change overHomToSchemeHomOver
      (schemeHomOverToOverHom (overHomToSchemeHomOver (fst (Over.mk f) (Over.mk f))) *
        schemeHomOverToOverHom (overHomToSchemeHomOver (snd (Over.mk f) (Over.mk f)))) =
    overHomToSchemeHomOver μ[Over.mk f]
  rw [schemeHomOverToOverHom_overHomToSchemeHomOver,
    schemeHomOverToOverHom_overHomToSchemeHomOver, MonObj.mul_eq_mul]

#print axioms relativeIsHom_of_isMonHom
#print axioms isMonHom_of_relativeIsHom
#print axioms grpObjOverMk_relativeGroupLawOfGrpObj

end
end Lemma42NYLL
