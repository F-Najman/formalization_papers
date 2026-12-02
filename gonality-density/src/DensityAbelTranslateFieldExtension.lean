import DensityPicardComponentCompatibility
import DensityPicardGroupBaseChange
import DensityAbelSpecialization
import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.CategoryTheory.Monoidal.Grp.Translation

/-!
# Base change of an effective Abel translate to a field extension
-/

open AlgebraicGeometry CategoryTheory Limits Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open scoped Obj

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section TranslationFunctor

variable {C D : Type*} [Category C] [Category D]
  [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

private theorem map_toUnit_eq_baseChanged (B : C) :
    F.map (toUnit B) = toUnit (F.obj B) ≫ Functor.LaxMonoidal.ε F := by
  let e := Functor.Monoidal.εIso F
  have h : F.map (toUnit B) ≫ e.inv = toUnit (F.obj B) := toUnit_unique _ _
  calc
    F.map (toUnit B) = (F.map (toUnit B) ≫ e.inv) ≫ e.hom := by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = toUnit (F.obj B) ≫ Functor.LaxMonoidal.ε F := congrArg (· ≫ e.hom) h

/-- A monoidal functor takes a translate by a global point to the translate by its base-changed
global point. -/
theorem map_comp_leftTranslation_hom {B : C} (P : Grp C)
    (b : B ⟶ P.X) (x : 𝟙_ C ⟶ P.X) :
    F.map (b ≫ (leftTranslation x).hom) =
      F.map b ≫ (leftTranslation (Functor.LaxMonoidal.ε F ≫ F.map x :
        𝟙_ D ⟶ (F.mapGrp.obj P).X)).hom := by
  rw [comp_leftTranslation_hom, Functor.map_mul, comp_leftTranslation_hom,
    Functor.map_comp, map_toUnit_eq_baseChanged F, Category.assoc]

private theorem isMonHom_inv_of_iso {X Y : C} [MonObj X] [MonObj Y]
    (e : X ≅ Y) [IsMonHom e.hom] : IsMonHom e.inv := by
  constructor
  · apply (cancel_mono e.hom).mp
    rw [Category.assoc, e.inv_hom_id, Category.comp_id, IsMonHom.one_hom e.hom]
  · apply (cancel_mono e.hom).mp
    rw [Category.assoc, e.inv_hom_id, Category.comp_id, Category.assoc, IsMonHom.mul_hom e.hom,
      ← Category.assoc, tensorHom_comp_tensorHom, e.inv_hom_id, id_tensorHom_id, Category.id_comp]

end TranslationFunctor

section AbelTranslate

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  [HasPicardScheme f] [HasPicardComponent f 0]
  [IsClosedImmersion (picardComponentι f 0).left]

local notation "S" => Spec (CommRingCat.of k)
local notation "S'" => Spec (CommRingCat.of K)
local notation "s" => Spec.algebraMap k K
local notation "f'" => pullback.fst s f
local notation "F" => Over.pullback s

variable [HasPicardComponent (pullback.fst (Spec.algebraMap k K) f) 0]

/-- A translate of a reduced abelian subgroup that lies in the closed Abel image over a field
factors through the actual relative degree-divisor scheme. After any field extension, this
specific scheme-theoretic factorization gives the corresponding translated effective family.
The subgroup immersion, its dimension, and the translating divisor all base change. -/
theorem exists_baseChanged_effectiveAbelTranslate
    {d : ℕ} {H : Over S}
    (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)
    [IsClosedImmersion (effectiveDivisorAbelMorphism f r).left]
    (A : AbelianVariety k) (i : Grp.mk A.toOver ⟶ Grp.mk (picardComponent f 0))
    (y : 𝟙_ (Over S) ⟶ H) [IsClosedImmersion i.hom.hom.left]
    (hRange : Set.range ((i.hom.hom ≫ picardComponentι f 0) ≫
      (leftTranslation (y ≫ effectiveDivisorAbelMorphism f r)).hom).left ⊆
      Set.range (effectiveDivisorAbelMorphism f r).left) :
    let β := effectiveDivisorAbelMorphism f r
    let β' := effectiveDivisorAbelMorphism f' (relativeDivisorBaseChangeRepresentableBy f s r)
    ∃ (i' : Grp.mk (A.baseChange K).toOver ⟶ Grp.mk (picardComponent f' 0))
      (v : A.toOver ⟶ H),
      let y' : 𝟙_ (Over S') ⟶ (F).obj H := Functor.LaxMonoidal.ε F ≫ (F).map y
      IsClosedImmersion i'.hom.hom.left ∧
      (A.baseChange K).dim = A.dim ∧
      i'.hom.hom ≫ (picardDegreeComponentBaseChangeIso f s 0).hom = (F).map i.hom.hom ∧
      v ≫ β = (i.hom.hom ≫ picardComponentι f 0) ≫ (leftTranslation (y ≫ β)).hom ∧
      (F).map v ≫ β' =
        (i'.hom.hom ≫ picardComponentι f' 0) ≫ (leftTranslation (y' ≫ β')).hom := by
  let β := effectiveDivisorAbelMorphism f r
  let β' := effectiveDivisorAbelMorphism f' (relativeDivisorBaseChangeRepresentableBy f s r)
  let α := (i.hom.hom ≫ picardComponentι f 0) ≫ (leftTranslation (y ≫ β)).hom
  have hRed : IsReduced A.toOver.left := by
    have : IsIntegral A.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton A.toOver.hom
    infer_instance
  obtain ⟨w, hw, _⟩ := existsUnique_lift_closedImmersion_of_range_subset α.left β.left hRange
  let v : A.toOver ⟶ H := Over.homMk w (by rw [← Over.w β, ← Category.assoc, hw, Over.w α])
  have hv : v ≫ β = α := Over.OverMorphism.ext hw
  let P := Grp.mk (picardScheme f)
  let J := Grp.mk (picardComponent f 0)
  let E := picardSchemeBaseChangeIso f s
  let e := picardDegreeComponentBaseChangeIso f s 0
  have hE : IsMonHom (M := ((F).mapGrp.obj P).X) E.inv :=
    isMonHom_picardSchemeBaseChangeIso_inv f s
  have hMono : IsMonHom (N := ((F).mapGrp.obj J).X) e.hom :=
    isMonHom_picardDegreeComponentBaseChangeIso_hom_zero f s
  have hMono' : IsMonHom (M := ((F).mapGrp.obj J).X) e.inv := isMonHom_inv_of_iso e
  let i' : Grp.mk (A.baseChange K).toOver ⟶ Grp.mk (picardComponent f' 0) :=
    (F).mapGrp.map i ≫ Grp.ofHom e.inv
  have hi' : i'.hom.hom = (F).map i.hom.hom ≫ e.inv := rfl
  have hCls : IsClosedImmersion ((F).map i.hom.hom).left :=
    MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left s i.hom.hom).flip inferInstance
  have hCls' : IsClosedImmersion i'.hom.hom.left := by
    rw [hi', Over.comp_left]
    infer_instance
  have hiCompat : i'.hom.hom ≫ e.hom = (F).map i.hom.hom := by
    rw [hi', Category.assoc, e.inv_hom_id, Category.comp_id]
  have hDim : (A.baseChange K).dim = A.dim := by
    rw [AbelianVariety.baseChange_dim, AbelianVariety.dim]
    exact topologicalKrullDim_eq_of_isPullback_Spec_map_of_field
      (IsPullback.of_hasPullback A.toOver.hom s)
  refine ⟨i', v, hCls', hDim, hiCompat, hv, ?_⟩
  let y' : 𝟙_ (Over S') ⟶ (F).obj H := Functor.LaxMonoidal.ε F ≫ (F).map y
  have hβ : β' ≫ E.hom = (F).map β := effectiveDivisorAbelMorphism_baseChange f s r
  have hβ' : (F).map β ≫ E.inv = β' := by rw [← hβ, Category.assoc, E.hom_inv_id, Category.comp_id]
  have hι : e.inv ≫ picardComponentι f' 0 = (F).map (picardComponentι f 0) ≫ E.inv :=
    picardDegreeComponentBaseChangeIso_inv_comp_ι f s 0
  have hy' : (Functor.LaxMonoidal.ε F ≫ (F).map (y ≫ β)) ≫ E.inv = y' ≫ β' := by
    rw [Functor.map_comp, Category.assoc, Category.assoc, hβ']
    exact (Category.assoc _ _ _).symm
  have hiJ : (F).map (i.hom.hom ≫ picardComponentι f 0) ≫ E.inv =
      i'.hom.hom ≫ picardComponentι f' 0 := by
    rw [Functor.map_comp, Category.assoc, ← hι, ← Category.assoc, ← hi']
  have ha : (F).map α ≫ E.inv =
      (i'.hom.hom ≫ picardComponentι f' 0) ≫ (leftTranslation (y' ≫ β')).hom := by
    change (F).map ((i.hom.hom ≫ picardComponentι f 0) ≫ (leftTranslation (y ≫ β)).hom) ≫ E.inv = _
    rw [map_comp_leftTranslation_hom F P _, Category.assoc, leftTranslation_hom_comp E.inv, hy',
      ← Category.assoc, hiJ]
  calc
    (F).map v ≫ β' = (F).map (v ≫ β) ≫ E.inv := by
      rw [Functor.map_comp, Category.assoc, hβ']
    _ = _ := hv ▸ ha

#print axioms map_comp_leftTranslation_hom
#print axioms exists_baseChanged_effectiveAbelTranslate

end AbelTranslate

end
end GonalityDensity
