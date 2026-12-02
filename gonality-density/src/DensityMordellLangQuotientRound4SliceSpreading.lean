import DensityMordellLangQuotientRound4TranslationBaseChange
import TauCeti.AlgebraicGeometry.Morphisms.RamificationLocus
import TauCeti.CategoryTheory.Monoidal.Cartesian.Basic
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Étaleness of the action from its unit section
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] [CharZero k]

local notation "B" => Spec (CommRingCat.of k)

/-- The section of the projection from the subgroup times the slice,
given by the identity of the subgroup. -/
def cosetSliceUnit {C T : Over B} [GrpObj C] : T ⟶ C ⊗ T := lift (1 : T ⟶ C) (𝟙 T)

private def EtaleNear {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f)

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over a characteristic-zero field, étaleness of the action along the
unit section implies étaleness everywhere. At a closed point one passes to
its finite étale residue field extension and translates the lifted point. -/
theorem etale_cosetSliceAction_of_etale_at_unitSection {J C : AbelianVariety k} {T : Over B}
    (i : C.toOver ⟶ J.toOver) [IsMonHom i] (t : T ⟶ J.toOver) [LocallyOfFiniteType T.hom]
    (h : ∀ y : T.left, ∃ U : (C.toOver ⊗ T).left.Opens,
      (cosetSliceUnit (C := C.toOver) (T := T)).left y ∈ U ∧
        Etale (U.ι ≫ (cosetSliceAction i t).left)) :
    Etale (cosetSliceAction i t).left := by
  let H := C.toOver
  let G := J.toOver
  let K := H ⊗ T
  let a := cosetSliceAction i t
  let e := cosetSliceUnit (C := H) (T := T)
  have hfK : LocallyOfFiniteType K.hom := by
    change LocallyOfFiniteType (pullback.fst H.hom T.hom ≫ H.hom)
    infer_instance
  have : JacobsonSpace K.left := LocallyOfFiniteType.jacobsonSpace K.hom
  have : LocallyOfFiniteType (a.left ≫ G.hom) := a.w ▸ hfK
  have : LocallyOfFiniteType a.left := locallyOfFiniteType_of_comp a.left G.hom
  have : LocallyOfFinitePresentation a.left := inferInstance
  change Etale a.left
  rw [← a.left.nonEtaleLocus_eq_empty_iff]
  by_contra hne
  obtain ⟨x, hBad, hClosed⟩ := nonempty_inter_closedPoints
    (Set.ne_empty_iff_nonempty.mp hne) a.left.isClosed_nonEtaleLocus.isLocallyClosed
  apply hBad
  change EtaleNear a.left x
  let R := Spec (K.left.residueField x)
  let κ : R ⟶ K.left := K.left.fromSpecResidueField x
  let p : R ⟶ B := κ ≫ K.hom
  have : Etale p := etale_fromSpecResidueField_comp_of_isClosed K.hom x hClosed
  let F := Over.pullback p
  let H' := F.obj H
  let G' := F.obj G
  let T' := F.obj T
  let K' := F.obj K
  let : GrpObj H' := Functor.grpObjObj
  let : GrpObj G' := Functor.grpObjObj
  let a' := F.map a
  let a₁ := cosetSliceAction (F.map i) (F.map t)
  let cmp := CartesianMonoidalCategory.prodComparison F H T
  let πK := pullback.fst K.hom p
  let πG := pullback.fst G.hom p
  let πT := pullback.fst T.hom p
  have : Etale πK := inferInstanceAs (Etale (pullback.fst K.hom p))
  have : Etale πG := inferInstanceAs (Etale (pullback.fst G.hom p))
  have hpb := Over.isPullback_pullback_map_left p a
  have : LocallyOfFinitePresentation a'.left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hpb.flip inferInstance
  have : IsIso cmp := inferInstanceAs (IsIso (CartesianMonoidalCategory.prodComparison F H T))
  have : IsIso cmp.left := by change IsIso ((Over.forget R).map cmp); infer_instance
  have hCmp : cmp ≫ a₁ = a' := prodComparison_comp_cosetSliceAction F i t
  have hCmpLeft : cmp.left ≫ a₁.left = a'.left := congrArg Over.Hom.left hCmp
  have : LocallyOfFinitePresentation a₁.left :=
    (MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation cmp.left _).mp
      (hCmpLeft.symm ▸ inferInstanceAs (LocallyOfFinitePresentation a'.left))
  let z : ↥R := default
  let E' := 𝟙_ (Over R)
  let u : E' ⟶ K' := Over.homMk (pullback.lift κ (𝟙 R) (Category.id_comp p).symm)
    (pullback.lift_snd _ _ _)
  let v := u ≫ F.map (snd H T) ≫ F.map e
  let c := u ≫ cmp ≫ fst H' T'
  let d := u ≫ F.map (snd H T)
  have hπu : πK (u.left z) = x := by
    change (u.left ≫ πK) z = x
    rw [show u.left ≫ πK = κ from pullback.lift_fst _ _ _]
    exact K.left.fromSpecResidueField_apply x z
  have hπv : πK (v.left z) = e.left ((snd H T).left x) := by
    have he : (F.map e).left ≫ πK = πT ≫ e.left := (Over.isPullback_pullback_map_left p e).w
    have hd : (F.map (snd H T)).left ≫ πT = πK ≫ (snd H T).left :=
      (Over.isPullback_pullback_map_left p (snd H T)).w
    have hv : v.left ≫ πK = (u.left ≫ πK) ≫ (snd H T).left ≫ e.left := by
      change (u.left ≫ (F.map (snd H T)).left ≫ (F.map e).left) ≫ πK = _
      rw [Category.assoc, Category.assoc, he, ← Category.assoc _ πT, hd]
      simp only [Category.assoc]
    have hp := congrArg (fun f : R ⟶ K.left ↦ f z) hv
    calc
      πK (v.left z) = e.left ((snd H T).left (πK (u.left z))) := by
        simpa only [Scheme.Hom.comp_apply] using! hp
      _ = e.left ((snd H T).left x) :=
        congrArg (fun y : K.left ↦ e.left ((snd H T).left y)) hπu
  have hLift : v ≫ cmp = lift (1 : E' ⟶ H') d := by
    have he : F.map e ≫ cmp = lift (1 : T' ⟶ H') (𝟙 T') := by
      change F.map (lift (1 : T ⟶ H) (𝟙 T)) ≫
        CartesianMonoidalCategory.prodComparison F H T = _
      rw [Functor.map_lift_prodComparison, F.map_one, F.map_id]
    rw [show v ≫ cmp = d ≫ F.map e ≫ cmp by simp only [v, d, Category.assoc], he]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, MonObj.comp_one, lift_fst]
    · rw [Category.assoc, lift_snd, Category.comp_id, lift_snd]
  let l := (leftTranslation c).hom ▷ T'
  let r := (leftTranslation (c ≫ F.map i)).hom
  have hL : (v ≫ cmp) ≫ l = u ≫ cmp := by
    rw [hLift]
    have hUnit : toUnit E' ≫ c = c := by
      rw [toUnit_unique (toUnit E') (𝟙 E'), Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · change (lift (1 : E' ⟶ H') d ≫ l) ≫ fst H' T' = c
      rw [Category.assoc, show l ≫ fst H' T' = fst H' T' ≫ (leftTranslation c).hom from whiskerRight_fst _ _,
        ← Category.assoc, lift_fst, comp_leftTranslation_hom, hUnit, _root_.mul_one]
    · change (lift (1 : E' ⟶ H') d ≫ l) ≫ snd H' T' = (u ≫ cmp) ≫ snd H' T'
      rw [Category.assoc, show l ≫ snd H' T' = snd H' T' from whiskerRight_snd _ _,
        lift_snd, Category.assoc]
      exact congrArg (u ≫ ·) (CartesianMonoidalCategory.prodComparison_snd F H T).symm
  have : IsMonHom (F.map i) := inferInstance
  have hLR : l.left ≫ a₁.left = a₁.left ≫ r.left :=
    congrArg Over.Hom.left (cosetSliceAction_translate (F.map i) (F.map t) c)
  have : IsIso l.left := by change IsIso ((Over.forget R).map l); infer_instance
  have : IsIso r.left := by change IsIso ((Over.forget R).map r); infer_instance
  have hNearBase (w : K'.left) : EtaleNear a.left (πK w) ↔ EtaleNear a'.left w :=
    Scheme.Hom.exists_etale_iff_of_etale_square a.left a'.left πK πG hpb.w.symm w
  have hNearCmp (w : K'.left) : EtaleNear a₁.left (cmp.left w) ↔ EtaleNear a'.left w :=
    Scheme.Hom.exists_etale_iff_of_etale_square a₁.left a'.left cmp.left (𝟙 G'.left)
      (by rw [Category.comp_id]; exact hCmpLeft) w
  have hAtV : EtaleNear a'.left (v.left z) := (hNearBase _).mp (hπv.symm ▸ h ((snd H T).left x))
  have hAtV₁ := (hNearCmp _).mpr hAtV
  have hAtU₁ := (Scheme.Hom.exists_etale_iff_of_etale_square a₁.left a₁.left l.left r.left hLR
    (cmp.left (v.left z))).mpr hAtV₁
  have hPoint : l.left (cmp.left (v.left z)) = cmp.left (u.left z) :=
    congrArg (fun f : E' ⟶ H' ⊗ T' ↦ f.left z) hL
  have hAtU : EtaleNear a'.left (u.left z) := (hNearCmp _).mp (hPoint ▸ hAtU₁)
  exact hπu ▸ (hNearBase _).mpr hAtU

#print axioms etale_cosetSliceAction_of_etale_at_unitSection

end
end GonalityDensity
