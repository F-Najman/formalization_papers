import DensityMordellLangQuotientRound4ActionFibre
import DensityMordellLangQuotientRound4FibreEtaleScheme
import DensityMordellLangAbelianImage
import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-!
# Local étaleness of the transverse action graph
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)

private theorem field_stalk_Spec (z : ↥B) : IsField ((B).presheaf.stalk z) := by
  have h : z = genericPoint B := Subsingleton.elim _ _
  subst z
  exact Field.toIsField ((B).functionField)

set_option backward.isDefEq.respectTransparency false in
/-- Translation of an open in the ambient group by the smooth subgroup is flat. -/
theorem flat_cosetSliceAction_of_isOpenImmersion {J C : AbelianVariety k}
    {T : Over B} (i : C.toOver ⟶ J.toOver) [IsMonHom i] (t : T ⟶ J.toOver)
    [IsOpenImmersion t.left] : Flat (cosetSliceAction i t).left := by
  have ht : Flat (𝟙 C.toOver ⊗ₘ t).left := morphismProperty_tensorHom_left @Flat _ _
    (by change Flat (𝟙 C.toScheme); infer_instance) inferInstance
  have hs : IsIso (cosetActionShear i).hom.left := by
    change IsIso ((Over.forget B).map (cosetActionShear i).hom)
    infer_instance
  have hp : Flat (snd C.toOver J.toOver).left := by
    change Flat (pullback.snd C.toOver.hom J.toOver.hom)
    infer_instance
  rw [cosetSliceAction_eq_shear C.toOver J.toOver T i t, Over.comp_left, Over.comp_left]
  infer_instance

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- If coordinates on an open of the ambient group restrict étale onto the
subgroup, the action graph is étale near every rational point of its identity fibre. -/
theorem exists_etale_actionGraph_near_identity {J C : AbelianVariety k}
    {T V P : Over B} (i : C.toOver ⟶ J.toOver) [IsMonHom i] (t : T ⟶ J.toOver)
    [IsOpenImmersion t.left] (a : V ⟶ C.toOver) (b : V ⟶ T)
    (h : IsPullback a b i t) (g : T ⟶ P) [LocallyOfFiniteType P.hom]
    [Etale (b ≫ g).left] (v : 𝟙_ (Over B) ⟶ V) (z : ↥B) :
    let l := lift a⁻¹ b
    let F := lift (cosetSliceAction i t) (snd C.toOver T ≫ g)
    ∃ U : (C.toOver ⊗ T).left.Opens, l.left (v.left z) ∈ U ∧ Etale (U.ι ≫ F.left) := by
  let K := C.toOver ⊗ T
  let M := J.toOver ⊗ P
  let l := lift a⁻¹ b
  let F := lift (cosetSliceAction i t) (snd C.toOver T ≫ g)
  let p := fst J.toOver P
  let j : 𝟙_ (Over B) ⟶ J.toOver := η[J.toOver]
  let w := lift (toUnit P ≫ j) (𝟙 P)
  have hFP : F.left ≫ p.left = (cosetSliceAction i t).left := by
    exact congrArg Over.Hom.left (lift_fst _ _)
  have : Flat (F.left ≫ p.left) := hFP ▸ flat_cosetSliceAction_of_isOpenImmersion i t
  have hLa : LocallyOfFiniteType T.hom := by
    rw [← t.w]
    infer_instance
  have hK : LocallyOfFiniteType K.hom := by
    change LocallyOfFiniteType (pullback.fst C.toOver.hom T.hom ≫ C.toOver.hom)
    infer_instance
  have hM : LocallyOfFiniteType M.hom := by
    change LocallyOfFiniteType (pullback.fst J.toOver.hom P.hom ≫ J.toOver.hom)
    infer_instance
  have : IsLocallyNoetherian K.left := LocallyOfFiniteType.isLocallyNoetherian K.hom
  have : IsLocallyNoetherian M.left := LocallyOfFiniteType.isLocallyNoetherian M.hom
  have hFt : LocallyOfFiniteType (F.left ≫ M.hom) := F.w ▸ hK
  have : LocallyOfFiniteType F.left := locallyOfFiniteType_of_comp F.left M.hom
  have : LocallyOfFinitePresentation F.left := inferInstance
  have : IsClosedImmersion j.left := TauCeti.isClosedImmersion_section j
  have hSrc : IsPullback l.left V.hom (F.left ≫ p.left) j.left := by
    rw [hFP]
    exact (isPullback_cosetSliceAction_one i t a b h).map (Over.forget B)
  have hTgt : IsPullback w.left P.hom p.left j.left :=
    (isPullback_fst_point j P).map (Over.forget B)
  have hc : l ≫ F = (b ≫ g) ≫ w := by
    apply CartesianMonoidalCategory.hom_ext
    · have hs := (isPullback_cosetSliceAction_one i t a b h).w
      have hUnit : b ≫ g ≫ toUnit P = toUnit V := toUnit_unique _ _
      simpa only [l, F, w, Category.assoc, lift_fst, ← hUnit, j] using hs
    · simp [l, F, w]
  have : Etale (closedFibreMap F.left p.left j.left) :=
    etale_closedFibreMap_of_pullbackPresentations F.left p.left j.left hSrc hTgt (b ≫ g).left
      (congrArg Over.Hom.left hc) (b ≫ g).w.symm
  let x' := hSrc.isoPullback.hom (v.left z)
  have hx : pullback.fst (F.left ≫ p.left) j.left x' = l.left (v.left z) :=
    congrArg (fun f : V.left ⟶ K.left ↦ f (v.left z)) hSrc.isoPullback_hom_fst
  have hsec : (v ≫ l).left ≫ F.left ≫ (J.toOver ⊗ P).hom = 𝟙 B := by
    rw [F.w]
    exact (v ≫ l).w
  let localSeparable (x : K.left) : Prop :=
    letI := (F.left.stalkMap x).hom.toAlgebra
    letI : IsLocalHom (algebraMap (M.left.presheaf.stalk (F.left x)) (K.left.presheaf.stalk x)) :=
      inferInstanceAs (IsLocalHom (F.left.stalkMap x).hom)
    Algebra.IsSeparable (IsLocalRing.ResidueField (M.left.presheaf.stalk (F.left x)))
      (IsLocalRing.ResidueField (K.left.presheaf.stalk x))
  have hSepAt : localSeparable (l.left (v.left z)) :=
    isSeparable_stalkResidue_of_section F.left M.hom (v ≫ l).left hsec z
  have hSep : localSeparable (pullback.fst (F.left ≫ p.left) j.left x') := hx.symm ▸ hSepAt
  have h := exists_etale_of_etale_closedFibre F.left p.left j.left field_stalk_Spec x' hSep
  simpa only [hx] using h

#print axioms flat_cosetSliceAction_of_isOpenImmersion
#print axioms exists_etale_actionGraph_near_identity

end
end GonalityDensity
