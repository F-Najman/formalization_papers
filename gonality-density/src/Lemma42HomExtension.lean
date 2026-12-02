import Lemma42HomExtensionLocal
import Lemma42HomExtensionDescent
import Lemma42HomExtensionDifference
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-! # Extending homomorphisms between abelian schemes over a trait -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace Lemma42

noncomputable section

universe u

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "b" => (Spec.algebraMap R K)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- A map from the generic fibre to a proper target extends on an open that
meets both fibres of an integral normal flat proper source over a trait. -/
theorem exists_open_extension_of_genericMap {A J : Over (Spec (.of R))}
    [IsIntegral A.left] [IsLocallyNoetherian A.left] [IsNormalScheme A.left]
    [IsProper A.hom] [Flat A.hom] [IsProper J.hom]
    (i : (Over.pullback b).obj A ⟶ (Over.pullback b).obj J) :
    ∃ (U : Over (Spec (.of R))) (j : U ⟶ A) (m : U ⟶ J),
      IsOpenImmersion j.left ∧ Surjective U.hom ∧
      (Over.pullback b).map m = (Over.pullback b).map j ≫ i := by
  let X := A.left
  let y := genericPoint X
  let e := X.fromSpecStalk y
  let jA := genericFiberι R K A.hom
  let jJ := genericFiberι R K J.hom
  let F := Over.pullback b
  have hAo : IsOpenImmersion jA := isOpenImmersion_genericFiberι R K A.hom
  have hJo : IsOpenImmersion jJ := isOpenImmersion_genericFiberι R K J.hom
  have hGen : A.hom y = genericPoint (Spec (.of R)) := A.hom.genericPoint_eq_of_flat
  have hmem : y ∈ Set.range jA := by rw [range_genericFiberι]; exact hGen
  have hrange : Set.range e ⊆ Set.range jA := by
    rintro _ ⟨s, rfl⟩
    change X.fromSpecStalk y s ∈ _
    rw [show s = IsLocalRing.closedPoint (X.presheaf.stalk y) from Subsingleton.elim _ _,
      Scheme.fromSpecStalk_closedPoint]
    exact hmem
  let xK := IsOpenImmersion.lift jA e hrange
  have hxK : xK ≫ jA = e := IsOpenImmersion.lift_fac _ _ _
  let φ := xK ≫ i.left ≫ jJ
  have hi : i.left ≫ (genericFiber R K J.hom).hom = (genericFiber R K A.hom).hom := Over.w i
  have hφ : φ ≫ J.hom = e ≫ A.hom := by
    change (xK ≫ i.left ≫ jJ) ≫ J.hom = _
    rw [Category.assoc, Category.assoc, genericFiberι_toBase, ← Category.assoc i.left,
      hi, ← genericFiberι_toBase, ← Category.assoc, hxK]
  obtain ⟨a, ⟨z, hz, hz₀⟩, ha, hφa⟩ :=
    exists_partialMap_meeting_specialFibre A.hom J.hom φ hφ
  let U := Over.mk (a.domain.ι ≫ A.hom)
  let j : U ⟶ A := Over.homMk a.domain.ι rfl
  let m : U ⟶ J := Over.homMk a.hom ha
  have hj : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion a.domain.ι)
  have hy : y ∈ a.domain := (genericPoint_specializes z).mem_open a.domain.isOpen hz
  have hSur : Surjective U.hom := by
    constructor
    intro t
    obtain ht | ht := IsLocalRing.Ring.KrullDimLE.eq_bot_or_eq_top t
    · refine ⟨⟨y, hy⟩, ?_⟩
      change A.hom y = t
      rw [hGen, genericPoint_eq_bot_of_affine, ht]
    · exact ⟨⟨z, hz⟩, hz₀.trans ht.symm⟩
  let eU := a.domain.fromSpecStalkOfMem y hy
  have heU : eU ≫ j.left = e := a.domain.fromSpecStalkOfMem_ι y hy
  let jU := genericFiberι R K U.hom
  let P := Over.isPullback_pullback_map_left b j
  let v := P.lift xK eU (hxK.trans heU.symm)
  have hv₁ : v ≫ (F.map j).left = xK := P.lift_fst _ _ _
  have hv₂ : v ≫ jU = eU := P.lift_snd _ _ _
  have hUo : IsOpenImmersion jU := isOpenImmersion_genericFiberι R K U.hom
  have hVo : IsOpenImmersion (jU ≫ j.left) := inferInstance
  have hVD : IsDominant (v ≫ (jU ≫ j.left)) := by
    rw [← Category.assoc, hv₂, heU]
    exact inferInstanceAs (IsDominant (X.fromSpecStalk (genericPoint X)))
  have hv : IsDominant v := IsDominant.of_comp_of_isOpenImmersion v (jU ≫ j.left)
  have hNonempty : Nonempty (F.obj U).left := ⟨v (IsLocalRing.closedPoint X.functionField)⟩
  have hIntU : IsIntegral (F.obj U).left := isIntegral_of_isOpenImmersion (jU ≫ j.left)
  have hSep : IsSeparated (F.obj J).hom := inferInstanceAs (IsSeparated (pullback.snd J.hom b))
  have hmη : (F.map m).left ≫ jJ = jU ≫ m.left := (Over.isPullback_pullback_map_left b m).w
  have hComp : (F.map m) = (F.map j) ≫ i := by
    apply Over.OverMorphism.ext
    apply ext_of_isDominant_of_isSeparated (F.obj J).hom
      ((Over.w (F.map m)).trans (Over.w ((F.map j) ≫ i)).symm) v
    apply (cancel_mono jJ).mp
    rw [Category.assoc, hmη, ← Category.assoc v jU, hv₂, Over.comp_left,
      ← Category.assoc v, hv₁, Category.assoc]
    exact hφa
  exact ⟨U, j, m, hj, hSur, hComp⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- A homomorphism of the generic fibres of two abelian schemes over a DVR
extends uniquely as a homomorphism of the given abelian schemes. -/
theorem existsUnique_extend_abelianScheme_hom (A J : AbelianScheme (Spec (.of R)))
    (i : (Over.pullback b).mapGrp.obj (Grp.mk A.toOver) ⟶
      (Over.pullback b).mapGrp.obj (Grp.mk J.toOver)) :
    ∃! n : Grp.mk A.toOver ⟶ Grp.mk J.toOver, (Over.pullback b).mapGrp.map n = i := by
  have hnoeth : IsLocallyNoetherian A.toOver.left := LocallyOfFiniteType.isLocallyNoetherian A.toOver.hom
  have hreg : IsRegular A.toOver.left := IsRegular.of_smooth A.toOver.hom
  have hNorm : IsNormalScheme A.toOver.left := IsRegular.isNormal
  have hInt : IsIntegral A.toOver.left :=
    GeometricallyIntegral.isIntegral_of_isLocallyNoetherian A.toOver.hom
  obtain ⟨U, j, m, hj, hSur, hη⟩ := exists_open_extension_of_genericMap i.hom.hom
  let d := TauCeti.GrpObj.difference j
  let f := TauCeti.GrpObj.difference m
  have hSm : Smooth d.left := smooth_difference_of_openImmersion j
  have hSurj : Surjective d.left := surjective_difference_of_open_meeting_fibres (Grp.mk A.toOver) j
  let : GrpObj ((Over.pullback b).obj A.toOver) :=
    inferInstanceAs (GrpObj ((Over.pullback b).mapGrp.obj (Grp.mk A.toOver)).X)
  let : GrpObj ((Over.pullback b).obj J.toOver) :=
    inferInstanceAs (GrpObj ((Over.pullback b).mapGrp.obj (Grp.mk J.toOver)).X)
  have hηD : (Over.pullback b).map f = (Over.pullback b).map d ≫ i.hom.hom := by
    change (Over.pullback b).map (TauCeti.GrpObj.difference m) =
      (Over.pullback b).map (TauCeti.GrpObj.difference j) ≫ i.hom.hom
    rw [TauCeti.GrpObj.map_difference, TauCeti.GrpObj.map_difference, hη,
      TauCeti.GrpObj.difference_comp, Category.assoc]
  obtain ⟨n, hn, hun⟩ := existsUnique_extend_generic_hom_of_cover d f i.hom.hom hηD
  have hMon : IsMonHom n := isMonHom_of_isMonHom_generic (Grp.mk A.toOver) (Grp.mk J.toOver) n
    (hn ▸ (inferInstance : IsMonHom i.hom.hom))
  let N : Grp.mk A.toOver ⟶ Grp.mk J.toOver := Grp.ofHom n
  have hN : (Over.pullback b).mapGrp.map N = i := (Grp.forget _).map_injective hn
  refine ⟨N, hN, fun Q hQ ↦ ?_⟩
  apply (Grp.forget _).map_injective
  exact hun Q.hom.hom (congrArg (fun φ ↦ φ.hom.hom) hQ)

#print axioms exists_open_extension_of_genericMap
#print axioms existsUnique_extend_abelianScheme_hom

end
end Lemma42
