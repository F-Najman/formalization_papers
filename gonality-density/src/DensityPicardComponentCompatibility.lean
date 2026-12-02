import DensityPicardDegreeZeroGroupBaseChange
import DensityPicardGroupBaseChange

/-! # Compatibility of degree component inclusions with arbitrary base change -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open scoped Obj

namespace GonalityDensity

noncomputable section

universe u

set_option maxHeartbeats 1500000

variable {X S U : Scheme.{u}} (f : X ⟶ S) (g : U ⟶ S)
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

local notation "Fibre" => pullback.fst g f

private abbrev degreeFunctor (n : ℤ) :=
  (relativePicardDegreeFppfSubfunctor f n).toFunctor

private def fullPicardClassBaseChangeEquiv (T : (Over U)ᵒᵖ) :
    (relativePicardFppfSheaf Fibre).obj.obj T ≃
      (relativePicardFppfSheaf f).obj.obj ((Over.map g).op.obj T) :=
  let E := relativePicardFppfSheafBaseChangeIso f g
  Equiv.ofBijective (E.hom.hom.app T) (ConcreteCategory.bijective_of_isIso _)

set_option backward.isDefEq.respectTransparency false in
private def picardDegreeBaseChangeEquiv (n : ℤ) (T : (Over U)ᵒᵖ) :
    (degreeFunctor Fibre n).obj T ≃ (degreeFunctor f n).obj ((Over.map g).op.obj T) :=
  (fullPicardClassBaseChangeEquiv f g T).subtypeEquiv fun σ ↦
    (relativePicardFppfSheafBaseChangeIso_hom_app_mem_relativePicardDegreeFppfSubfunctor_iff
      f g (d := n) σ).symm

set_option backward.isDefEq.respectTransparency false in
/-- The degree condition on a relative Picard class is preserved by the full Picard
base-change comparison. -/
def relativePicardDegreeComponentBaseChangeIso (n : ℤ) :
    degreeFunctor Fibre n ≅ (Over.map g).op ⋙ degreeFunctor f n :=
  NatIso.ofComponents (fun T ↦ (picardDegreeBaseChangeEquiv f g n T).toIso) fun φ ↦ by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    exact NatTrans.naturality_apply (relativePicardFppfSheafBaseChangeIso f g).hom.hom φ a.val

variable (n : ℤ) [HasPicardComponent f n]

/-- Any represented relative Picard degree component remains represented after base change. -/
def picardDegreeBaseChangeRepresentableBy :
    (degreeFunctor Fibre n).RepresentableBy ((Over.pullback g).obj (picardComponent f n)) :=
  ((Over.mapPullbackAdj g).representableByComp (picardComponentRepresentableBy f n)).ofIso
    (relativePicardDegreeComponentBaseChangeIso f g n).symm

omit [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] in
theorem hasPicardComponent_baseChange_degree : HasPicardComponent Fibre n :=
  (picardDegreeBaseChangeRepresentableBy f g n).isRepresentable

variable [HasPicardComponent (pullback.fst g f) n]

set_option backward.isDefEq.respectTransparency false in
/-- The represented comparison of a relative degree component with the component on
the base-changed curve. -/
def picardDegreeComponentBaseChangeIso :
    picardComponent Fibre n ≅ (Over.pullback g).obj (picardComponent f n) := by
  let r := picardComponentRepresentableBy Fibre n
  let s := picardDegreeBaseChangeRepresentableBy f g n
  let a := s.homEquiv.symm (r.homEquiv (𝟙 _))
  let b := r.homEquiv.symm (s.homEquiv (𝟙 _))
  refine ⟨a, b, ?_, ?_⟩
  · apply r.homEquiv.injective
    rw [r.homEquiv_comp, Equiv.apply_symm_apply, ← s.homEquiv_eq, Equiv.apply_symm_apply]
  · apply s.homEquiv.injective
    rw [s.homEquiv_comp, Equiv.apply_symm_apply, ← r.homEquiv_eq, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
omit [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] in
private theorem picardDegreeBaseChange_homEquiv_inv_val {T : Over U}
    (a : T ⟶ (Over.pullback g).obj (picardComponent f n)) :
    (relativePicardFppfSheafBaseChangeIso f g).hom.hom.app (op T)
      ((picardComponentRepresentableBy Fibre n).homEquiv
        (a ≫ (picardDegreeComponentBaseChangeIso f g n).inv)).val =
    ((picardComponentRepresentableBy f n).homEquiv
      (((Over.mapPullbackAdj g).homEquiv T (picardComponent f n)).symm a)).val := by
  let r := picardComponentRepresentableBy Fibre n
  let s := picardDegreeBaseChangeRepresentableBy f g n
  let E := picardDegreeBaseChangeEquiv f g n (op T)
  have h : r.homEquiv (a ≫ (picardDegreeComponentBaseChangeIso f g n).inv) = s.homEquiv a := by
    rw [picardDegreeComponentBaseChangeIso, r.homEquiv_comp, Equiv.apply_symm_apply, ← s.homEquiv_eq]
  rw [h]
  exact congrArg Subtype.val (E.apply_symm_apply _)

variable [HasPicardScheme f]

set_option maxHeartbeats 1250000 in
set_option backward.isDefEq.respectTransparency false in
omit [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] in
/-- The comparison of represented degree components respects their actual inclusions in
the full relative Picard scheme. -/
theorem picardDegreeComponentBaseChangeIso_inv_comp_ι :
    (picardDegreeComponentBaseChangeIso f g n).inv ≫ picardComponentι Fibre n =
      (Over.pullback g).map (picardComponentι f n) ≫ (picardSchemeBaseChangeIso f g).inv := by
  let J := (Over.pullback g).obj (picardComponent f n)
  let E := relativePicardFppfSheafBaseChangeIso f g
  apply (picardSchemeRepresentableBy Fibre).homEquiv.injective
  apply (ConcreteCategory.bijective_of_isIso (E.hom.hom.app (op J))).1
  rw [picardSchemeRepresentableBy_homEquiv_comp_picardComponentι]
  have h₁ := picardDegreeBaseChange_homEquiv_inv_val f g n (𝟙 J)
  rw [Category.id_comp] at h₁
  have h₂ := picardSchemeBaseChange_homEquiv_inv f g ((Over.pullback g).map (picardComponentι f n))
  rw [h₁]
  change _ = E.hom.hom.app (op J)
    ((picardSchemeRepresentableBy Fibre).homEquiv ((Over.pullback g).map (picardComponentι f n) ≫
      (picardSchemeBaseChangeIso f g).inv))
  rw [h₂]
  change _ = (picardSchemeRepresentableBy f).homEquiv
    (((Over.mapPullbackAdj g).homEquiv J (picardScheme f)).symm ((Over.pullback g).map (picardComponentι f n)))
  rw [← Category.id_comp ((Over.pullback g).map (picardComponentι f n)),
    Adjunction.homEquiv_naturality_right_symm,
    picardSchemeRepresentableBy_homEquiv_comp_picardComponentι]

set_option backward.isDefEq.respectTransparency false in
omit [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] in
/-- The full Picard comparison restricts to the comparison of degree components. -/
theorem picardDegreeComponentBaseChangeIso_hom_comp_ι :
    (picardDegreeComponentBaseChangeIso f g n).hom ≫
      (Over.pullback g).map (picardComponentι f n) =
    picardComponentι Fibre n ≫ (picardSchemeBaseChangeIso f g).hom := by
  let e := picardDegreeComponentBaseChangeIso f g n
  let E := picardSchemeBaseChangeIso f g
  let j := (Over.pullback g).map (picardComponentι f n)
  let k := picardComponentι (pullback.fst g f) n
  have h : e.inv ≫ k = j ≫ E.inv := picardDegreeComponentBaseChangeIso_inv_comp_ι f g n
  change e.hom ≫ j = k ≫ E.hom
  apply (cancel_mono E.inv).mp
  calc
    (e.hom ≫ j) ≫ E.inv = e.hom ≫ (e.inv ≫ k) := by rw [Category.assoc, h]
    _ = k := by rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
    _ = (k ≫ E.hom) ≫ E.inv := by rw [Category.assoc, E.hom_inv_id, Category.comp_id]

#print axioms relativePicardDegreeComponentBaseChangeIso
#print axioms hasPicardComponent_baseChange_degree
#print axioms picardDegreeComponentBaseChangeIso_inv_comp_ι
#print axioms picardDegreeComponentBaseChangeIso_hom_comp_ι

end

noncomputable section Neutral

variable {X S U : Scheme.{u}} (f : X ⟶ S) (g : U ⟶ S)
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  [HasPicardScheme f] [HasPicardComponent f 0]
  [HasPicardComponent (pullback.fst g f) 0]

local notation "J₀" => picardComponent f 0
local notation "Jg" => picardComponent (pullback.fst g f) 0

private abbrev pulledNeutral := (Over.pullback g).mapGrp.obj (Grp.mk (picardComponent f 0))

set_option backward.isDefEq.respectTransparency false in
private theorem isMonHom_of_mono_comp {A B P : Over U} [MonObj A] [MonObj B] [MonObj P]
    (i : A ⟶ B) (j : B ⟶ P) [Mono j] [IsMonHom j] (h : IsMonHom (i ≫ j)) :
    IsMonHom i where
  one_hom := (cancel_mono j).mp (by
    rw [Category.assoc, h.one_hom, IsMonHom.one_hom j])
  mul_hom := (cancel_mono j).mp (by
    rw [Category.assoc, h.mul_hom, ← tensorHom_comp_tensorHom, Category.assoc,
      ← IsMonHom.mul_hom j, ← Category.assoc])

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero comparison given by the full Picard class also preserves the group law. -/
theorem isMonHom_picardDegreeComponentBaseChangeIso_hom_zero
    [IsClosedImmersion (picardComponentι f 0).left] :
    IsMonHom (N := (pulledNeutral f g).X) (picardDegreeComponentBaseChangeIso f g 0).hom := by
  let e := picardDegreeComponentBaseChangeIso f g 0
  let E := picardSchemeBaseChangeIso f g
  let j := (Over.pullback g).map (picardComponentι f 0)
  let k := picardComponentι (pullback.fst g f) 0
  let P := (Over.pullback g).mapGrp.obj (Grp.mk (picardScheme f))
  have hj : IsClosedImmersion j.left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (Over.isPullback_pullback_map_left g (picardComponentι f 0)).flip inferInstance
  have hjMono : Mono j := Over.mono_of_mono_left j
  let m : Grp.mk (picardComponent f 0) ⟶ Grp.mk (picardScheme f) :=
    Grp.ofHom (picardComponentι f 0)
  have hjHom : IsMonHom (M := (pulledNeutral f g).X) (N := P.X) j :=
    inferInstanceAs (IsMonHom ((Over.pullback g).mapGrp.map m).hom.hom)
  have hE : IsMonHom (N := P.X) E.hom := isMonHom_picardSchemeBaseChangeIso_hom f g
  have hComposite : IsMonHom (N := P.X) (e.hom ≫ j) := by
    rw [picardDegreeComponentBaseChangeIso_hom_comp_ι f g 0]
    exact inferInstanceAs (IsMonHom (k ≫ E.hom))
  exact isMonHom_of_mono_comp e.hom j hComposite

#print axioms isMonHom_picardDegreeComponentBaseChangeIso_hom_zero

end Neutral
end GonalityDensity
