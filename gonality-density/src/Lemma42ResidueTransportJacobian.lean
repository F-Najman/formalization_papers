import Lemma42ResidueTransportFamily
import Lemma42JacobianFibre
import DensityPicardNeutralSourceIso
import DensityPicardClosedAbelToNeutral

/-! # The specified homomorphism in the original residue Jacobian -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open scoped Obj

namespace Lemma42

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The scheme-theoretic kernel remains finite after scalar change. -/
theorem finiteKernel_mapGrp {S T : Scheme.{u}} (t : T ⟶ S)
    {B J : Grp (Over S)} (i : B ⟶ J) (h : IsFinite (kernel i).X.hom) :
    IsFinite (kernel ((Over.pullback t).mapGrp.map i)).X.hom := by
  let e := (Grp.forget (Over T)).mapIso (GroupScheme.kernelBaseChangeIso t i)
  have hIso : IsIso e.hom.left := (Over.forget T).map_isIso e.hom
  have h' : IsFinite (pullback.snd (kernel i).X.hom t) := inferInstance
  have hcomp : IsFinite (e.hom.left ≫ (kernel ((Over.pullback t).mapGrp.map i)).X.hom) :=
    (Over.w e.hom).symm ▸ h'
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsFinite) e.hom.left _).mp hcomp

private theorem connectedSpace_of_grpIso {S : Scheme.{u}} {G H : Grp (Over S)}
    (e : G ≅ H) (h : ConnectedSpace H.X.left) : ConnectedSpace G.X.left := by
  let E : H.X.left ≅ G.X.left := (Grp.forget (Over S) ⋙ Over.forget S).mapIso e.symm
  exact E.hom.homeomorph.surjective.connectedSpace E.hom.continuous

set_option backward.isDefEq.respectTransparency false in
private theorem finiteKernel_comp_grpIso {S : Scheme.{u}} {G H J : Grp (Over S)}
    (j : G ⟶ H) (e : H ≅ J) (h : IsFinite (kernel j).X.hom) :
    IsFinite (kernel (j ≫ e.hom)).X.hom := by
  let E : (kernel (j ≫ e.hom)).X ≅ (kernel j).X :=
    (Grp.forget (Over S)).mapIso (kernelCompMono j e.hom)
  have hIso : IsIso E.hom.left := (Over.forget S).map_isIso E.hom
  rw [← Over.w E.hom]
  exact inferInstanceAs (IsFinite (E.hom.left ≫ (kernel j).X.hom))

section Curve

variable {k k' : Type u} [Field k] [Field k'] {C : Scheme.{u}}
  (p : C ⟶ Spec (.of k')) [IsProper p] [SmoothOfRelativeDimension 1 p]
  [RelativeDimensionLE 1 p] [GeometricallyConnected p] [HasPicardScheme p]
  (t : Spec (.of k) ⟶ Spec (.of k'))

local instance proper_curve_for_residue_jacobian : IsProper (Over.mk (pullback.fst t p)).hom :=
  inferInstanceAs (IsProper (pullback.fst t p))

local instance smooth_curve_for_residue_jacobian : SmoothOfRelativeDimension 1 (Over.mk (pullback.fst t p)).hom :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst t p))

local instance dimension_curve_for_residue_jacobian : RelativeDimensionLE 1 (Over.mk (pullback.fst t p)).hom :=
  inferInstanceAs (RelativeDimensionLE 1 (pullback.fst t p))

local instance geoconnected_curve_for_residue_jacobian : GeometricallyConnected (Over.mk (pullback.fst t p)).hom :=
  inferInstanceAs (GeometricallyConnected (pullback.fst t p))

local instance picard_curve_for_residue_jacobian : HasPicardScheme (Over.mk (pullback.fst t p)).hom :=
  (picardSchemeBaseChangeRepresentableBy p t).isRepresentable

attribute [local instance] hasPicardComponent_baseChange_degree

local instance degree_curve_for_residue_jacobian (n : ℤ) [HasPicardComponent p n] :
    HasPicardComponent (Over.mk (pullback.fst t p)).hom n :=
  hasPicardComponent_baseChange_degree p t n

variable {X : Over (Spec (.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [RelativeDimensionLE 1 X.hom] [GeometricallyConnected X.hom] [HasPicardScheme X.hom]
  (e : X ≅ Over.mk (pullback.fst t p))

set_option backward.isDefEq.respectTransparency false in
/-- The transported translate uses the transported point and the transported map as its
literal translation data. -/
theorem transportPicardMorphism_translate {B : Over (Spec (.of k'))}
    (u : B ⟶ picardScheme p) (x : 𝟙_ (Over (Spec (.of k'))) ⟶ picardScheme p) :
    let x₀ := fibreSection t x ≫ (picardSchemeBaseChangeIso p t).inv ≫ (picardSchemeSourceIso e).hom
    transportPicardMorphism p t e (u ≫ (leftTranslation x).hom) =
      transportPicardMorphism p t e u ≫ (leftTranslation x₀).hom := by
  let E := picardSchemeSourceIso e
  let P := picardSchemeBaseChangeIso p t
  have hE : IsMonHom E.hom := isMonHom_picardSchemeSourceIso_hom e
  change baseChangedPicardMorphism p t (u ≫ (leftTranslation x).hom) ≫ E.hom =
    (baseChangedPicardMorphism p t u ≫ E.hom) ≫
      (leftTranslation (fibreSection t x ≫ P.inv ≫ E.hom)).hom
  rw [specialize_translate, Category.assoc, leftTranslation_hom_comp E.hom]
  simp only [Category.assoc, P]

variable [HasPicardComponent p 0] [HasPicardComponent X.hom 0]
  [IsClosedImmersion (picardComponentι p 0).left] [IsOpenImmersion (picardComponentι p 0).left]
  [IsClosedImmersion (picardComponentι X.hom 0).left] [IsOpenImmersion (picardComponentι X.hom 0).left]
  [GeometricallyConnected (picardComponent p 0).hom] [ConnectedSpace (picardComponent X.hom 0).left]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 50000 in
/-- The homomorphism on the transported parameter is the actual map into the Jacobian of
the identified curve. Its kernel is finite and its comparison is through the canonical
full Picard isomorphism. -/
theorem exists_transport_jacobian_hom {B : Grp (Over (Spec (.of k')))}
    (i : B ⟶ Grp.mk (picardComponent p 0)) (hi : IsFinite (kernel i).X.hom) :
    ∃ i₀ : (Over.pullback t).mapGrp.obj B ⟶ Grp.mk (picardComponent X.hom 0),
      IsFinite (kernel i₀).X.hom ∧
      i₀.hom.hom ≫ picardComponentι X.hom 0 =
        transportPicardMorphism p t e (i.hom.hom ≫ picardComponentι p 0) := by
  let eJ := jacobianFibreIso p t
  let j := jacobianFibreHom p t i
  have hConn : ConnectedSpace ((Over.pullback t).obj (picardComponent p 0)).left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd (picardComponent p 0).hom t)
  have hY : ConnectedSpace (picardComponent (Over.mk (pullback.fst t p)).hom 0).left :=
    connectedSpace_of_grpIso eJ hConn
  obtain ⟨hClosed, hOpen⟩ := isClopen_picardComponentι_of_baseChange p t 0
  have : IsClosedImmersion (picardComponentι (Over.mk (pullback.fst t p)).hom 0).left := hClosed
  have : IsOpenImmersion (picardComponentι (Over.mk (pullback.fst t p)).hom 0).left := hOpen
  obtain ⟨E, hE, _, hEmon, _⟩ := exists_picardComponentZeroSourceIso e
  let E' : Grp.mk (picardComponent (Over.mk (pullback.fst t p)).hom 0) ≅ Grp.mk (picardComponent X.hom 0) := Grp.mkIso' E
  let i₀ := j ≫ E'.hom
  have hι : i₀.hom.hom ≫ picardComponentι X.hom 0 =
      transportPicardMorphism p t e (i.hom.hom ≫ picardComponentι p 0) := by
    change (j.hom.hom ≫ E.hom) ≫ picardComponentι X.hom 0 = _
    rw [Category.assoc, hE, ← Category.assoc]
    exact congrArg (· ≫ (picardSchemeSourceIso e).hom) (jacobianFibreHom_comp_picard p t i)
  have hFinJ : IsFinite (kernel j).X.hom :=
    finiteKernel_jacobianFibreHom p t i (finiteKernel_mapGrp t i hi)
  exact ⟨i₀, finiteKernel_comp_grpIso j E' hFinJ, hι⟩

end Curve

#print axioms finiteKernel_mapGrp
#print axioms transportPicardMorphism_translate
#print axioms exists_transport_jacobian_hom

end
end Lemma42
