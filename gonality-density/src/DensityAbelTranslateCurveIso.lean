import DensityAbelRepresentedCurveIso
import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor
import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import Mathlib.Topology.Connected.Clopen

/-!
# Transport of a closed effective Abel translate along an isomorphism of curves
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open scoped Obj

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

/-- A group homomorphism from a connected scheme factors through an open and closed subgroup.
The factor remains a closed immersion if the original homomorphism was a closed immersion. -/
theorem exists_lift_connected_closedSubgroup
    {S : Scheme.{u}} [Nonempty S] {A J P : Over S} [GrpObj A] [GrpObj J] [GrpObj P]
    [ConnectedSpace A.left]
    (i : A ⟶ P) (j : J ⟶ P) [IsMonHom i] [IsMonHom j] [IsClosedImmersion i.left]
    [IsClosedImmersion j.left] [IsOpenImmersion j.left] :
    ∃ a : A ⟶ J, a ≫ j = i ∧ IsMonHom a ∧ IsClosedImmersion a.left := by
  have hOpen : IsOpen (Set.range j.left) := j.left.isOpenEmbedding.isOpen_range
  have hClosed : IsClosed (Set.range j.left) := j.left.isClosedEmbedding.isClosed_range
  have hc : IsClopen (i.left ⁻¹' Set.range j.left) :=
    ⟨hClosed.preimage i.left.continuous, hOpen.preimage i.left.continuous⟩
  have hη : η[A] ≫ i = η[J] ≫ j := by
    rw [IsMonHom.one_hom, IsMonHom.one_hom]
  let s : (𝟙_ (Over S)).left := Classical.choice
    (show Nonempty (𝟙_ (Over S)).left from inferInstanceAs (Nonempty S))
  have hn : (i.left ⁻¹' Set.range j.left).Nonempty := by
    refine ⟨η[A].left s, η[J].left s, ?_⟩
    exact (congrArg (fun a : 𝟙_ (Over S) ⟶ P => a.left s) hη).symm
  have hrange : Set.range i.left ⊆ Set.range j.left := by
    rintro x ⟨y, rfl⟩
    have hy : y ∈ i.left ⁻¹' Set.range j.left := by
      rw [hc.eq_univ hn]
      exact Set.mem_univ _
    exact hy
  let a' := IsOpenImmersion.lift j.left i.left hrange
  have ha' : a' ≫ j.left = i.left := IsOpenImmersion.lift_fac _ _ _
  let a : A ⟶ J := Over.homMk a' (by rw [← Over.w j, ← Category.assoc, ha', Over.w i])
  have ha : a ≫ j = i := Over.OverMorphism.ext ha'
  have hcl : IsClosedImmersion a.left := by
    have : IsClosedImmersion (a.left ≫ j.left) := by
      change IsClosedImmersion (a' ≫ j.left)
      rw [ha']
      infer_instance
    exact IsClosedImmersion.of_comp_isClosedImmersion a.left j.left
  have hj : Mono j := by
    have hj' : Mono j.left := inferInstance
    exact (Over.forget S).mono_of_mono_map (f := j) hj'
  have hmon : IsMonHom a := by
    have h : IsMonHom (a ≫ j) := ha ▸ inferInstanceAs (IsMonHom i)
    constructor
    · apply (cancel_mono j).mp
      rw [Category.assoc, h.one_hom, IsMonHom.one_hom j]
    · apply (cancel_mono j).mp
      rw [Category.assoc, h.mul_hom, ← tensorHom_comp_tensorHom, Category.assoc,
        ← IsMonHom.mul_hom j, ← Category.assoc]
  exact ⟨a, ha, hmon, hcl⟩

section Transport

variable {S : Scheme.{u}} [Nonempty S] {X Y : Over S} (e : X ≅ Y)
    [IsProper X.hom] [IsProper Y.hom]
    [SmoothOfRelativeDimension 1 X.hom] [SmoothOfRelativeDimension 1 Y.hom]
    [GeometricallyConnected X.hom] [GeometricallyConnected Y.hom]
    [HasPicardScheme X.hom] [HasPicardScheme Y.hom]
    [HasPicardComponent X.hom 0] [HasPicardComponent Y.hom 0]
    [IsClosedImmersion (picardComponentι X.hom 0).left]
    [IsClosedImmersion (picardComponentι Y.hom 0).left]
    [IsOpenImmersion (picardComponentι X.hom 0).left]
    {d : ℕ} {Hₓ Hᵧ : Over S}
    (rₓ : (relativeEffectiveCartierDegreeSubfunctor X.hom d).toFunctor.RepresentableBy Hₓ)
    (rᵧ : (relativeEffectiveCartierDegreeSubfunctor Y.hom d).toFunctor.RepresentableBy Hᵧ)

/-- The induced Picard isomorphism transports a closed connected subgroup and an effective
translating divisor together with the actual factor of its translation through the Abel map. -/
theorem exists_effectiveAbelTranslate_of_curveIso
    {A : Over S} [GrpObj A] [ConnectedSpace A.left]
    (i : Grp.mk A ⟶ Grp.mk (picardComponent Y.hom 0)) [IsClosedImmersion i.hom.hom.left]
    (y : 𝟙_ (Over S) ⟶ Hᵧ) (v : A ⟶ Hᵧ)
    (h : v ≫ effectiveDivisorAbelMorphism Y.hom rᵧ =
      (i.hom.hom ≫ picardComponentι Y.hom 0) ≫
        (leftTranslation (y ≫ effectiveDivisorAbelMorphism Y.hom rᵧ)).hom) :
    let D := degreeDivisorSchemeSourceIso e rₓ rᵧ
    ∃ i' : Grp.mk A ⟶ Grp.mk (picardComponent X.hom 0),
      IsClosedImmersion i'.hom.hom.left ∧
      i'.hom.hom ≫ picardComponentι X.hom 0 =
        (i.hom.hom ≫ picardComponentι Y.hom 0) ≫ (picardSchemeSourceIso e).hom ∧
      (v ≫ D.hom) ≫ effectiveDivisorAbelMorphism X.hom rₓ =
        (i'.hom.hom ≫ picardComponentι X.hom 0) ≫
          (leftTranslation ((y ≫ D.hom) ≫ effectiveDivisorAbelMorphism X.hom rₓ)).hom := by
  let P := picardSchemeSourceIso e
  let D := degreeDivisorSchemeSourceIso e rₓ rᵧ
  let jᵧ := picardComponentι Y.hom 0
  let jₓ := picardComponentι X.hom 0
  let b := (i.hom.hom ≫ jᵧ) ≫ P.hom
  have hMonP : IsMonHom P.hom := isMonHom_picardSchemeSourceIso_hom e
  have hbMon : IsMonHom b := by dsimp [b, jᵧ]; infer_instance
  have hbCl : IsClosedImmersion b.left := by
    dsimp only [b, jᵧ, Over.comp_left]
    infer_instance
  obtain ⟨a, ha, hmon, hcl⟩ := exists_lift_connected_closedSubgroup b jₓ
  let i' : Grp.mk A ⟶ Grp.mk (picardComponent X.hom 0) := Grp.ofHom a
  refine ⟨i', hcl, ha, ?_⟩
  let βᵧ := effectiveDivisorAbelMorphism Y.hom rᵧ
  let βₓ := effectiveDivisorAbelMorphism X.hom rₓ
  have hβ : βᵧ ≫ P.hom = D.hom ≫ βₓ := effectiveDivisorAbelMorphism_sourceIso e rₓ rᵧ
  change (v ≫ D.hom) ≫ βₓ = (a ≫ jₓ) ≫ (leftTranslation ((y ≫ D.hom) ≫ βₓ)).hom
  have hy : (y ≫ βᵧ) ≫ P.hom = (y ≫ D.hom) ≫ βₓ := by
    rw [Category.assoc, hβ, ← Category.assoc]
  calc
    (v ≫ D.hom) ≫ βₓ = (v ≫ βᵧ) ≫ P.hom := by
      rw [Category.assoc, Category.assoc, hβ]
    _ = _ := by
      rw [h, Category.assoc, leftTranslation_hom_comp P.hom, hy, ← Category.assoc, ha]

end Transport

#print axioms exists_lift_connected_closedSubgroup
#print axioms exists_effectiveAbelTranslate_of_curveIso

end
end GonalityDensity
