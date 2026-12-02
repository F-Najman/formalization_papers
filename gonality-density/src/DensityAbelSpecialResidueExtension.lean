import DensityAbelianSpecializationDimension
import DensityAbelianTranslateFromAbelPoint

/-! # Extension of the residue field in Abel specialization -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A closed Abel lift remains closed after extending the residue field;
the specialized abelian parameter retains its positive dimension. -/
theorem exists_closedAbelLift_residueExtension
    {S : Scheme.{u}} {k L : Type u} [Field k] [Field L] [Algebra k L]
    (s : Spec (.of k) ⟶ S) {H P : Over S} (β : H ⟶ P)
    (B : AbelianVariety k) (hDim : 0 < B.dim)
    (w : B.toOver ⟶ (Over.pullback s).obj H)
    [IsClosedImmersion (w ≫ (Over.pullback s).map β).left] :
    ∃ (B' : AbelianVariety L)
      (w' : B'.toOver ⟶ (Over.pullback (Spec.algebraMap k L ≫ s)).obj H),
      0 < B'.dim ∧ IsClosedImmersion (w' ≫ (Over.pullback (Spec.algebraMap k L ≫ s)).map β).left := by
  let t := Spec.algebraMap k L
  let Δ := (Over.pullbackComp t s).symm
  let B' := B.baseChange L
  let w' : B'.toOver ⟶ (Over.pullback (t ≫ s)).obj H :=
    (Over.pullback t).map w ≫ Δ.hom.app H
  have heq : w' ≫ (Over.pullback (t ≫ s)).map β =
      (Over.pullback t).map (w ≫ (Over.pullback s).map β) ≫ Δ.hom.app P := by
    have hn := Δ.hom.naturality β
    dsimp only [Functor.comp_map] at hn
    change ((Over.pullback t).map w ≫ Δ.hom.app H) ≫ _ = _
    rw [Category.assoc, ← hn, Functor.map_comp, Category.assoc]
  have hPB : IsClosedImmersion
      ((Over.pullback t).map (w ≫ (Over.pullback s).map β)).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (Over.isPullback_pullback_map_left t (w ≫ (Over.pullback s).map β)).flip inferInstance
  refine ⟨B', w', ?_, ?_⟩
  · change 0 < (B.baseChange L).dim
    rw [abelianVariety_dim_baseChange B L]
    exact hDim
  · rw [heq]
    let e := (Over.forget (Spec (.of L))).mapIso (Δ.app P)
    have hIso : IsIso (Δ.hom.app P).left := inferInstanceAs (IsIso e.hom)
    exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)
      _ (Δ.hom.app P).left).mpr hPB

section Abel

variable {S : Scheme.{u}} {C : Scheme.{u}} (p : C ⟶ S) [IsProper p] [RelativeDimensionLE 1 p]
    [HasPicardScheme p] {d : ℕ} {H : Over S}
    (r : (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.RepresentableBy H)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The base-changed effective-divisor morphism is a closed immersion precisely when the
intrinsic Abel morphism of the base-changed curve is. -/
theorem isClosedImmersion_baseChange_effectiveDivisorAbelMorphism_iff {U : Scheme.{u}} (t : U ⟶ S) :
    IsClosedImmersion ((Over.pullback t).map (effectiveDivisorAbelMorphism p r)).left ↔
      IsClosedImmersion (effectiveDivisorAbelMorphism (pullback.fst t p)
        (relativeDivisorBaseChangeRepresentableBy p t r)).left := by
  let e := picardSchemeBaseChangeIso p t
  have h :=
    congrArg Over.Hom.left (effectiveDivisorAbelMorphism_baseChange p t r)
  rw [← h, Over.comp_left]
  exact MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e.hom.left

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- An effective divisor family with a closed Abel-class map remains a closed
Abel family on the actual curve over an extension of the residue field. -/
theorem exists_closedAbelFamily_residueExtension
    {k L : Type u} [Field k] [Field L] [Algebra k L]
    (s : Spec (.of k) ⟶ S) (B : AbelianVariety k) (hDim : 0 < B.dim)
    (w : B.toOver ⟶ (Over.pullback s).obj H)
    [IsClosedImmersion (w ≫ (Over.pullback s).map (effectiveDivisorAbelMorphism p r)).left] :
    let s' := Spec.algebraMap k L ≫ s
    ∃ (B' : AbelianVariety L) (w' : B'.toOver ⟶ (Over.pullback s').obj H),
      0 < B'.dim ∧ IsClosedImmersion (w' ≫ effectiveDivisorAbelMorphism (pullback.fst s' p)
        (relativeDivisorBaseChangeRepresentableBy p s' r)).left := by
  let s' := Spec.algebraMap k L ≫ s
  let β := effectiveDivisorAbelMorphism p r
  obtain ⟨B', w', hB', hw'⟩ := exists_closedAbelLift_residueExtension s β B hDim w (L := L)
  let e := picardSchemeBaseChangeIso p s'
  let β' := effectiveDivisorAbelMorphism (pullback.fst s' p) (relativeDivisorBaseChangeRepresentableBy p s' r)
  have h := effectiveDivisorAbelMorphism_baseChange p s' r
  refine ⟨B', w', hB', ?_⟩
  have heq : (w' ≫ β').left ≫ e.hom.left = (w' ≫ (Over.pullback s').map β).left := by
    rw [← Over.comp_left, Category.assoc]
    exact congrArg (fun a ↦ (w' ≫ a).left) h
  apply (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)
    (w' ≫ β').left e.hom.left).mp
  rwa [heq]

end Abel

#print axioms exists_closedAbelLift_residueExtension
#print axioms isClosedImmersion_baseChange_effectiveDivisorAbelMorphism_iff
#print axioms exists_closedAbelFamily_residueExtension

end
end GonalityDensity
