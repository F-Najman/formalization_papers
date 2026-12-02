import DensityAbelSpecialization

/-! # Closed Abel-class maps after specialization -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- If a dense generic map lies in a proper image, a reduced closed special
parameter lifts through a closed special image map. The resulting map to the
ambient special scheme is again a closed immersion. -/
theorem exists_closedAbelLift_of_dense_proper_image
    {S U G : Scheme.{u}} (g : U ⟶ S) {T P H : Over S} {B : Over U}
    [IsReduced B.left] (a : T ⟶ P) [IsClosedImmersion a.left]
    (β : H ⟶ P) [IsProper β.left] [IsClosedImmersion ((Over.pullback g).map β).left]
    (j : G ⟶ T.left) (hj : DenseRange j) (v : B ⟶ (Over.pullback g).obj T)
    [IsClosedImmersion v.left] (hGen : Set.range (j ≫ a.left) ⊆ Set.range β.left) :
    ∃ w : B ⟶ (Over.pullback g).obj H,
      w ≫ (Over.pullback g).map β = v ≫ (Over.pullback g).map a ∧
      IsClosedImmersion (w ≫ (Over.pullback g).map β).left := by
  let a₀ := (Over.pullback g).map a
  let β₀ := (Over.pullback g).map β
  let b := v ≫ a₀
  have hR := range_subset_proper_image_after_baseChange g j a β hj hGen
  have hB : Set.range b.left ⊆ Set.range β₀.left := by
    rintro _ ⟨x, rfl⟩
    exact hR ⟨v.left x, rfl⟩
  obtain ⟨w, hw, _⟩ := existsUnique_lift_closedImmersion_of_range_subset b.left β₀.left hB
  have hBS : w ≫ ((Over.pullback g).obj H).hom = B.hom := by
    rw [← Over.w β₀, ← Category.assoc, hw, Over.w b]
  have ha₀ : IsClosedImmersion a₀.left := MorphismProperty.of_isPullback
    (P := @IsClosedImmersion) (Over.isPullback_pullback_map_left g a).flip inferInstance
  have hb : IsClosedImmersion b.left := inferInstanceAs (IsClosedImmersion (v.left ≫ a₀.left))
  let w₀ : B ⟶ (Over.pullback g).obj H := Over.homMk w hBS
  have hw₀ : w₀ ≫ β₀ = b := Over.OverMorphism.ext hw
  exact ⟨w₀, hw₀, hw₀.symm ▸ hb⟩

section Abel

variable {X S U G : Scheme.{u}} (f : X ⟶ S) [IsProper f] [RelativeDimensionLE 1 f]
  [HasPicardScheme f] [IsSeparated (picardScheme f).hom] (g : U ⟶ S)
  {d : ℕ} {H : Over S} [IsProper H.hom]
  (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)

local notation "β₀" => effectiveDivisorAbelMorphism (pullback.fst g f)
  (relativeDivisorBaseChangeRepresentableBy f g (d := d) (H := H) r)

set_option backward.isDefEq.respectTransparency false in
/-- The actual special Abel family on a reduced closed parameter preserves
the closed immersion of its Abel-class map. -/
theorem exists_closed_specialAbelFamily_of_dense_generic_image
    [IsClosedImmersion (β₀).left]
    {T : Over S} {B : Over U} [IsReduced B.left]
    (a : T ⟶ picardScheme f) [IsClosedImmersion a.left]
    (j : G ⟶ T.left) (hj : DenseRange j) (v : B ⟶ (Over.pullback g).obj T)
    [IsClosedImmersion v.left]
    (hGen : Set.range (j ≫ a.left) ⊆ Set.range (effectiveDivisorAbelMorphism f r).left) :
    ∃ w : B ⟶ (Over.pullback g).obj H,
      w ≫ β₀ = v ≫ baseChangedPicardMorphism f g a ∧ IsClosedImmersion (w ≫ β₀).left := by
  let β := effectiveDivisorAbelMorphism f r
  let μ := picardSchemeBaseChangeIso f g
  have hβ : β₀ ≫ μ.hom = (Over.pullback g).map β :=
    effectiveDivisorAbelMorphism_baseChange f g r
  have : IsProper β.left := by
    have : IsProper (β.left ≫ (picardScheme f).hom) := by rw [Over.w β]; infer_instance
    exact IsProper.of_comp β.left (picardScheme f).hom
  have : IsClosedImmersion ((Over.pullback g).map β).left := by
    rw [← hβ, Over.comp_left]
    infer_instance
  obtain ⟨w, hw, hImm⟩ := exists_closedAbelLift_of_dense_proper_image g a β j hj v hGen
  have hw' : w ≫ β₀ = v ≫ baseChangedPicardMorphism f g a := by
    simpa only [baseChangedPicardMorphism, Category.assoc, ← hβ, Iso.hom_inv_id, Category.comp_id]
      using congrArg (· ≫ μ.inv) hw
  refine ⟨w, hw', ?_⟩
  have hCompat : (w ≫ β₀).left = (w ≫ (Over.pullback g).map β).left ≫ μ.inv.left := by
    rw [← Over.comp_left, ← hβ]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hCompat]
  infer_instance

end Abel

#print axioms exists_closed_specialAbelFamily_of_dense_generic_image
#print axioms exists_closedAbelLift_of_dense_proper_image

end
end GonalityDensity
