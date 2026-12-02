import DensityMordellLangDifferenceFiniteOpen
import DensityMordellLangFiniteProjectiveMorphisms
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# Finite geometric fibres and ground-field height comparison

Finiteness of a fibre at one point after a cartesian base change
descends to the fibre over its image. For proper morphisms this
gives a finite open in the scheme-theoretic image over the ground field.
-/

open CategoryTheory Limits AlgebraicGeometry Set
open TauCeti TauCeti.SymmetricAlgebra

namespace GonalityDensity

universe u

theorem finite_fibre_of_finite_cartesian_fibre {P X Y T : Scheme.{u}}
    {p : P ⟶ X} {q : P ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y}
    (h : IsPullback p q f g) (t : T) (hFin : (q ⁻¹' {t}).Finite) :
    (f ⁻¹' {g t}).Finite := by
  have he : p '' (q ⁻¹' {t}) = f ⁻¹' {g t} := by
    exact (Scheme.image_preimage_eq_of_isPullback h.flip {t}).trans
      (by rw [Set.image_singleton])
  rw [← he]
  exact hFin.image p

/-- A proper morphism finite over a nonempty Cartesian fibre admits a
nonempty finite open in its scheme-theoretic image before base change. -/
theorem exists_finite_open_toImage_of_finite_cartesian_fibre
    {P X Y T : Scheme.{u}} {p : P ⟶ X} {q : P ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y}
    [IsProper f] (h : IsPullback p q f g) (z : P) (hFin : (q ⁻¹' {q z}).Finite) :
    ∃ W : f.image.Opens, (W : Set f.image).Nonempty ∧
      IsFinite (f.toImage ∣_ W) ∧ Surjective (f.toImage ∣_ W) := by
  have hf : f (p z) = g (q z) := congrArg (fun v : P ⟶ Y => v z) h.w
  have hFibre : (f ⁻¹' {f (p z)}).Finite := by
    rw [hf]
    exact finite_fibre_of_finite_cartesian_fibre h (q z) hFin
  obtain ⟨W, hW, hF, hSur⟩ :=
    exists_finite_surjective_restrict_toImage_of_finite_fibre f (p z) hFibre
  exact ⟨W, ⟨_, hW⟩, hF, hSur⟩

set_option backward.isDefEq.respectTransparency false in
/-- Finite geometric fibres suffice for the linear height comparison
on a dense open of the image over the original number field. -/
theorem exists_projectiveHeightAlong_le_of_finite_cartesian_fibre
    {K : Type u} [Field K] [NumberField K] {ι μ : Type u}
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    {P X Y T : Scheme.{u}} {p : P ⟶ X} {q : P ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y}
    [IsProper f] [IsIntegral X] (h : IsPullback p q f g) (z : P)
    (hFin : (q ⁻¹' {q z}).Finite)
    (y₀ : f.image ⟶ Spec (CommRingCat.of K))
    (eX : X ⟶ Proj (homogeneousSubmodule K (μ → K)))
    (heX : eX ≫ projToSpec K (μ → K) = f.toImage ≫ y₀)
    (eY : f.image ⟶ Proj (homogeneousSubmodule K (ι → K))) [IsClosedImmersion eY]
    (heY : eY ≫ projToSpec K (ι → K) = y₀) :
    ∃ (W : f.image.Opens) (C D : ℝ), Dense (W : Set f.image) ∧ 0 ≤ C ∧ 0 ≤ D ∧
      ∀ x : FieldSection (f.toImage ≫ y₀),
      f.toImage (x.val (IsLocalRing.closedPoint K)) ∈ W →
      projectiveHeightAlong eX heX x ≤ C + D *
        projectiveHeightAlong eY heY ⟨x.val ≫ f.toImage, by rw [Category.assoc, x.property]⟩ := by
  obtain ⟨V, hV, hFinite, _⟩ := exists_finite_open_toImage_of_finite_cartesian_fibre h z hFin
  obtain ⟨W, C, D, hW, _, hC, hD, hCompare⟩ :=
    exists_projectiveHeightAlong_le_of_finite_on_open f.toImage V hV y₀ eX heX eY heY
  exact ⟨W, C, D, hW, hC, hD, hCompare⟩

end GonalityDensity

#print axioms GonalityDensity.finite_fibre_of_finite_cartesian_fibre
#print axioms GonalityDensity.exists_finite_open_toImage_of_finite_cartesian_fibre
#print axioms GonalityDensity.exists_projectiveHeightAlong_le_of_finite_cartesian_fibre
