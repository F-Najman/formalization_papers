import DensityMordellLangProjectivePrimeModel
import DensityMordellLangUniformCenterFreeNormalization
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

/-! # Dimension and factorization of the closed models in the component descent -/

namespace GonalityDensity

open AlgebraicGeometry CategoryTheory MvPolynomial Finset TauCeti TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {k σ : Type u} [Field k]
local notation "G" => homogeneousSubmodule σ k

theorem projectiveConeInclusion_over (p : ProjectiveSpectrum G) :
    projectiveConeInclusion p ≫ Proj.toSpecCoeff G = Proj.toSpecCoeff p.asHomogeneousIdeal.quotientGrading :=
  Proj.map_toSpecCoeff G _ _ (fun _ ↦ rfl)

/-- The projective closure has dimension d when its cone has dimension d+1. -/
theorem projective_closure_dimension_of_cone [Fintype σ] [CharZero k]
    (p : ProjectiveSpectrum G) (d : ℕ)
    (hd : ringKrullDim (MvPolynomial σ k ⧸ p.asHomogeneousIdeal.toIdeal) = d+1) :
    topologicalKrullDim (closure ({p} : Set (Proj G))) = (d : WithBot ℕ∞) := by
  obtain ⟨m,D,F,hF,hI⟩ := exists_finite_cone_equations p
  have hd' : ringKrullDim (MvPolynomial σ k ⧸ Ideal.span (Set.range F)) = (↑(d+1) : WithBot ℕ∞) := by
    rw [hI]
    simpa only [Nat.cast_add,Nat.cast_one] using hd
  obtain ⟨_,hNor⟩ := exists_uniform_centerFree_normalization_by_degree_cap (k:=k) (σ:=σ) (ι:=Fin m) D (d+1)
  obtain ⟨M,_,hf,hi,_⟩ := hNor F hF (hI ▸ p.isPrime.ne_top) hd'
  rw [hI] at hf hi
  rw [← range_projectiveConeInclusion p,topologicalKrullDim_range_of_isPreimmersion]
  exact projectiveCone_dimension_of_normalization p (fun i j ↦ (M i j:k)) hf hi

/-- A morphism from a reduced scheme into a closed image factors through
the given closed immersion. This applies both to a cone component and to
the field-valued point retained by the cut. -/
theorem exists_lift_to_closed_of_reduced_range {X Y Z : Scheme.{u}} [IsReduced Y]
    (i : X ⟶ Z) [IsClosedImmersion i] (f : Y ⟶ Z)
    (h : Set.range f ⊆ Set.range i) : ∃ t : Y ⟶ X, t ≫ i = f := by
  let S : TopologicalSpace.Closeds Z := ⟨Set.range i,i.isClosedEmbedding.isClosed_range⟩
  have h₁ : i.ker ≤ vanishingIdeal S := le_support_iff_le_vanishingIdeal.mp (by
    change (S : Set Z) ⊆ (i.ker.support : Set Z)
    simp only [Scheme.Hom.support_ker,S,TopologicalSpace.Closeds.coe_mk,i.isClosedEmbedding.isClosed_range.closure_eq]
    exact Set.Subset.rfl)
  have h₂ : vanishingIdeal S ≤ f.ker := vanishingIdeal_le_ker_of_range_subset f h
  exact ⟨IsClosedImmersion.lift i f (h₁.trans h₂),IsClosedImmersion.lift_fac _ _ _⟩

/-- After a specialization of the selected projective generic point, the
new integral cone model embeds in the previous one. Every field-valued
point in the selected closure lifts with the same original scheme morphism. -/
theorem projectiveCone_specialization_with_point
    (p q : ProjectiveSpectrum G) (h : q ∈ closure ({p} : Set (Proj G)))
    {L : Type u} [Field L] (s : Spec (CommRingCat.of L) ⟶ Proj G)
    (hs : s (IsLocalRing.closedPoint L) ∈ closure {q}) :
    ∃ (f : Proj q.asHomogeneousIdeal.quotientGrading ⟶ Proj p.asHomogeneousIdeal.quotientGrading)
      (t : Spec (CommRingCat.of L) ⟶ Proj q.asHomogeneousIdeal.quotientGrading),
      IsClosedImmersion f ∧ f ≫ projectiveConeInclusion p = projectiveConeInclusion q ∧
        t ≫ projectiveConeInclusion q = s := by
  have hr : Set.range (projectiveConeInclusion q) ⊆ Set.range (projectiveConeInclusion p) := by
    rw [range_projectiveConeInclusion,range_projectiveConeInclusion]
    exact closure_minimal (Set.singleton_subset_iff.mpr h) isClosed_closure
  obtain ⟨f,hf⟩ := exists_lift_to_closed_of_reduced_range (projectiveConeInclusion p) (projectiveConeInclusion q) hr
  have : IsClosedImmersion (f ≫ projectiveConeInclusion p) := hf ▸ inferInstance
  have hr' : Set.range s ⊆ Set.range (projectiveConeInclusion q) := by
    rw [range_projectiveConeInclusion]
    rintro _ ⟨x,rfl⟩
    exact (Subsingleton.elim x (IsLocalRing.closedPoint L)) ▸ hs
  obtain ⟨t,ht⟩ := exists_lift_to_closed_of_reduced_range (projectiveConeInclusion q) s hr'
  exact ⟨f,t,IsClosedImmersion.of_comp_isClosedImmersion _ (projectiveConeInclusion p),hf,ht⟩

end GonalityDensity

#print axioms GonalityDensity.projective_closure_dimension_of_cone
#print axioms GonalityDensity.projectiveCone_specialization_with_point
