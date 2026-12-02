import DensityMordellLangBoundedProjectiveComponent
import DensityMordellLangFiniteDominantProjectiveChart
import DensityMordellLangSmoothProjectiveProjection
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Quotient
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-! # The projective model of the selected homogeneous prime -/

namespace GonalityDensity

open AlgebraicGeometry CategoryTheory MvPolynomial Finset TauCeti TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {k σ : Type u} [Field k]
local notation "G" => homogeneousSubmodule σ k

/-- A projective generic point has a fixed finite homogeneous presentation for
its cone ideal. The first intersection used in descent thus has one component. -/
theorem exists_finite_cone_equations [Finite σ] (p : ProjectiveSpectrum G) :
    ∃ (m D : ℕ) (F : Fin m → MvPolynomial σ k),
      (∀ j, ∃ d ≤ D, (F j).IsHomogeneous d) ∧ Ideal.span (Set.range F) = p.asHomogeneousIdeal.toIdeal := by
  classical
  let I := p.asHomogeneousIdeal.toIdeal
  obtain ⟨S,hS⟩ := (Ideal.IsHomogeneous.iff_exists G I).mp p.asHomogeneousIdeal.isHomogeneous
  have hfg : I.FG := IsNoetherian.noetherian I
  rw [hS] at hfg
  obtain ⟨T,hT,h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  let e := (Fintype.equivFin T).symm
  let F (i : Fin (Fintype.card T)) := (e i).val
  have hhom (i) : ∃ d, (F i).IsHomogeneous d := by
    obtain ⟨v,_,he⟩ := hT (e i).property
    obtain ⟨d,hd⟩ := v.property
    refine ⟨d,?_⟩
    change ((e i).val).IsHomogeneous d
    rw [← he]
    exact hd
  choose d hd using hhom
  refine ⟨_,univ.sup d,F,fun i ↦ ⟨d i,Finset.le_sup (f:=d) (mem_univ i),hd i⟩,?_⟩
  have hr : Set.range F = (T : Set (MvPolynomial σ k)) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; exact (e i).property
    · intro hx; exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩
  rw [hr]
  exact h.symm.trans hS.symm

/-- The graded quotient defining the chosen cone, with its degree-preserving map. -/
noncomputable def projectiveConeQuotient (p : ProjectiveSpectrum G) :
    G →+*ᵍ p.asHomogeneousIdeal.quotientGrading where
  toRingHom := Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal
  map_mem {_d} {x} hx := Submodule.mem_map.mpr ⟨x,hx,rfl⟩

noncomputable def projectiveConeInclusion (p : ProjectiveSpectrum G) :
    Proj p.asHomogeneousIdeal.quotientGrading ⟶ Proj G :=
  Proj.map (projectiveConeQuotient p)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ Ideal.Quotient.mk_surjective)

instance (p : ProjectiveSpectrum G) : IsClosedImmersion (projectiveConeInclusion p) :=
  Proj.isClosedImmersion_map _ _ Ideal.Quotient.mk_surjective

private theorem coneIrrelevant_ne_bot (p : ProjectiveSpectrum G) :
    HomogeneousIdeal.irrelevant p.asHomogeneousIdeal.quotientGrading ≠ ⊥ := by
  intro hbot
  apply p.not_irrelevant_le
  change (HomogeneousIdeal.irrelevant G).toIdeal ≤ p.asHomogeneousIdeal.toIdeal
  rw [irrelevant_eq_span_X]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let g := projectiveConeQuotient p
  have hx := HomogeneousIdeal.mem_irrelevant_of_mem p.asHomogeneousIdeal.quotientGrading
    (show 0 < (1:ℕ) by decide) (g.map_mem (isHomogeneous_X k i))
  rw [hbot] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp hx

instance (p : ProjectiveSpectrum G) : IsIntegral (Proj p.asHomogeneousIdeal.quotientGrading) :=
  Proj.isIntegral_of_isDomain _ (coneIrrelevant_ne_bot p)

/-- The closed immersion of the prime cone model has precisely the
closure of the chosen point as image. -/
theorem range_projectiveConeInclusion (p : ProjectiveSpectrum G) :
    Set.range (projectiveConeInclusion p) = closure ({p} : Set (Proj G)) := by
  let H := p.asHomogeneousIdeal.quotientGrading
  let b : ProjectiveSpectrum H := ⟨⊥,Ideal.isPrime_bot,mt le_bot_iff.mp (coneIrrelevant_ne_bot p)⟩
  have he : projectiveConeInclusion p b = p := by
    apply ProjectiveSpectrum.ext
    apply HomogeneousIdeal.ext
    ext x
    change Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal x = 0 ↔ _
    exact Ideal.Quotient.eq_zero_iff_mem
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    apply (ProjectiveSpectrum.le_iff_mem_closure _ _ _).mp
    change p.asHomogeneousIdeal.toIdeal ≤ v.asHomogeneousIdeal.toIdeal.comap (Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal)
    intro x hx
    change Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal x ∈ v.asHomogeneousIdeal.toIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Ideal.zero_mem _
  · exact closure_minimal (Set.singleton_subset_iff.mpr ⟨b,he⟩)
      (projectiveConeInclusion p).isClosedEmbedding.isClosed_range

/-- The dimension of a selected projective component from its actual finite
dominant linear normalization. A single affine chart computes its dimension. -/
theorem projectiveCone_dimension_of_normalization [Fintype σ] [CharZero k]
    (p : ProjectiveSpectrum G) {d : ℕ} (M : Fin (d+1) → σ → k)
    (hg : (gradedPolynomialProjection p.asHomogeneousIdeal M).toRingHom.Finite)
    (hi : Function.Injective (gradedPolynomialProjection p.asHomogeneousIdeal M)) :
    topologicalKrullDim (Proj p.asHomogeneousIdeal.quotientGrading) = (d : WithBot ℕ∞) := by
  let H := p.asHomogeneousIdeal.quotientGrading
  let g := gradedPolynomialProjection p.asHomogeneousIdeal M
  let i : Fin (d+1) := 0
  let f := normalizedProjectionDenominator i (1:k)
  have hf : f ∈ homogeneousSubmodule (Fin (d+1)) k 1 := (isHomogeneous_X k i).C_mul (1:k)⁻¹
  let j := Proj.awayι H _ (g.map_mem hf) Nat.one_pos
  obtain ⟨hfin,hinj⟩ := projectionChartCoordinateHom_finite_injective g hg hi i 1 one_ne_zero
  have hf₀ : g f ≠ 0 := by
    apply (map_ne_zero_iff g hi).mpr
    simp [f,normalizedProjectionDenominator]
  let := isDomain_projectionSourceChart g i 1 hf₀
  let Y := Spec (CommRingCat.of (projectionSourceChart g i 1))
  have hdim := topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
    (Proj.toSpecCoeff H) j.isOpenEmbedding
  change topologicalKrullDim Y = topologicalKrullDim (Proj H) at hdim
  rw [← hdim,topologicalKrullDim_Spec]
  simpa only [Nat.card_fin] using
    (TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
      (projectionChartCoordinateHom g i 1 one_ne_zero) hinj hfin.to_isIntegral)

end GonalityDensity

#print axioms GonalityDensity.exists_finite_cone_equations
#print axioms GonalityDensity.range_projectiveConeInclusion
#print axioms GonalityDensity.projectiveCone_dimension_of_normalization
