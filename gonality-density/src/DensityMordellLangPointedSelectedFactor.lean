import DensityMordellLangPointedDescentFactor
import DensityMordellLangSelectedFactorCharts
import DensityMordellLangAffineChartGenericPoint
import DensityMordellLangProjectiveZeroLocus

/-! # The selected cone and charts of the actual pointed descent factor -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TopologicalSpace
open MvPolynomial Finset Height

namespace GonalityDensity

universe u

variable {k σ : Type u} [Field k] [NumberField k] [Fintype σ] {N : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "G" => homogeneousSubmodule σ k
local notation "S" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option Elab.async false

variable {idx : Fin (N+1) ≃ σ} {Ambient : Over (Spec (CommRingCat.of k))}
  {i : Ambient.left ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)}
  {x : Spec (CommRingCat.of k) ⟶ Ambient.left}

/-- The retained cone prime is the image of the generic point of the
actual integral factor, including after any of the cut steps. -/
theorem PointedProjectiveFactor.projectiveGeneric_eq [IsClosedImmersion i]
    (v : PointedProjectiveFactor (k := k) idx Ambient i x) :
    letI : IsIntegral v.Y.left := v.integral
    ((v.incl.left ≫ i) (genericPoint v.Y.left) : ProjectiveSpectrum G) = v.p := by
  let : IsClosedImmersion v.incl.left := v.closed
  let : IsIntegral v.Y.left := v.integral
  let j := v.incl.left ≫ i
  have hh := (genericPoint_spec v.Y.left).image j.continuous
  rw [Set.image_univ,j.isClosedEmbedding.isClosed_range.closure_eq,v.image] at hh
  exact hh.eq isGenericPoint_closure

/-- The state equations indexed in the universe of the arithmetic matrix. -/
noncomputable def PointedProjectiveFactor.liftedEquations
    (v : PointedProjectiveFactor (k := k) idx Ambient i x) : ULift.{u} (Fin v.m) → MvPolynomial σ k :=
  fun j => v.equations j.down

theorem PointedProjectiveFactor.range_liftedEquations (v : PointedProjectiveFactor (k := k) idx Ambient i x) :
    Set.range v.liftedEquations = Set.range v.equations := by
  ext f
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j.down,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨⟨j⟩,rfl⟩

theorem PointedProjectiveFactor.sum_logHeight_liftedEquations (v : PointedProjectiveFactor (k := k) idx Ambient i x) :
    ∑ j, (v.liftedEquations j).logHeight = ∑ j, (v.equations j).logHeight :=
  Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl

/-- Both cone dimensions and membership in the actual generic prime are
computed from the bounded pure presentation carried by the state. -/
theorem PointedProjectiveFactor.auxiliary_cone_shape [IsClosedImmersion i]
    (v : PointedProjectiveFactor (k := k) idx Ambient i x) :
    letI : IsIntegral v.Y.left := v.integral
    let T := Ideal.span (Set.range v.equations)
    let p := ((v.incl.left ≫ i) (genericPoint v.Y.left) : ProjectiveSpectrum G).asHomogeneousIdeal.toIdeal
    ringKrullDim (MvPolynomial σ k ⧸ T) = v.dim+1 ∧
    T ≤ p ∧ ringKrullDim (MvPolynomial σ k ⧸ p) = v.dim+1 := by
  intro T p
  have hdim (q : Ideal (MvPolynomial σ k)) (hq : q ∈ T.minimalPrimes) :
      ringKrullDim (MvPolynomial σ k ⧸ q) = v.dim+1 := by
    let : q.IsPrime := hq.isPrime
    exact cone_dimension_of_height q (v.pure_height q hq) v.codimension
  have hp : p = v.p.asHomogeneousIdeal.toIdeal := by
    dsimp only [p]
    rw [v.projectiveGeneric_eq]
  rw [hp]
  exact ⟨cone_dimension_of_pure_minimalPrimes T _ v.minimal hdim,
    v.minimal.le, hdim _ v.minimal⟩

/-- The projective representative of the fixed rational point solves
every equation of each retained cone prime. -/
theorem PointedProjectiveFactor.coneEvaluation_vanishing
    (v : PointedProjectiveFactor (k := k) idx Ambient i x) (a : σ → k) (ha : a ≠ 0)
    (hrep : polynomialProjectivePointOver (k := k) a ha = x ≫ i) :
    ∀ f ∈ v.p.asHomogeneousIdeal.toIdeal, eval a f = 0 := by
  have hmem : polynomialProjectivePointOver (k := k) a ha (IsLocalRing.closedPoint k) ∈
      closure ({v.p} : Set (Proj G)) := by
    rw [hrep,← v.image]
    refine ⟨v.y (IsLocalRing.closedPoint k),?_⟩
    change (v.y ≫ v.incl.left ≫ i) (IsLocalRing.closedPoint k) = _
    rw [← Category.assoc,v.lift_point]
  have hle := (ProjectiveSpectrum.le_iff_mem_closure G _ _).mpr hmem
  apply (mem_polynomialZeroLocus_iff_mem_projectiveZeroLocus v.p.asHomogeneousIdeal a ha).mpr
  rw [ProjectiveSpectrum.mem_zeroLocus G]
  exact hle

/-- The canonical quotient model is identified with the actual factor over
the ground field, using its original closed embedding. -/
theorem PointedProjectiveFactor.exists_canonical_over_iso
    (v : PointedProjectiveFactor (k := k) idx Ambient i x) (hi : i ≫ Proj.toSpecCoeff G = Ambient.hom) :
    Nonempty (v.Y ≅ Over.mk (Proj.toSpecCoeff v.p.asHomogeneousIdeal.quotientGrading)) := by
  obtain ⟨a,ha⟩ := v.canonical
  have hh : a.hom ≫ v.Y.hom = Proj.toSpecCoeff v.p.asHomogeneousIdeal.quotientGrading := by
    calc
      _ = (a.hom ≫ v.incl.left ≫ i) ≫ Proj.toSpecCoeff G := by
        simp only [Category.assoc,hi,Over.w]
      _ = _ := by rw [ha,projectiveConeInclusion_over]
  exact ⟨(Over.isoMk a hh).symm⟩

/-- Good selected chart data give geometric integrality of the actual
descended factor, with its own structural morphism. -/
theorem PointedProjectiveFactor.geometricallyIntegral_of_good_chart
    (v : PointedProjectiveFactor (k := k) idx Ambient i x) (hi : i ≫ Proj.toSpecCoeff G = Ambient.hom)
    (a : σ → k) (ha : a ≠ 0) (hrep : polynomialProjectivePointOver (k := k) a ha = x ≫ i)
    (B L : ℕ) (C : ℝ)
    (hGood : SelectedFactorGood (n := v.dim) v.liftedEquations v.p.asHomogeneousIdeal a
      (v.coneEvaluation_vanishing a ha hrep) (∑ j, (v.equations j).logHeight) B L C) :
    GeometricallyIntegral v.Y.hom := by
  obtain ⟨e⟩ := v.exists_canonical_over_iso hi
  exact selectedFactorGood_geometricallyIntegral_of_modelIso _ _ _ _ _ _ _ _ hGood _ e

/-- Evaluation on the unchanged rational representative yields the ideal
membership required to carry out the next pointed cut. -/
theorem PointedProjectiveFactor.cut_mem_retained_rational_point
    (v : PointedProjectiveFactor (k := k) idx Ambient i x) (a : σ → k) (ha : a ≠ 0)
    (hrep : polynomialProjectivePointOver (k := k) a ha = x ≫ i)
    {Q : MvPolynomial σ k} {d : ℕ} (hQ : Q.IsHomogeneous d) (hvan : eval a Q = 0) :
    Q ∈ (i (x (IsLocalRing.closedPoint k)) : ProjectiveSpectrum G).asHomogeneousIdeal := by
  have hh := (homogeneousForm_mem_pointPrime_iff a ha hQ).mpr hvan
  rw [hrep] at hh
  exact hh

#print axioms PointedProjectiveFactor.auxiliary_cone_shape
#print axioms PointedProjectiveFactor.coneEvaluation_vanishing
#print axioms PointedProjectiveFactor.geometricallyIntegral_of_good_chart
#print axioms PointedProjectiveFactor.cut_mem_retained_rational_point

end GonalityDensity
