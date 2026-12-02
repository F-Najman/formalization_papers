import DensityMordellLangProjectiveCoordinates
import Mathlib.RingTheory.Nullstellensatz

/-! # Homogeneous equations of the image of a closed immersion -/

open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial

namespace GonalityDensity

universe u

noncomputable section

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {ι : Type u}

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "PGrad" => MvPolynomial.homogeneousSubmodule ι k
local notation "PProj" => Proj PGrad

private abbrev polynomialCoordinatesEval (a : ι → L) : MvPolynomial ι k →+* L :=
  (aeval a).toRingHom

private theorem map_irrelevant_polynomialCoordinatesEval_eq_top (a : ι → L) (ha : a ≠ 0) :
    (HomogeneousIdeal.irrelevant PGrad).toIdeal.map (polynomialCoordinatesEval (k := k) a) = ⊤ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  have hx : (X i : MvPolynomial ι k) ∈ (HomogeneousIdeal.irrelevant PGrad).toIdeal := by
    rw [irrelevant_eq_span_X]
    exact Ideal.subset_span (Set.mem_range_self i)
  refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem (polynomialCoordinatesEval a) hx) ?_
  simpa using isUnit_iff_ne_zero.mpr hi

/-- The projective scheme point with coordinates in an extension field, viewed over the ground
field of the polynomial equations. -/
def polynomialProjectivePointOver (a : ι → L) (ha : a ≠ 0) :
    Spec (.of L) ⟶ PProj :=
  Proj.fromOfGlobalSections PGrad
    ((Scheme.ΓSpecIso (.of L)).inv.hom.comp (polynomialCoordinatesEval a))
    (by rw [← Ideal.map_map, map_irrelevant_polynomialCoordinatesEval_eq_top a ha, Ideal.map_top])

@[simp]
theorem polynomialProjectivePointOver_self (a : ι → k) (ha : a ≠ 0) :
    polynomialProjectivePointOver (k := k) a ha = polynomialProjectivePoint a ha := by
  unfold polynomialProjectivePointOver polynomialProjectivePoint
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem polynomialProjectivePointOver_mem_basicOpen_iff (a : ι → L) (ha : a ≠ 0)
    {d : ℕ} (hd : 0 < d) {f : MvPolynomial ι k} (hf : f ∈ PGrad d) :
    polynomialProjectivePointOver a ha (IsLocalRing.closedPoint L) ∈ Proj.basicOpen PGrad f ↔
      aeval a f ≠ 0 := by
  change IsLocalRing.closedPoint L ∈
    (polynomialProjectivePointOver a ha ⁻¹ᵁ Proj.basicOpen PGrad f) ↔ _
  unfold polynomialProjectivePointOver
  rw [Proj.fromOfGlobalSections_preimage_basicOpen PGrad _ _ hd hf]
  change _ ∈ (Spec (.of L)).basicOpen ((Scheme.ΓSpecIso (.of L)).inv.hom (aeval a f)) ↔ _
  by_cases h : aeval a f = 0
  · simp [h]
  · rw [Scheme.basicOpen_of_isUnit _ ((isUnit_iff_ne_zero.mpr h).map
      (Scheme.ΓSpecIso (.of L)).inv.hom)]
    simp [h]

set_option backward.isDefEq.respectTransparency false in
private theorem mem_asHomogeneousIdeal_polynomialProjectivePointOver_iff (a : ι → L)
    (ha : a ≠ 0) {d : ℕ} {f : MvPolynomial ι k} (hf : f ∈ PGrad d) :
    f ∈ (polynomialProjectivePointOver a ha (IsLocalRing.closedPoint L)).asHomogeneousIdeal ↔
      aeval a f = 0 := by
  let x : ProjectiveSpectrum PGrad := polynomialProjectivePointOver (k := k) a ha (IsLocalRing.closedPoint L)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  change a i ≠ 0 at hi
  have hXi : (X i : MvPolynomial ι k) ∈ PGrad 1 :=
    (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k i)
  have hXd : X i ∉ x.asHomogeneousIdeal := by
    change x ∈ Proj.basicOpen PGrad (X i)
    exact (polynomialProjectivePointOver_mem_basicOpen_iff a ha one_pos hXi).mpr (by simpa using hi)
  have hfXi : f * X i ∈ PGrad (d + 1) := SetLike.mul_mem_graded hf hXi
  have he : f * X i ∈ x.asHomogeneousIdeal ↔ aeval a (f * X i) = 0 := by
    have h := polynomialProjectivePointOver_mem_basicOpen_iff a ha (Nat.zero_lt_succ d) hfXi
    change f * X i ∉ x.asHomogeneousIdeal ↔ _ at h
    simpa only [not_not] using not_congr h
  rw [map_mul, aeval_X, mul_eq_zero, or_iff_left hi] at he
  refine ⟨fun h ↦ he.mp (x.asHomogeneousIdeal.toIdeal.mul_mem_right _ h), fun h ↦ ?_⟩
  exact (x.isPrime.mem_or_mem (he.mpr h)).resolve_right hXd

/-- Evaluation of a homogeneous form detects membership in the point's
homogeneous prime, including forms of degree zero. -/
theorem homogeneousForm_mem_pointPrime_iff (a : ι → L) (ha : a ≠ 0)
    {d : ℕ} {f : MvPolynomial ι k} (hf : f.IsHomogeneous d) :
    f ∈ (polynomialProjectivePointOver a ha (IsLocalRing.closedPoint L)).asHomogeneousIdeal.toIdeal ↔
      aeval a f = 0 :=
  mem_asHomogeneousIdeal_polynomialProjectivePointOver_iff a ha ((mem_homogeneousSubmodule _ _).mpr hf)

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero vector solves all the equations of a homogeneous ideal exactly when its projective
scheme point belongs to the corresponding projective zero locus. -/
theorem mem_polynomialZeroLocus_iff_mem_projectiveZeroLocus
    (I : HomogeneousIdeal PGrad) (a : ι → L) (ha : a ≠ 0) :
    a ∈ MvPolynomial.zeroLocus L I.toIdeal ↔
      polynomialProjectivePointOver a ha (IsLocalRing.closedPoint L) ∈
        ProjectiveSpectrum.zeroLocus PGrad (I : Set (MvPolynomial ι k)) := by
  classical
  let x : ProjectiveSpectrum PGrad := polynomialProjectivePointOver (k := k) a ha (IsLocalRing.closedPoint L)
  rw [ProjectiveSpectrum.mem_zeroLocus PGrad]
  constructor
  · intro h f hf
    apply x.asHomogeneousIdeal.isHomogeneous.mem_iff.mpr
    intro d
    exact (mem_asHomogeneousIdeal_polynomialProjectivePointOver_iff a ha
      (DirectSum.decompose PGrad f d).property).mpr
      (h _ (I.isHomogeneous.mem_iff.mp hf d))
  · intro h f hf
    rw [← DirectSum.sum_support_decompose PGrad f, map_sum]
    apply Finset.sum_eq_zero
    intro d _
    exact (mem_asHomogeneousIdeal_polynomialProjectivePointOver_iff a ha
      (DirectSum.decompose PGrad f d).property).mp (h (I.isHomogeneous.mem_iff.mp hf d))

/-- Nonzero affine-cone coordinates satisfy the homogeneous equations of a closed set precisely
when the corresponding projective point is in that set. -/
theorem mem_polynomial_vanishingIdeal_iff
    {Z : Set (ProjectiveSpectrum PGrad)} (hZ : IsClosed Z) (a : ι → L) (ha : a ≠ 0) :
    a ∈ MvPolynomial.zeroLocus L (ProjectiveSpectrum.vanishingIdeal Z).toIdeal ↔
      polynomialProjectivePointOver a ha (IsLocalRing.closedPoint L) ∈ Z := by
  rw [mem_polynomialZeroLocus_iff_mem_projectiveZeroLocus,
    ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure, hZ.closure_eq]

#print axioms polynomialProjectivePointOver_self
#print axioms mem_polynomial_vanishingIdeal_iff

end
end GonalityDensity
