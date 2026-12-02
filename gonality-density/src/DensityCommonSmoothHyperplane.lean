import DensitySmoothEmbeddedHyperplane
import DensityCommonSliceAvoidance
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Smooth hyperplane cuts with simultaneous component avoidance
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open TauCeti TauCeti.AlgebraicGeometry MvPolynomial Proj HomogeneousLocalization
open Scheme

namespace GonalityDensity

universe u v

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ : Type u} [Field K] [Fintype σ] {Y : Scheme.{u}}

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- At every scheme point of a closed projective embedding, a nonzero polynomial
over the coefficient field vanishes on all hyperplanes containing that point.
The point may be a generic point with nontrivial residue field. -/
theorem exists_hyperplane_avoidance_polynomial_at_point
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion f] (x : Y) :
    ∃ Q : MvPolynomial σ K, Q ≠ 0 ∧ ∀ a : σ → K,
      eval a Q ≠ 0 → x ∉ ((polynomialLinearHyperplaneIdeal a).comap f).support := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule σ K
  let g := f ≫ Proj.toSpecCoeff 𝒜
  have hcov := iSup_basicOpen_eq_top 𝒜 (MvPolynomial.X : σ → MvPolynomial σ K)
    (MvPolynomial.irrelevant_eq_span_X σ K).le
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov.ge (Set.mem_univ (f x)))
  let U := polynomialPreimageChart i f
  have hx : x ∈ U.val := hi
  let R := Γ(Y, U)
  let : Algebra K R := (chartCoefficientMap g U).toAlgebra
  let p := (U.property.primeIdealOf ⟨x, hx⟩).asIdeal
  let ρ : R →ₐ[K] R ⧸ p := IsScalarTower.toAlgHom K R (R ⧸ p)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := R ⧸ p))
  let ell := ℓ.comp ρ.toLinearMap
  let t : σ → R := normalizedChartCoordinate i f U le_rfl
  have ht : t i = 1 := by
    simp [t, normalizedChartCoordinate, TauCeti.MvPolynomial.awayXRatio_self]
  let Q : MvPolynomial σ K := ∑ j, C (ell (t j)) * X j
  have hQ : Q ≠ 0 := by
    intro h
    have he := congrArg (MvPolynomial.eval ((fun j : σ ↦ if j = i then (1 : K) else 0))) h
    change MvPolynomial.eval ((fun j : σ ↦ if j = i then (1 : K) else 0)) Q = 0 at he
    have he' : (∑ j, ell (t j) * (fun j : σ ↦ if j = i then (1 : K) else 0) j) = 0 := by
      simpa only [Q, map_sum, map_mul, eval_C, eval_X] using he
    rw [Finset.sum_eq_single i] at he'
    · simp [ht, ell, hℓ] at he'
    · intro j _ hji
      simp [hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  refine ⟨Q, hQ, fun a ha hxs ↦ ?_⟩
  let q : R := ∑ j, algebraMap K R (a j) * t j
  let I := (polynomialLinearHyperplaneIdeal a).comap f
  have hI := polynomialLinearHyperplaneIdeal_comap_ideal_eq_span a i f U le_rfl
  change I.ideal U = Ideal.span (Set.singleton (∑ j, normalizedChartRingMap i f U le_rfl
    (algebraMap K _ (a j)) * t j)) at hI
  simp_rw [normalizedChartRingMap_algebraMap] at hI
  change I.ideal U = Ideal.span ({q} : Set R) at hI
  have hmem : q ∈ I.ideal U := hI.symm ▸ Ideal.subset_span (Set.mem_singleton q)
  have hqp : q ∈ p := by
    by_contra hqp
    have hz := (I.mem_support_iff_of_mem (U := U) hx).mp hxs
    have hbasic := (U.property.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩ q).2 hqp
    exact (Y.mem_zeroLocus_iff _ x).mp hz q hmem hbasic
  have hρ : ρ q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hqp
  have hval : eval a Q = ell q := by
    simp only [Q, q, map_sum, map_mul, eval_C, eval_X]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  apply ha
  rw [hval]
  change ℓ (ρ q) = 0
  rw [hρ, map_zero]

/-- One nonzero coefficient polynomial enforces simultaneous avoidance of any
finite set of scheme points by the same hyperplane. -/
theorem exists_hyperplane_avoidance_polynomial_for_finite_points
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion f]
    (T : Set Y) (hT : T.Finite) :
    ∃ Q : MvPolynomial σ K, Q ≠ 0 ∧ ∀ a : σ → K,
      eval a Q ≠ 0 → ∀ x ∈ T, x ∉ ((polynomialLinearHyperplaneIdeal a).comap f).support := by
  classical
  let : Fintype T := hT.fintype
  choose Q hQ ha using fun x : T ↦ exists_hyperplane_avoidance_polynomial_at_point f x.val
  refine ⟨∏ x : T, Q x, Finset.prod_ne_zero_iff.mpr (fun x _ ↦ hQ x), ?_⟩
  intro a hprod x hx
  rw [map_prod] at hprod
  exact ha ⟨x, hx⟩ a (Finset.prod_ne_zero_iff.mp hprod _ (Finset.mem_univ _))

set_option maxHeartbeats 800000 in
/-- A genuine smooth projective Cartier hyperplane simultaneously lowers the
dimension of every nonempty member of a finite family of closed subsets. The
same coefficients can avoid the zeros of any further nonzero polynomial. -/
theorem exists_smooth_cartier_hyperplane_simultaneous_dimension_drop
    [DecidableEq σ] [PerfectField K] [Infinite K] [IsIntegral Y] [NoetherianSpace Y]
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion f]
    [Smooth (f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K))]
    {ι : Type v} [Finite ι] (Z : ι → Set Y) (hZ : ∀ i, IsClosed (Z i))
    (hdim : ∀ i, topologicalKrullDim (Z i) ≠ ⊤)
    (Q : MvPolynomial σ K) (hQ : Q ≠ 0) :
    ∃ a : σ → K, eval a Q ≠ 0 ∧
      let I := (polynomialLinearHyperplaneIdeal a).comap f
      I.IsEffectiveCartier ∧
        (∀ i, Nonempty (Z i) →
          topologicalKrullDim ↥((Subtype.val : Z i → Y) ⁻¹' (I.support : Set Y)) <
            topologicalKrullDim (Z i)) ∧
        letI : I.subscheme.Over (Spec (.of K)) :=
          ⟨I.subschemeι ≫ f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K)⟩
        I.subscheme.IsProjectiveOver K ∧ Smooth (I.subscheme ↘ Spec (.of K)) := by
  classical
  let T : Set Y := ⋃ i, Subtype.val '' genericPoints (Z i)
  have hT : T.Finite := Set.finite_iUnion fun i ↦ by
    have : QuasiSober (Z i) := (hZ i).isClosedEmbedding_subtypeVal.quasiSober
    exact (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).image _
  obtain ⟨P, hP, hAvoid⟩ := exists_hyperplane_avoidance_polynomial_for_finite_points f T hT
  obtain ⟨a, ha, hI, hPcut⟩ := exists_smooth_cartier_hyperplane_of_projective_embedding f (Q * P)
    (mul_ne_zero hQ hP)
  rw [map_mul, mul_ne_zero_iff] at ha
  refine ⟨a, ha.1, hI, fun i hi ↦ ?_, hPcut⟩
  let I := (polynomialLinearHyperplaneIdeal a).comap f
  let : Nonempty (Z i) := hi
  have : QuasiSober (Z i) := (hZ i).isClosedEmbedding_subtypeVal.quasiSober
  let U : Set (Z i) := (Subtype.val : Z i → Y) ⁻¹' (I.support : Set Y)ᶜ
  have hU : IsOpen U := I.support.isClosed.isOpen_compl.preimage continuous_subtypeVal
  have hDense : Dense U := (dense_iff_closure_eq.mpr genericPoints.closure).mono (fun x hx ↦
    hAvoid a ha.2 x.val (Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩))
  have hc : Uᶜ = ((Subtype.val : Z i → Y) ⁻¹' (I.support : Set Y)) := by
    dsimp only [U]
    rw [Set.preimage_compl, compl_compl]
  change topologicalKrullDim ↥((Subtype.val : Z i → Y) ⁻¹' (I.support : Set Y)) < _
  rw [← hc]
  exact hU.topologicalKrullDim_compl_lt hDense (hdim i)

end

end GonalityDensity

#print axioms GonalityDensity.exists_hyperplane_avoidance_polynomial_at_point
#print axioms GonalityDensity.exists_hyperplane_avoidance_polynomial_for_finite_points
#print axioms GonalityDensity.exists_smooth_cartier_hyperplane_simultaneous_dimension_drop
