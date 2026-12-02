import DensityHyperplaneNonempty
import DensityPolynomialHyperplaneClass
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! # A polarization on the geometric parameter descended from the ground field -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry Proj
open Scheme Scheme.IdealSheafData AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace GonalityDensity

universe u

noncomputable section

set_option maxHeartbeats 1400000
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k K σ : Type u} [Field k] [Field K] [Algebra k K]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule σ k
local notation "ℬ" => MvPolynomial.homogeneousSubmodule σ K
local notation "g" => Spec.algebraMap k K

private def polynomialCoefficientMap :
    𝒜 →+*ᵍ ℬ :=
  ⟨MvPolynomial.map (algebraMap k K), fun {n p} hp ↦
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (((MvPolynomial.mem_homogeneousSubmodule n p).mp hp).map (algebraMap k K))⟩

private theorem polynomialCoefficientMap_scalar (r : k) :
    (polynomialCoefficientMap (k := k) (K := K) (σ := σ)) (algebraMap k (MvPolynomial σ k) r) =
      algebraMap k (MvPolynomial σ K) r := by
  change MvPolynomial.map (algebraMap k K) (algebraMap k (MvPolynomial σ k) r) = _
  rw [IsScalarTower.algebraMap_apply k K (MvPolynomial σ K),
    MvPolynomial.algebraMap_eq, MvPolynomial.map_C, MvPolynomial.algebraMap_eq]

private theorem polynomialCoefficientMap_isBaseChange :
    IsBaseChange K (AlgHom.mk (polynomialCoefficientMap (k := k) (K := K) (σ := σ)).toRingHom
      (polynomialCoefficientMap_scalar (k := k) (K := K) (σ := σ))).toLinearMap := by
  refine IsBaseChange.of_equiv (MvPolynomial.algebraTensorAlgEquiv k K).toLinearEquiv ?_
  intro p
  change MvPolynomial.algebraTensorAlgEquiv k K ((1 : K) ⊗ₜ[k] p) =
    MvPolynomial.map (algebraMap k K) p
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]

private theorem irrelevant_le_polynomialCoefficientMap :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map
      (polynomialCoefficientMap (k := k) (K := K) (σ := σ)) :=
  HomogeneousIdeal.irrelevant_le_map_of_isBaseChange 𝒜
    (polynomialCoefficientMap (k := k) (K := K) (σ := σ))
    (polynomialCoefficientMap_scalar (k := k) (K := K) (σ := σ))
    (polynomialCoefficientMap_isBaseChange (k := k) (K := K) (σ := σ))

/-- The coefficient projection from polynomial projective space over the extension field. -/
def polynomialCoefficientProjection : Proj ℬ ⟶ Proj 𝒜 :=
  Proj.map (polynomialCoefficientMap (k := k) (K := K) (σ := σ))
    (irrelevant_le_polynomialCoefficientMap (k := k) (K := K) (σ := σ))

/-- The coefficient projection of polynomial projective space is the scheme base change. -/
theorem isPullback_polynomialCoefficientProjection :
    IsPullback (polynomialCoefficientProjection (σ := σ))
      (Proj.toSpecCoeff ℬ) (Proj.toSpecCoeff 𝒜) g :=
  Proj.isPullback_map_of_isBaseChange 𝒜
    (polynomialCoefficientMap (k := k) (K := K) (σ := σ))
    (polynomialCoefficientMap_scalar (k := k) (K := K) (σ := σ))
    (polynomialCoefficientMap_isBaseChange (k := k) (K := K) (σ := σ))

private theorem polynomialCoordinate_mem_one (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ k) ∈ 𝒜 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X k i)

/-- The class of the degree-one twisting sheaf is preserved by coefficient extension. -/
theorem polynomialCoefficientProjection_pullback_twistingLine :
    LineBundleClass.pullback (polynomialCoefficientProjection (k := k) (K := K) (σ := σ))
      (LineBundleClass.mk (polynomialTwistingLine k σ)) =
    LineBundleClass.mk (polynomialTwistingLine K σ) := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨Proj.pullbackTwistingSheafIso
    (polynomialCoefficientMap (k := k) (K := K) (σ := σ))
    (irrelevant_le_polynomialCoefficientMap (k := k) (K := K) (σ := σ))
    (MvPolynomial.X : σ → MvPolynomial σ k) polynomialCoordinate_mem_one
    (Proj.iSup_basicOpen_eq_top 𝒜 (MvPolynomial.X : σ → MvPolynomial σ k)
      (MvPolynomial.irrelevant_eq_span_X σ k).le) 1⟩

set_option backward.isDefEq.respectTransparency false in
/-- A projective embedding over the ground field has a coordinate hyperplane
whose restriction is an effective Cartier divisor and whose class is `O(1)`. -/
theorem exists_cartier_polynomial_polarization [Fintype σ] [DecidableEq σ]
    {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ Proj 𝒜) :
    ∃ (J : Y.IdealSheafData) (hJ : J.IsEffectiveCartier),
      (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ =
        LineBundleClass.pullback i (LineBundleClass.mk (polynomialTwistingLine k σ)) := by
  let T := polynomialTwistingLine k σ
  have hc := Proj.iSup_basicOpen_eq_top 𝒜 (MvPolynomial.X : σ → MvPolynomial σ k)
    (MvPolynomial.irrelevant_eq_span_X σ k).le
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hc.ge (Set.mem_univ (i (genericPoint Y))))
  let a (l : σ) : k := if l = j then 1 else 0
  have he : (polynomialLinearForm a : MvPolynomial σ k) = MvPolynomial.X j := by
    change ∑ l, MvPolynomial.C (a l) * MvPolynomial.X l = MvPolynomial.X j
    rw [Finset.sum_eq_single j]
    · simp [a]
    · intro l _ hl
      simp [a, hl]
    · simp
  let I := polynomialLinearHyperplaneIdeal a
  have hnot : i (genericPoint Y) ∉ I.support :=
    (notMem_polynomialLinearHyperplaneIdeal_support_iff a _).mpr (he.symm ▸ hj)
  have hIrrel : HomogeneousIdeal.irrelevant 𝒜 ≠ ⊥ := by
    intro h
    have hj' : (MvPolynomial.X j : MvPolynomial σ k) ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
      rw [MvPolynomial.irrelevant_eq_span_X]
      exact Ideal.subset_span ⟨j, rfl⟩
    rw [h] at hj'
    exact MvPolynomial.X_ne_zero j (Ideal.mem_bot.mp hj')
  have : IsIntegral (Proj 𝒜) := Proj.isIntegral_of_isDomain 𝒜 hIrrel
  let s : Γ(T.obj, ⊤) := toTwistingSheaf 𝒜 rfl ⊤ (polynomialLinearForm a)
  let φ : T.dual.obj ⟶ 𝟙_ (Proj 𝒜).Modules := sectionZeroFunctional T s
  have hI : I = φ.imageIdealSheaf := rfl
  have hφ : φ ≠ 0 := by
    intro h0
    have hBot : φ.imageIdealSheaf = ⊥ := by
      apply Scheme.IdealSheafData.ext
      funext U
      rw [Hom.imageIdealSheaf_ideal, Scheme.IdealSheafData.ideal_bot]
      apply le_antisymm _ bot_le
      intro x hx
      obtain ⟨t, rfl⟩ := (Hom.mem_imageIdeal φ).mp hx
      simp [h0]
    apply hnot
    rw [hI, hBot, Scheme.IdealSheafData.support_bot]
    trivial
  have : Mono φ := T.dual.mono_of_ne_zero_to_unit φ hφ
  have hCart : I.IsEffectiveCartier := hI ▸ T.dual.isEffectiveCartier_imageIdealSheaf φ
  have hJ := hCart.comap_of_isIntegral i hnot
  exact ⟨I.comap i, hJ, polynomialLinearHyperplaneIdeal_pullback_class i a hJ⟩

set_option backward.isDefEq.respectTransparency false in
/-- An embedding of an integral parameter over the ground field gives the
actual geometric projective embedding with a ground-field Cartier polarization. -/
theorem exists_descended_cartier_polynomial_polarization [Fintype σ] [DecidableEq σ]
    {Y : Scheme.{u}} [IsIntegral Y] (y : Y ⟶ Spec (.of k))
    (i : Y ⟶ Proj 𝒜) [IsClosedImmersion i] (hi : i ≫ Proj.toSpecCoeff 𝒜 = y) :
    ∃ (j : pullback y g ⟶ Proj ℬ) (_ : IsClosedImmersion j),
      j ≫ Proj.toSpecCoeff ℬ = pullback.snd y g ∧
      ∃ (J : Y.IdealSheafData) (hJ : J.IsEffectiveCartier),
        LineBundleClass.pullback j (LineBundleClass.mk (polynomialTwistingLine K σ)) =
          LineBundleClass.pullback (pullback.fst y g) ((LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹) := by
  let π := polynomialCoefficientProjection (k := k) (K := K) (σ := σ)
  have hProjection := isPullback_polynomialCoefficientProjection (k := k) (K := K) (σ := σ)
  have hComm : (pullback.fst y g ≫ i) ≫ Proj.toSpecCoeff 𝒜 =
      pullback.snd y g ≫ g := by rw [Category.assoc, hi, pullback.condition]
  let j := hProjection.lift (pullback.fst y g ≫ i) (pullback.snd y g) hComm
  have hj₁ : j ≫ π = pullback.fst y g ≫ i := hProjection.lift_fst _ _ _
  have hj₂ : j ≫ Proj.toSpecCoeff ℬ = pullback.snd y g := hProjection.lift_snd _ _ _
  have hPb : IsPullback j (pullback.fst y g) π i := by
    apply IsPullback.of_right _ hj₁ hProjection.flip
    rw [hj₂, hi]
    exact (IsPullback.of_hasPullback y g).flip
  have hj : IsClosedImmersion j :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hPb.flip inferInstance
  obtain ⟨J, hJ, hL⟩ := exists_cartier_polynomial_polarization i
  refine ⟨j, hj, hj₂, J, hJ, ?_⟩
  rw [hL, LineBundleClass.pullback_comp, ← hj₁, ← LineBundleClass.pullback_comp,
    polynomialCoefficientProjection_pullback_twistingLine]

#print axioms isPullback_polynomialCoefficientProjection
#print axioms polynomialCoefficientProjection_pullback_twistingLine
#print axioms exists_cartier_polynomial_polarization
#print axioms exists_descended_cartier_polynomial_polarization

end
end GonalityDensity
