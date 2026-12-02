import DensityNormalizedProjectiveFrames
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.RingTheory.Kaehler.FormallyEtale

/-!
# Domain charts for smooth embedded schemes with several components
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry MvPolynomial Proj KaehlerDifferential

namespace GonalityDensity

universe u

noncomputable section

open Scheme

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- Every point of a smooth scheme over a field belongs to an integral open subscheme. -/
theorem exists_integral_open_neighborhood_of_smooth
    {K : Type u} [Field K] {Y : Scheme.{u}} (c : Y ⟶ Spec (.of K)) [Smooth c] (y : Y) :
    ∃ U : Y.Opens, y ∈ U ∧ IsIntegral U.toScheme := by
  have hNoeth : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian c
  have hreg (x : Y) : IsRegularLocalRing (Y.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth c x
  have hdom (x : Y) : IsDomain (Y.presheaf.stalk x) := by infer_instance
  have hred : IsReduced Y := isReduced_of_isReduced_stalk Y
  have hy : y ∈ ⋃₀ irreducibleComponents Y := by rw [sUnion_irreducibleComponents]; trivial
  obtain ⟨Z, hZ, hyZ⟩ := Set.mem_sUnion.mp hy
  have hOpen := TauCeti.AlgebraicGeometry.isOpen_of_mem_irreducibleComponents_of_unique_minimalPrime_stalk
    (fun x ↦ by infer_instance : ∀ x : Y, Unique (minimalPrimes (Y.presheaf.stalk x))) hZ
  let U : Y.Opens := ⟨Z, hOpen⟩
  have hIrr : IrreducibleSpace U.toScheme := Subtype.irreducibleSpace hZ.1
  exact ⟨U, hyZ, isIntegral_of_irreducibleSpace_of_isReduced U.toScheme⟩

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A normalized projective differential frame can be chosen on an affine
domain chart around every point of a smooth scheme, regardless of global
connectedness. -/
theorem exists_projective_coordinate_differential_domain_chart
    {K σ : Type u} [Field K] [DecidableEq σ] {Y : Scheme.{u}}
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion f]
    [Smooth (f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K))] (y : Y) :
    ∃ (i : σ) (W : Y.affineOpens) (hW : W.val ≤ f ⁻¹ᵁ (polynomialStandardChart i).val),
      y ∈ W.val ∧ IsDomain Γ(Y, W) ∧ ∃ (n : ℕ) (j : Fin n ↪ {j : σ // j ≠ i}),
      letI : Algebra K Γ(Y, W) :=
        (chartCoefficientMap (f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K)) W).toAlgebra
      ∃ b : Module.Basis (Fin n) Γ(Y, W) Ω[Γ(Y, W)⁄K], ∀ ℓ,
        b ℓ = D K Γ(Y, W) (normalizedChartCoordinate i f W hW (j ℓ)) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule σ K
  let c := f ≫ Proj.toSpecCoeff 𝒜
  obtain ⟨U, hyU, hU⟩ := exists_integral_open_neighborhood_of_smooth c y
  obtain ⟨i, V, hV, hyV, n, j, b, hb⟩ := exists_projective_coordinate_differential_chart f y
  obtain ⟨r, hrU, hyr⟩ := V.property.exists_basicOpen_le ⟨y, hyU⟩ hyV
  let W : Y.affineOpens := ⟨Y.basicOpen r, V.property.basicOpen r⟩
  let hWV : W.val ≤ V.val := Y.basicOpen_le r
  have hyW : Nonempty W.val.toScheme := ⟨⟨y, hyr⟩⟩
  have hIntW : IsIntegral W.val.toScheme := isIntegral_of_isOpenImmersion (Y.homOfLE hrU)
  have hDomain : IsDomain Γ(Y, W) :=
    W.val.topIso.commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain _
  let ρ := (Y.presheaf.map (homOfLE hWV).op).hom
  let : Algebra Γ(Y, V) Γ(Y, W) := ρ.toAlgebra
  let : Algebra K Γ(Y, V) := (chartCoefficientMap c V).toAlgebra
  let : Algebra K Γ(Y, W) := (chartCoefficientMap c W).toAlgebra
  have hTower : IsScalarTower K Γ(Y, V) Γ(Y, W) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change chartCoefficientMap c W a = ρ (chartCoefficientMap c V a)
    have hc : ((Scheme.ΓSpecIso (.of K)).inv ≫ c.appLE ⊤ V.val le_top) ≫
        Y.presheaf.map (homOfLE hWV).op =
        (Scheme.ΓSpecIso (.of K)).inv ≫ c.appLE ⊤ W.val le_top := by
      rw [Category.assoc, Scheme.Hom.appLE_map]
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) a).symm
  have hLoc : IsLocalization.Away r Γ(Y, W) := V.property.isLocalization_basicOpen r
  have hEtale : Algebra.FormallyEtale Γ(Y, V) Γ(Y, W) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r)
  let b' := TauCeti.kaehlerBasisOfFormallyEtale K Γ(Y, V) Γ(Y, W) b
  refine ⟨i, W, hWV.trans hV, hyr, hDomain, n, j, b', fun ℓ ↦ ?_⟩
  rw [TauCeti.kaehlerBasisOfFormallyEtale_apply, hb]
  simp only [KaehlerDifferential.map_D]
  congr 1
  unfold normalizedChartCoordinate normalizedChartRingMap
  change ρ (((f.appLE (polynomialStandardChart i).val V.val hV).hom)
    ((Proj.awayToSection 𝒜 (MvPolynomial.X i)).hom (TauCeti.MvPolynomial.awayXRatio i (j ℓ)))) = _
  unfold ρ
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  rfl

end

end GonalityDensity

#print axioms GonalityDensity.exists_integral_open_neighborhood_of_smooth
#print axioms GonalityDensity.exists_projective_coordinate_differential_domain_chart
