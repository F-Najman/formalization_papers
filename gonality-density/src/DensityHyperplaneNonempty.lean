import DensityLinearHyperplaneCharts
import DensityNormalizedProjectiveFrames
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Support and nonemptiness of a projective hyperplane cut
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry MvPolynomial Proj HomogeneousLocalization
open Scheme

namespace GonalityDensity

universe u

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ : Type u} [Field K] [Fintype σ]

omit [Fintype σ] in
private theorem coordinate_degree_one (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ K) ∈ MvPolynomial.homogeneousSubmodule σ K 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The complement of the zero scheme of the linear twisting section is the
standard projective open where that homogeneous form does not vanish. -/
theorem notMem_polynomialLinearHyperplaneIdeal_support_iff
    (a : σ → K) (x : Proj (MvPolynomial.homogeneousSubmodule σ K)) :
    x ∉ (polynomialLinearHyperplaneIdeal a).support ↔
      x ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ K) (polynomialLinearForm a) := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule σ K
  let P := Proj 𝒜
  let L := polynomialLinearForm a
  let I := polynomialLinearHyperplaneIdeal a
  have hcover := iSup_basicOpen_eq_top 𝒜 (MvPolynomial.X : σ → MvPolynomial σ K)
    (MvPolynomial.irrelevant_eq_span_X σ K).le
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover.ge (Set.mem_univ x))
  let U := polynomialStandardChart (K := K) i
  let hXi := coordinate_degree_one (K := K) i
  let q := Proj.awayι 𝒜 (MvPolynomial.X i) hXi Nat.one_pos
  let B := Proj.basicOpen 𝒜 (L : MvPolynomial σ K)
  let r := Away.isLocalizationElem hXi L.property
  let φ := Proj.awayToSection 𝒜 (MvPolynomial.X i)
  have hIi : TauCeti.SheafOfModules.IsInvertible
      (R := P.ringCatSheaf) (Proj.twistingSheaf 𝒜 (1 : ℤ)) :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top (𝒜 := 𝒜)
      (MvPolynomial.X : σ → MvPolynomial σ K) (coordinate_degree_one (K := K)) hcover 1
  have hI := homogeneousSectionZeroIdeal_ideal_eq_span 𝒜 (hL := hIi) L hXi
  have he : I.ideal U = Ideal.span {φ r} := by
    refine hI.trans (congrArg (fun s : Away 𝒜 (MvPolynomial.X i) ↦
      Ideal.span (Set.singleton (φ s))) ?_)
    simp only [r, Away.isLocalizationElem, pow_one]
    rfl
  have hfrom : Spec.map φ ≫ q = U.property.fromSpec := by
    have : IsIso U.val.toSpecΓ := by
      change IsIso U.property.isoSpec.hom
      infer_instance
    apply (cancel_epi U.val.toSpecΓ).mp
    calc
      _ = Proj.basicOpenToSpec 𝒜 (MvPolynomial.X i) ≫ q := (Category.assoc _ _ _).symm
      _ = U.val.ι := by
        rw [← Proj.basicOpenIsoSpec_hom 𝒜 _ hXi Nat.one_pos]
        unfold q Proj.awayι
        rw [Iso.hom_inv_id_assoc]
        rfl
      _ = _ := (IsAffineOpen.toSpecΓ_fromSpec U.property).symm
  have hpB : U.property.fromSpec ⁻¹ᵁ B = PrimeSpectrum.basicOpen (φ r) := by
    rw [← hfrom, Scheme.Hom.comp_preimage]
    have hqB : q ⁻¹ᵁ B = PrimeSpectrum.basicOpen r :=
      Proj.awayι_preimage_basicOpen 𝒜 hXi Nat.one_pos L.property Nat.one_pos
    rw [hqB]
    exact PrimeSpectrum.comap_basicOpen φ.hom r
  have hpO := U.property.fromSpec_preimage_basicOpen (φ r)
  let p := U.property.primeIdealOf ⟨x, hi⟩
  have hfromP : U.property.fromSpec p = x := U.property.fromSpec_primeIdealOf ⟨x, hi⟩
  have hxB : x ∈ P.basicOpen (φ r) ↔ x ∈ B := by
    rw [← hfromP]
    change p ∈ U.property.fromSpec ⁻¹ᵁ P.basicOpen (φ r) ↔ p ∈ U.property.fromSpec ⁻¹ᵁ B
    rw [hpO, hpB]
  change x ∉ I.support ↔ x ∈ B
  rw [I.mem_support_iff_of_mem (U := U) hi, he, Scheme.zeroLocus_span,
    Scheme.mem_zeroLocus_iff]
  simpa using hxB

set_option backward.isDefEq.respectTransparency false in
/-- Every genuine hyperplane meets an embedded projective scheme of positive
dimension over a field. -/
theorem nonempty_polynomialLinearHyperplane_subscheme
    {Y : Scheme.{u}} (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K))
    [IsClosedImmersion f] (hY : 0 < topologicalKrullDim Y) (a : σ → K) :
    Nonempty (((polynomialLinearHyperplaneIdeal a).comap f).subscheme) := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule σ K
  let c := f ≫ Proj.toSpecCoeff 𝒜
  let I := (polynomialLinearHyperplaneIdeal a).comap f
  let B := Proj.basicOpen 𝒜 (polynomialLinearForm a)
  by_contra hEmpty
  have hU : f ⁻¹ᵁ B = ⊤ := by
    apply top_unique
    intro x _
    have hx : x ∉ I.support := by
      intro hi
      change x ∈ (I.support : Set Y) at hi
      rw [← I.range_subschemeι] at hi
      obtain ⟨y, _⟩ := hi
      exact hEmpty ⟨y⟩
    change f x ∈ B
    apply (notMem_polynomialLinearHyperplaneIdeal_support_iff a (f x)).mp
    change x ∉ ((polynomialLinearHyperplaneIdeal a).support.preimage f.continuous)
    rw [← IdealSheafData.support_comap]
    exact hx
  have hB := Proj.isAffineOpen_basicOpen 𝒜 (polynomialLinearForm a : MvPolynomial σ K)
    (polynomialLinearForm a).property Nat.one_pos
  have hOpenAff : IsAffineOpen (⊤ : Y.Opens) := hU ▸ hB.preimage f
  have : IsAffine ((⊤ : Y.Opens).toScheme) := hOpenAff
  have hAff : IsAffine Y := IsAffine.of_isIso (Scheme.topIso Y).inv
  let : Y.Over (Spec (.of K)) := ⟨c⟩
  have : f.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : Y.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K f
  have hp : IsProper (Y ↘ Spec (.of K)) := inferInstance
  have hc : IsProper c := hp
  have hInt : IsIntegralHom c :=
    IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  have hfin : IsFinite c := (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType c).mpr
    ⟨hInt, inferInstance⟩
  have hd := c.topologicalKrullDim_le
  exact hY.not_ge (hd.trans (topologicalKrullDim_zero_of_discreteTopology _))

end

end GonalityDensity

#print axioms GonalityDensity.notMem_polynomialLinearHyperplaneIdeal_support_iff
#print axioms GonalityDensity.nonempty_polynomialLinearHyperplane_subscheme
