import DensityLinearHyperplaneCharts
import DensityProjectiveCutSmooth
import DensityNormalizedDifferentialCharts
import TauCeti.RingTheory.Kaehler.Basic

/-!
# Coordinate rings of the embedded projective variety
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry MvPolynomial Proj HomogeneousLocalization
open Scheme KaehlerDifferential

namespace GonalityDensity

universe u

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ : Type u} [CommRing K]

/-- The ring map on an affine open induced by the structure map over the
spectrum of the coefficient ring. -/
def chartCoefficientMap {Y : Scheme.{u}}
    (a : Y ⟶ Spec (.of K)) (V : Y.affineOpens) : K →+* Γ(Y, V) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ a.appLE ⊤ V.val le_top).hom

private theorem fromSpec_comp_eq_map_chartCoefficientMap {Y : Scheme.{u}}
    (a : Y ⟶ Spec (.of K)) (V : Y.affineOpens) :
    V.property.fromSpec ≫ a = Spec.map (CommRingCat.ofHom (chartCoefficientMap a V)) := by
  change _ = Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ a.appLE ⊤ V.val le_top)
  rw [Spec.map_comp]
  have h := IsAffineOpen.SpecMap_appLE_fromSpec a (isAffineOpen_top (Spec (.of K)))
    V.property (show V.val ≤ a ⁻¹ᵁ (⊤ : (Spec (.of K)).Opens) from le_top)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h
  exact h.symm

private theorem polynomialCoordinate_mem_homogeneousSubmodule (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ K) ∈ MvPolynomial.homogeneousSubmodule σ K 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i)

/-- The standard projective chart where the indexed coordinate is nonzero. -/
def polynomialStandardChart (i : σ) :
    (Proj (MvPolynomial.homogeneousSubmodule σ K)).affineOpens :=
  ⟨_, Proj.isAffineOpen_basicOpen _ _ (polynomialCoordinate_mem_homogeneousSubmodule i)
    Nat.one_pos⟩

/-- Pull normalized coordinates back to an actual affine chart on an embedded
scheme, using restriction of the scheme morphism. -/
def normalizedChartRingMap (i : σ) {Y : Scheme.{u}}
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) (V : Y.affineOpens)
    (hV : V.val ≤ f ⁻¹ᵁ (polynomialStandardChart i).val) :
    Away (MvPolynomial.homogeneousSubmodule σ K) (MvPolynomial.X i) →+* Γ(Y, V) :=
  ((f.appLE (polynomialStandardChart i).val V.val hV).hom).comp
    ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule σ K) (MvPolynomial.X i)).hom)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem spec_normalizedChartRingMap (i : σ) {Y : Scheme.{u}}
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) (V : Y.affineOpens)
    (hV : V.val ≤ f ⁻¹ᵁ (polynomialStandardChart i).val) :
    Spec.map (CommRingCat.ofHom (normalizedChartRingMap i f V hV)) ≫
        Proj.awayι _ _ (polynomialCoordinate_mem_homogeneousSubmodule i) Nat.one_pos =
      V.property.fromSpec ≫ f := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule σ K
  let U := polynomialStandardChart (K := K) i
  have hU : Spec.map (Proj.awayToSection 𝒜 (MvPolynomial.X i)) ≫
      Proj.awayι 𝒜 _ (polynomialCoordinate_mem_homogeneousSubmodule i) Nat.one_pos =
      U.property.fromSpec := by
    have : IsIso U.val.toSpecΓ := by
      change IsIso U.property.isoSpec.hom
      infer_instance
    apply (cancel_epi U.val.toSpecΓ).mp
    calc
      _ = Proj.basicOpenToSpec 𝒜 (MvPolynomial.X i) ≫ Proj.awayι 𝒜 _
            (polynomialCoordinate_mem_homogeneousSubmodule i) Nat.one_pos := by
        exact (Category.assoc _ _ _).symm
      _ = U.val.ι := by
        rw [← Proj.basicOpenIsoSpec_hom 𝒜 _ (polynomialCoordinate_mem_homogeneousSubmodule i)
          Nat.one_pos, Proj.awayι, Iso.hom_inv_id_assoc]
        rfl
      _ = _ := (IsAffineOpen.toSpecΓ_fromSpec U.property).symm
  change Spec.map (Proj.awayToSection 𝒜 (MvPolynomial.X i) ≫ f.appLE U.val V.val hV) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, hU]
  exact IsAffineOpen.SpecMap_appLE_fromSpec f U.property V.property hV

set_option backward.isDefEq.respectTransparency false in
/-- The scheme-theoretic ring map on any chart over a standard projective open
preserves the structural coefficient map. -/
theorem normalizedChartRingMap_algebraMap (i : σ) {Y : Scheme.{u}}
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) (V : Y.affineOpens)
    (hV : V.val ≤ f ⁻¹ᵁ (polynomialStandardChart i).val) (r : K) :
    normalizedChartRingMap i f V hV (algebraMap K _ r) =
      chartCoefficientMap (f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K)) V r := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule σ K
  have h := spec_normalizedChartRingMap i f V hV
  have h' := congrArg (fun g : Spec Γ(Y, V) ⟶ Proj 𝒜 ↦ g ≫ Proj.toSpecCoeff 𝒜) h
  rw [Category.assoc, Proj.awayι_toSpecCoeff, Category.assoc,
    fromSpec_comp_eq_map_chartCoefficientMap, ← Spec.map_comp] at h'
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h')) r

/-- The preimage of a standard projective chart under a closed immersion
is affine. -/
def polynomialPreimageChart (i : σ) {Y : Scheme.{u}}
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion f] :
    Y.affineOpens :=
  ⟨_, (polynomialStandardChart i).property.preimage f⟩

/-- The normalized coordinates on the preimage of a standard chart under a
closed immersion generate the actual chart's Kähler differentials. -/
theorem span_normalized_differentials_on_closed_chart [DecidableEq σ] (i : σ) {Y : Scheme.{u}}
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion f] :
    let V := polynomialPreimageChart i f
    let θ := normalizedChartRingMap i f V le_rfl
    letI : Algebra K Γ(Y, V) :=
      (chartCoefficientMap (f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K)) V).toAlgebra
    Submodule.span Γ(Y, V) (Set.range (fun j : {j : σ // j ≠ i} ↦
      KaehlerDifferential.D K Γ(Y, V) (θ (TauCeti.MvPolynomial.awayXRatio (R := K) i j)))) = ⊤ := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule σ K
  let U := polynomialStandardChart (K := K) i
  let V := polynomialPreimageChart i f
  let θ := normalizedChartRingMap i f V le_rfl
  let : Algebra K Γ(Y, V) :=
    (chartCoefficientMap (f ≫ Proj.toSpecCoeff 𝒜) V).toAlgebra
  let θₐ : Away 𝒜 (MvPolynomial.X i) →ₐ[K] Γ(Y, V) :=
    { θ with commutes' := normalizedChartRingMap_algebraMap i f V le_rfl }
  have haway : Function.Surjective (Proj.awayToSection 𝒜 (MvPolynomial.X i)) := by
    rw [← Proj.basicOpenIsoAway_hom 𝒜 (MvPolynomial.X i)
      (polynomialCoordinate_mem_homogeneousSubmodule i) Nat.one_pos]
    exact (Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X i)
      (polynomialCoordinate_mem_homogeneousSubmodule i) Nat.one_pos).commRingCatIsoToRingEquiv.surjective
  have hθ : Function.Surjective θₐ := by
    change Function.Surjective (normalizedChartRingMap i f V le_rfl)
    have h : f.appLE U.val V.val le_rfl = f.app U.val := by
      change f.appLE U.val (f ⁻¹ᵁ U.val) le_rfl = f.app U.val
      exact (Scheme.Hom.app_eq_appLE f).symm
    change Function.Surjective ((f.appLE U.val V.val le_rfl).hom.comp
      ((Proj.awayToSection 𝒜 (MvPolynomial.X i)).hom))
    rw [h]
    exact (f.app_surjective U.val U.property).comp haway
  let x := TauCeti.MvPolynomial.awayXRatio (R := K) i
  have hx : Algebra.adjoin K (Set.range (θₐ ∘ x)) = ⊤ := by
    rw [Set.range_comp, ← AlgHom.map_adjoin, TauCeti.MvPolynomial.adjoin_range_awayXRatio,
      Algebra.map_top]
    exact top_unique (fun z _ ↦ hθ z)
  have hxx : Algebra.adjoin K (Set.range (fun j : {j : σ // j ≠ i} ↦ θₐ (x j))) = ⊤ := by
    apply top_unique
    rw [← hx, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    by_cases hji : j = i
    · subst j
      change θₐ (TauCeti.MvPolynomial.awayXRatio (R := K) i i) ∈ _
      rw [TauCeti.MvPolynomial.awayXRatio_self, map_one]
      exact one_mem _
    · exact Algebra.subset_adjoin ⟨⟨j, hji⟩, rfl⟩
  have hd := TauCeti.KaehlerDifferential.span_image_D_eq_top_of_adjoin_eq_top hxx
  rw [← Set.range_comp] at hd
  exact hd

/-- The (j)-th normalized projective coordinate on an actual affine open
over the (i)-th standard chart. -/
def normalizedChartCoordinate (i : σ) {Y : Scheme.{u}}
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) (V : Y.affineOpens)
    (hV : V.val ≤ f ⁻¹ᵁ (polynomialStandardChart i).val) (j : σ) : Γ(Y, V) :=
  normalizedChartRingMap i f V hV (TauCeti.MvPolynomial.awayXRatio i j)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth scheme embedded in projective space has an affine neighborhood
of every point where a subset of the original normalized projective coordinate
differentials is a basis. -/
theorem exists_projective_coordinate_differential_chart [DecidableEq σ] {Y : Scheme.{u}}
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion f]
    [Smooth (f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K))] (y : Y) :
    ∃ (i : σ) (V : Y.affineOpens) (hV : V.val ≤ f ⁻¹ᵁ (polynomialStandardChart i).val),
      y ∈ V.val ∧ ∃ (n : ℕ) (j : Fin n ↪ {j : σ // j ≠ i}),
      letI : Algebra K Γ(Y, V) :=
        (chartCoefficientMap (f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K)) V).toAlgebra
      ∃ b : Module.Basis (Fin n) Γ(Y, V) Ω[Γ(Y, V)⁄K], ∀ ℓ,
        b ℓ = KaehlerDifferential.D K Γ(Y, V) (normalizedChartCoordinate i f V hV (j ℓ)) := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule σ K
  let c := f ≫ Proj.toSpecCoeff 𝒜
  have hcover := iSup_basicOpen_eq_top 𝒜 (MvPolynomial.X : σ → MvPolynomial σ K)
    (MvPolynomial.irrelevant_eq_span_X σ K).le
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover.ge (Set.mem_univ (f y)))
  let U := polynomialPreimageChart i f
  have hy : y ∈ U.val := hi
  let : Algebra K Γ(Y, U) := (chartCoefficientMap c U).toAlgebra
  have hsm : Algebra.Smooth K Γ(Y, U) := by
    have h := c.smooth_appLE (isAffineOpen_top (Spec (.of K))) U.property le_top
    have he := RingHom.Smooth.of_bijective
      (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.bijective
    exact (he.comp h).toAlgebra
  let p := U.property.primeIdealOf ⟨y, hy⟩
  let x : {j : σ // j ≠ i} → Γ(Y, U) := fun j ↦ normalizedChartCoordinate i f U le_rfl j
  have hx : Submodule.span Γ(Y, U) (Set.range (fun j ↦ KaehlerDifferential.D K Γ(Y, U) (x j))) = ⊤ :=
    span_normalized_differentials_on_closed_chart i f
  obtain ⟨d, hd, n, j, hb⟩ :=
    exists_coordinate_differential_frame_at_prime x hx p.asIdeal
  let V : Y.affineOpens := ⟨Y.basicOpen d, U.property.basicOpen d⟩
  let hVU : V.val ≤ U.val := Y.basicOpen_le d
  have hyV : y ∈ V.val := by
    have h : p ∈ U.property.fromSpec ⁻¹ᵁ Y.basicOpen d := by
      rwa [U.property.fromSpec_preimage_basicOpen, PrimeSpectrum.mem_basicOpen]
    change U.property.fromSpec p ∈ Y.basicOpen d at h
    have hp : U.property.fromSpec p = y := U.property.fromSpec_primeIdealOf ⟨y, hy⟩
    change y ∈ Y.basicOpen d
    exact hp ▸ h
  let r := (Y.presheaf.map (homOfLE hVU).op).hom
  let : Algebra Γ(Y, U) Γ(Y, V) := r.toAlgebra
  let : Algebra K Γ(Y, V) := (chartCoefficientMap c V).toAlgebra
  have hTower : IsScalarTower K Γ(Y, U) Γ(Y, V) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change chartCoefficientMap c V a = r (chartCoefficientMap c U a)
    have hc : ((Scheme.ΓSpecIso (.of K)).inv ≫ c.appLE ⊤ U.val le_top) ≫
        Y.presheaf.map (homOfLE hVU).op =
        (Scheme.ΓSpecIso (.of K)).inv ≫ c.appLE ⊤ V.val le_top := by
      rw [Category.assoc, Scheme.Hom.appLE_map]
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) a).symm
  have hLoc : IsLocalization.Away d Γ(Y, V) := U.property.isLocalization_basicOpen d
  obtain ⟨b, h⟩ := hb Γ(Y, V)
  refine ⟨i, V, hVU, hyV, n, j, b, fun ℓ ↦ ?_⟩
  rw [h]
  congr 1
  unfold x normalizedChartCoordinate normalizedChartRingMap
  change r (((f.appLE (polynomialStandardChart i).val U.val le_rfl).hom)
    ((Proj.awayToSection 𝒜 (MvPolynomial.X i)).hom (TauCeti.MvPolynomial.awayXRatio i (j ℓ)))) = _
  unfold r
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  rfl

end

end GonalityDensity

#print axioms GonalityDensity.normalizedChartRingMap_algebraMap

#print axioms GonalityDensity.span_normalized_differentials_on_closed_chart

#print axioms GonalityDensity.exists_projective_coordinate_differential_chart
