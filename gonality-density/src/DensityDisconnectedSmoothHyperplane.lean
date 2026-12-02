import DensityLocalDomainJetCharts
import DensitySmoothEmbeddedHyperplane
import DensityCommonSmoothHyperplane
import DensityHyperplaneNonempty
import DensityCartierCutDimension

/-!
# Simultaneous smooth hyperplane cuts on schemes with several components
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open TauCeti TauCeti.AlgebraicGeometry MvPolynomial Proj KaehlerDifferential

namespace GonalityDensity

universe u v

noncomputable section

open Scheme

attribute [local instance] MvPolynomial.gradedAlgebra

section Selection

variable {K σ : Type u} [Field K] [Fintype σ]

variable [DecidableEq σ]

private def complementCoordinateEquiv (i : σ) (n : ℕ) (j : Fin n ↪ {j : σ // j ≠ i}) :
    (({x : {j : σ // j ≠ i} // x ∉ Set.range j}) ⊕ (Unit ⊕ Fin n)) ≃ σ :=
  let α := {x : {j : σ // j ≠ i} // x ∉ Set.range j}
  let v : α ⊕ Fin n ≃ {j : σ // j ≠ i} :=
    (Equiv.sumCongr (Equiv.refl α) (Equiv.ofInjective j j.injective)).trans
      ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (Set.range j)))
  let w : Unit ≃ {j : σ // j = i} :=
    { toFun := fun _ ↦ ⟨i, rfl⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext x.property.symm }
  (Equiv.sumAssoc α Unit (Fin n)).symm.trans
    ((Equiv.sumCongr (Equiv.sumComm α Unit) (Equiv.refl _)).trans
      ((Equiv.sumAssoc Unit α (Fin n)).trans
        ((Equiv.sumCongr w v).trans (Equiv.sumCompl (· = i)))))

omit [Fintype σ] in
private theorem complementCoordinateEquiv_constant (i : σ) (n : ℕ)
    (j : Fin n ↪ {j : σ // j ≠ i}) :
    complementCoordinateEquiv i n j (.inr (.inl ())) = i := rfl

omit [Fintype σ] in
private theorem complementCoordinateEquiv_differential (i : σ) (n : ℕ)
    (j : Fin n ↪ {j : σ // j ≠ i}) (s : Fin n) :
    complementCoordinateEquiv i n j (.inr (.inr s)) = (j s).val := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem smooth_chartCoefficientMap {Y : Scheme.{u}} (c : Y ⟶ Spec (.of K)) [Smooth c]
    (V : Y.affineOpens) :
    letI : Algebra K Γ(Y, V) := (chartCoefficientMap c V).toAlgebra
    Algebra.Smooth K Γ(Y, V) := by
  have h := c.smooth_appLE (isAffineOpen_top (Spec (.of K))) V.property le_top
  have he := RingHom.Smooth.of_bijective
    (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.bijective
  exact (he.comp h).toAlgebra

private theorem ringKrullDim_eq_card_of_differential_basis {R : Type u} [CommRing R] [Nontrivial R]
    [Algebra K R] [Algebra.Smooth K R] (n : ℕ) (b : Module.Basis (Fin n) R Ω[R⁄K])
    (hb : Set.range b ⊆ Set.range (D K R)) : ringKrullDim R = n := by
  have h : Algebra.IsStandardSmooth K R := .of_basis_kaehlerDifferential b hb
  have hn : Algebra.IsStandardSmoothOfRelativeDimension n K R :=
    (Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth n).2
      (by simpa using rank_eq_card_basis b)
  exact TauCeti.ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension K n

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth scheme embedded in projective space over an infinite
perfect field admits an actual projective smooth effective Cartier
hyperplane section. Its coefficients can simultaneously avoid the zero locus
of any prescribed nonzero parameter polynomial. -/
theorem exists_smooth_cartier_hyperplane_of_smooth_projective_embedding
    [PerfectField K] [Infinite K] {Y : Scheme.{u}}
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion f]
    [Smooth (f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K))]
    (Q : MvPolynomial σ K) (hQ : Q ≠ 0) :
    ∃ a : σ → K, eval a Q ≠ 0 ∧
      let I := (polynomialLinearHyperplaneIdeal a).comap f
      I.IsEffectiveCartier ∧
        letI : I.subscheme.Over (Spec (.of K)) :=
          ⟨I.subschemeι ≫ f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K)⟩
        I.subscheme.IsProjectiveOver K ∧ Smooth (I.subscheme ↘ Spec (.of K)) := by
  classical
  let c := f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K)
  let : Y.Over (Spec (.of K)) := ⟨c⟩
  have : f.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : Y.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K f
  have hproper : IsProper (Y ↘ Spec (.of K)) := inferInstance
  have : IsProper c := hproper
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace c
  choose i V hV hyV hdom n j b hb using exists_projective_coordinate_differential_domain_chart f
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y ↦ ((V y).val : Set Y))
    (fun y ↦ (V y).val.isOpen) fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hyV y⟩
  let A (y : s) := V y.val
  have hcover (y : Y) : ∃ z : s, y ∈ (A z).val := by
    have h : ∃ z ∈ s, y ∈ (V z).val := by simpa using hs (Set.mem_univ y)
    obtain ⟨z, hz, hy⟩ := h
    exact ⟨⟨z, hz⟩, hy⟩
  let α (y : s) := {q : {l : σ // l ≠ i y.val} // q ∉ Set.range (j y.val)}
  let β (y : s) : Type u := ULift.{u} (Fin (n y.val))
  let e (y : s) : (α y ⊕ (Unit ⊕ β y)) ≃ σ :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) Equiv.ulift)).trans
      (complementCoordinateEquiv (i y.val) (n y.val) (j y.val))
  let x (y : s) (q : α y) := normalizedChartCoordinate (i y.val) f (A y) (hV y.val) (e y (.inl q))
  let t (y : s) (q : β y) :=
    normalizedChartCoordinate (i y.val) f (A y) (hV y.val) (e y (.inr (.inr q)))
  let I (a : σ → K) := (polynomialLinearHyperplaneIdeal a).comap f
  let instAlg (y : s) : Algebra K Γ(Y, A y) := (chartCoefficientMap c (A y)).toAlgebra
  let : ∀ y : s, Algebra K Γ(Y, A y) := instAlg
  have hDomain (y : s) : IsDomain Γ(Y, A y) := hdom y.val
  have hSmooth (y : s) : Algebra.Smooth K Γ(Y, A y) := smooth_chartCoefficientMap c (A y)
  let : ∀ y : s, IsDomain Γ(Y, A y) := hDomain
  let : ∀ y : s, Algebra.Smooth K Γ(Y, A y) := hSmooth
  let B (y : s) : Module.Basis (β y) Γ(Y, A y) Ω[Γ(Y, A y)⁄K] :=
    (b y.val).reindex Equiv.ulift.symm
  have hDiff (y : s) (q : β y) : D K Γ(Y, A y) (t y q) = B y q := by
    have he : e y (.inr (.inr q)) = (j y.val q.down).val :=
      complementCoordinateEquiv_differential _ _ _ q.down
    have hB : B y q = b y.val q.down := (b y.val).reindex_apply Equiv.ulift.symm q
    simp only [t, he, hB]
    exact (hb y.val q.down).symm
  have hDim (y : s) : ringKrullDim Γ(Y, A y) ≤ Nat.card (β y) := by
    have he := ringKrullDim_eq_card_of_differential_basis (n y.val) (b y.val)
      (by rintro _ ⟨q, rfl⟩; exact ⟨_, (hb y.val q).symm⟩)
    simpa only [β, Nat.card_ulift, Nat.card_fin] using he.le
  have hconst (y : s) : e y (.inr (.inl ())) = i y.val :=
    complementCoordinateEquiv_constant (i y.val) (n y.val) (j y.val)
  exact exists_smooth_projective_cartier_cut_of_affine_jet_equations A hcover α β e
    B x t hDim hDiff I
    (fun a y ↦ polynomialLinearHyperplaneIdeal_eq_affineJetValue a (e y) (i y.val)
      (hconst y) f (A y) (hV y.val)) Q hQ


end Selection

set_option backward.isDefEq.respectTransparency false in
/-- On a locally Noetherian scheme, a Cartier cut lowers the dimension
of every ambient stalk at a point of the cut by one. -/
theorem ringKrullDim_cartier_subscheme_stalk_add_one_noetherian {Y : Scheme.{u}}
    [IsLocallyNoetherian Y]
    {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier) (x : I.subscheme) :
    ringKrullDim (I.subscheme.presheaf.stalk x) + 1 =
      ringKrullDim (Y.presheaf.stalk (I.subschemeι x)) := by
  let y := I.subschemeι x
  let R := Y.presheaf.stalk y
  have hx : y ∈ I.support := by
    change y ∈ (I.support : Set Y)
    rw [← I.range_subschemeι]
    exact Set.mem_range_self x
  have e : R ⧸ I.stalkIdeal y ≃+* I.subscheme.presheaf.stalk x :=
    (Ideal.quotEquivOfEq (by rw [Scheme.Hom.ker_stalkMap_of_isClosedImmersion,
      IdealSheafData.ker_subschemeι])).trans
      (RingHom.quotientKerEquivOfSurjective (I.subschemeι.stalkMap_surjective x))
  obtain ⟨U, hyU, a, ha, hUa⟩ := (IdealSheafData.isEffectiveCartier_iff I).mp hI y
  let g : R := Y.presheaf.germ U.val y hyU a
  have hg : I.stalkIdeal y = Ideal.span {g} := by
    rw [I.stalkIdeal_eq_map U y hyU, hUa, Ideal.map_span, Set.image_singleton]
  let : Algebra Γ(Y, U) R := (Y.presheaf.germ U.val y hyU).hom.toAlgebra
  have hLoc := U.property.isLocalization_stalk ⟨y, hyU⟩
  have hFlat : Module.Flat Γ(Y, U) R :=
    IsLocalization.flat R (U.property.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl
  have hReg : IsSMulRegular R g := by
    change IsSMulRegular R (algebraMap Γ(Y, U) R a)
    exact ha.of_flat
  have hmem : g ∈ IsLocalRing.maximalIdeal R :=
    IsLocalRing.le_maximalIdeal ((I.mem_support_iff_stalkIdeal_ne_top y).mp hx)
      (hg ▸ Ideal.mem_span_singleton_self g)
  have hd := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim
    hReg hmem
  rwa [← hg, ringKrullDim_eq_of_ringEquiv e] at hd

set_option backward.isDefEq.respectTransparency false in
/-- A smooth Cartier cut in a scheme smooth of relative dimension
n + 1 over a field is smooth of relative dimension n. -/
theorem smoothOfRelativeDimension_cartier_subscheme_of_smooth {K : Type u} [Field K]
    {Y : Scheme.{u}} (c : Y ⟶ Spec (.of K)) {n : ℕ}
    [SmoothOfRelativeDimension (n + 1) c] {I : Y.IdealSheafData}
    (hI : I.IsEffectiveCartier) [Smooth (I.subschemeι ≫ c)] :
    SmoothOfRelativeDimension n (I.subschemeι ≫ c) := by
  have hsc : Smooth c := SmoothOfRelativeDimension.smooth (n + 1) c
  have hNoeth : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian c
  refine (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ n).mpr
    ⟨inferInstance, fun x hx ↦ ?_⟩
  have hy : IsClosed ({I.subschemeι x} : Set Y) := by
    have h := I.subschemeι.isClosedEmbedding.isClosedMap _ hx
    simpa only [Set.image_singleton] using h
  have hd := ringKrullDim_cartier_subscheme_stalk_add_one_noetherian hI x
  rw [((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq c (n+1)).mp inferInstance).2 _ hy,
    Nat.cast_add, Nat.cast_one] at hd
  exact le_antisymm
    ((ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp hd.le)
    ((ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp hd.ge)


section Common

variable {K σ : Type u} [Field K] [Fintype σ] {Y : Scheme.{u}}

set_option maxHeartbeats 800000 in
/-- A genuine smooth projective Cartier hyperplane simultaneously lowers the
dimension of every nonempty member of a finite family of closed subsets. The
same coefficients can avoid the zeros of any further nonzero polynomial. -/
theorem exists_smooth_cartier_hyperplane_simultaneous_dimension_drop_disconnected
    [DecidableEq σ] [PerfectField K] [Infinite K] [NoetherianSpace Y]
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
  obtain ⟨a, ha, hI, hPcut⟩ := exists_smooth_cartier_hyperplane_of_smooth_projective_embedding f (Q * P)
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


end Common

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- One genuine smooth hyperplane cut of a smooth projective scheme
is nonempty in positive dimension and has the expected relative dimension.
The cut lowers the dimensions of all nonempty closed subsets in a supplied
finite family, with an additional polynomial avoidance condition. -/
theorem exists_common_nonempty_smooth_cartier_cut_disconnected
    {K σ : Type u} [Field K] [Fintype σ] [DecidableEq σ] [PerfectField K] [Infinite K]
    {Y : Scheme.{u}} [Nonempty Y]
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion f]
    (n : ℕ) [SmoothOfRelativeDimension (n + 1)
      (f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K))]
    {ι : Type v} [Finite ι] (Z : ι → Set Y) (hZ : ∀ i, IsClosed (Z i))
    (Q : MvPolynomial σ K) (hQ : Q ≠ 0) :
    ∃ a : σ → K, eval a Q ≠ 0 ∧
      let I := (polynomialLinearHyperplaneIdeal a).comap f
      I.IsEffectiveCartier ∧ Nonempty I.subscheme ∧
        (∀ i, Nonempty (Z i) →
          topologicalKrullDim ↥((Subtype.val : Z i → Y) ⁻¹' (I.support : Set Y)) <
            topologicalKrullDim (Z i)) ∧
        letI : I.subscheme.Over (Spec (.of K)) :=
          ⟨I.subschemeι ≫ f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K)⟩
        I.subscheme.IsProjectiveOver K ∧
          SmoothOfRelativeDimension n (I.subscheme ↘ Spec (.of K)) ∧
          topologicalKrullDim I.subscheme = n := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule σ K
  let c := f ≫ Proj.toSpecCoeff 𝒜
  have hc : SmoothOfRelativeDimension (n + 1) c := inferInstance
  have hsm : Smooth c := SmoothOfRelativeDimension.smooth (n + 1) c
  let : Y.Over (Spec (.of K)) := ⟨c⟩
  have : f.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : Y.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K f
  have hp : IsProper (Y ↘ Spec (.of K)) := inferInstance
  have : IsProper c := hp
  have hCompact : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace c
  have hLocalNoetherian : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian c
  have : IsNoetherian Y := ⟨⟩
  have hdY := topologicalKrullDim_eq_of_smoothOfRelativeDimension c (n := n + 1)
  have hZfinite (i : ι) : topologicalKrullDim (Z i) ≠ ⊤ := by
    have hd := (topologicalKrullDim_subspace_le _ (Z i)).trans_eq hdY
    exact ne_top_of_le_ne_top (WithBot.coe_inj.not.mpr (ENat.natCast_ne_top _)) hd
  have hyb : Smooth (f ≫ Proj.toSpecCoeff 𝒜) := hsm
  obtain ⟨a, ha, hI, hdrop, hcutP, hcutSm⟩ :=
    exists_smooth_cartier_hyperplane_simultaneous_dimension_drop_disconnected f Z hZ hZfinite Q hQ
  let I := (polynomialLinearHyperplaneIdeal a).comap f
  have hpos : 0 < topologicalKrullDim Y := by
    rw [hdY]
    exact_mod_cast Nat.succ_pos n
  have hNE : Nonempty I.subscheme := nonempty_polynomialLinearHyperplane_subscheme f hpos a
  have hcut : Smooth (I.subschemeι ≫ c) := hcutSm
  have hcutDim : SmoothOfRelativeDimension n (I.subschemeι ≫ c) :=
    smoothOfRelativeDimension_cartier_subscheme_of_smooth c hI
  exact ⟨a, ha, hI, hNE, hdrop, hcutP, hcutDim,
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (I.subschemeι ≫ c) (n := n)⟩


end

end GonalityDensity

#print axioms GonalityDensity.exists_smooth_cartier_hyperplane_of_smooth_projective_embedding
#print axioms GonalityDensity.ringKrullDim_cartier_subscheme_stalk_add_one_noetherian
#print axioms GonalityDensity.smoothOfRelativeDimension_cartier_subscheme_of_smooth
#print axioms GonalityDensity.exists_common_nonempty_smooth_cartier_cut_disconnected
