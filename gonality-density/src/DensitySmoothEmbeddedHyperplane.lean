import DensityNormalizedProjectiveFrames
import TauCeti.RingTheory.Smooth.KrullDimension

/-!
# Smooth Cartier hyperplanes of a smooth embedded projective variety
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry MvPolynomial Proj HomogeneousLocalization
open Scheme KaehlerDifferential

namespace GonalityDensity

universe u

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ : Type u} [Field K] [Fintype σ]

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- An actual linear hyperplane, on an affine chart with a distinguished
nonzero coordinate, has the affine jet incidence equation. -/
theorem polynomialLinearHyperplaneIdeal_eq_affineJetValue {α β : Type u} [Fintype α] [Fintype β]
    (a : σ → K) (e : (α ⊕ (Unit ⊕ β)) ≃ σ) (i : σ) (hei : e (.inr (.inl ())) = i)
    {Y : Scheme.{u}} (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K))
    (V : Y.affineOpens) (hV : V.val ≤ f ⁻¹ᵁ (polynomialStandardChart i).val) :
    letI : Algebra K Γ(Y, V) :=
      (chartCoefficientMap (f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K)) V).toAlgebra
    let x := fun j : α ↦ normalizedChartCoordinate i f V hV (e (.inl j))
    let t := fun j : β ↦ normalizedChartCoordinate i f V hV (e (.inr (.inr j)))
    ((polynomialLinearHyperplaneIdeal a).comap f).ideal V =
      Ideal.span (Set.singleton
        (aeval (R := Γ(Y, V)) (fun j ↦ algebraMap K Γ(Y, V) (a (e j))) (affineJetValue x t))) := by
  classical
  let : Algebra K Γ(Y, V) :=
    (chartCoefficientMap (f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K)) V).toAlgebra
  let g : σ → Γ(Y, V) :=
    fun j ↦ algebraMap K Γ(Y, V) (a j) * normalizedChartCoordinate i f V hV j
  have heq := polynomialLinearHyperplaneIdeal_comap_ideal_eq_span a i f V hV
  change _ = Ideal.span (Set.singleton (∑ j,
    normalizedChartRingMap i f V hV (algebraMap K _ (a j)) *
      normalizedChartCoordinate i f V hV j)) at heq
  simp_rw [normalizedChartRingMap_algebraMap] at heq
  rw [heq]
  apply congrArg (fun q : Γ(Y, V) ↦ Ideal.span (Set.singleton q))
  change ∑ j, g j = _
  rw [← e.sum_comp g, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hone : normalizedChartCoordinate i f V hV i = 1 := by
    simp [normalizedChartCoordinate, TauCeti.MvPolynomial.awayXRatio_self]
  simp [affineJetValue, g, hei, hone, mul_comm, add_assoc, add_left_comm]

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
/-- A smooth integral scheme embedded in projective space over an infinite
perfect field admits an actual projective smooth effective Cartier
hyperplane section. Its coefficients can simultaneously avoid the zero locus
of any prescribed nonzero parameter polynomial. -/
theorem exists_smooth_cartier_hyperplane_of_projective_embedding
    [PerfectField K] [Infinite K] {Y : Scheme.{u}} [IsIntegral Y]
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
  choose i V hV hyV n j b hb using exists_projective_coordinate_differential_chart f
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
  have hDomain (y : s) : IsDomain Γ(Y, A y) := by
    have : Nonempty (A y).val := ⟨⟨y.val, hyV y.val⟩⟩
    infer_instance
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

end

end GonalityDensity

#print axioms GonalityDensity.polynomialLinearHyperplaneIdeal_eq_affineJetValue

#print axioms GonalityDensity.exists_smooth_cartier_hyperplane_of_projective_embedding
