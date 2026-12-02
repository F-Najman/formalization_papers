import SectionFiveAffineJDescent
import SectionFiveThreeTorsionChart
import SectionFiveGoodPrimeInfinity
import TatePuncturedAllCharacteristics

/-! # The canonical Γ₁ model has good reduction away from the level -/

open AlgebraicGeometry CategoryTheory Limits Polynomial
open TauCeti TauCeti.AlgebraicGeometry NajmanSupersingular.YOneModel
open scoped nonZeroDivisors

set_option maxSynthPendingDepth 4

namespace TheoremTwelve
noncomputable section

variable (N : ℕ) [NeZero N]
local notation "B" => PrimeToLevelRing N

attribute [local instance] Polynomial.algebra

private abbrev ChartRing (k : B) := Localization.Away k

private instance (k : B) : IsLocalization.Away (C k : B[X]) (ChartRing N k)[X] := by
  simpa only [Submonoid.map_powers] using
    (Polynomial.isLocalization (Submonoid.powers k) (ChartRing N k))

private abbrev chart (k : B) : Spec (.of (ChartRing N k)[X]) ⟶ Spec (.of B[X]) :=
  Spec.algebraMap B[X] (ChartRing N k)[X]

private instance (k : B) : IsOpenImmersion (chart N k) :=
  IsOpenImmersion.of_isLocalization (C k : B[X])

omit [NeZero N] in
private theorem chart_two_three_cover (x : Spec (.of B[X])) :
    x ∈ Set.range (chart N 2) ∨ x ∈ Set.range (chart N 3) := by
  change x ∈ Set.range (PrimeSpectrum.comap (algebraMap B[X] (ChartRing N 2)[X])) ∨
    x ∈ Set.range (PrimeSpectrum.comap (algebraMap B[X] (ChartRing N 3)[X]))
  rw [PrimeSpectrum.localization_away_comap_range _ (C (2 : B)),
    PrimeSpectrum.localization_away_comap_range _ (C (3 : B))]
  by_contra! h
  have h2 : (2 : B[X]) ∈ x.asIdeal := by
    simpa only [map_ofNat] using (not_not.mp h.1 : C (2 : B) ∈ x.asIdeal)
  have h3 : (3 : B[X]) ∈ x.asIdeal := by
    simpa only [map_ofNat] using (not_not.mp h.2 : C (3 : B) ∈ x.asIdeal)
  have h1 := x.asIdeal.sub_mem h3 h2
  rw [show (3 : B[X]) - 2 = 1 by ring] at h1
  exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

omit [NeZero N] in
private theorem chart_cover (x : Spec (.of B[X])) :
    ∃ b : Bool, x ∈ Set.range (chart N (if b then 2 else 3)) := by
  rcases chart_two_three_cover N x with ht | hf
  · exact ⟨true, ht⟩
  · exact ⟨false, hf⟩

private def affineChartCover : (Spec (.of B[X])).AffineOpenCover where
  I₀ := Bool
  X b := .of (ChartRing N (if b then 2 else 3))[X]
  f b := chart N (if b then 2 else 3)
  map_prop b := inferInstanceAs (IsOpenImmersion (chart N (if b then 2 else 3)))
  idx x := (chart_cover N x).choose
  covers x := (chart_cover N x).choose_spec

private theorem finite_over_chart_of_weierstrass (hN : 4 ≤ N) (k : B)
    {A : Type} [CommRing A] [Algebra (ChartRing N k) A]
    (W : WeierstrassCurve A) [W.IsElliptic]
    (h : let l := Spec.map (CommRingCat.ofHom
          (eval₂RingHom (algebraMap (ChartRing N k) A) W.j))
        IsFinite l ∧ Surjective l) :
    IsFinite (pullback.fst (chart N k) (primeToLevelModularAffineJMap N)) := by
  let R := ChartRing N k
  let _ : Algebra B A := ((algebraMap R A).comp (algebraMap B R)).toAlgebra
  let E : EllObj (levelInvertBase N) :=
    ⟨Spec (.of A), Spec.algebraMap B A, W.toEllipticCurveGeom⟩
  let l := Spec.map (CommRingCat.ofHom (eval₂RingHom (algebraMap R A) W.j))
  obtain ⟨hf, hs⟩ := h
  apply primeToLevelModularAffineJMap_isFinite_over_of_family N hN (chart N k) E l
  rw [ellipticFamilyJMap_weierstrass_eq, ← Category.assoc]
  congr 1
  unfold chart Spec.algebraMap l
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply congrArg CommRingCat.ofHom
  apply Polynomial.ringHom_ext
  · intro r
    simp [weierstrassAffineJRingHom, RingHom.algebraMap_toAlgebra]
    rfl
  · simp [weierstrassAffineJRingHom]

private theorem coefficient_charZero : CharZero B :=
  charZero_of_injective_algebraMap
    (IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors (by
      exact_mod_cast NeZero.ne N : (N : ℤ) ≠ 0)))

private theorem chartRing_isDomain (k : B) (hk : k ≠ 0) : IsDomain (ChartRing N k) := by
  let _ : IsDomain B := IsLocalization.Away.isDomain (S := B)
    (by exact_mod_cast NeZero.ne N : (N : ℤ) ≠ 0)
  exact IsLocalization.Away.isDomain (S := ChartRing N k) hk

private theorem chart_three (hN : 4 ≤ N) :
    IsFinite (pullback.fst (chart N 3) (primeToLevelModularAffineJMap N)) := by
  let R := ChartRing N (3 : B)
  have : CharZero B := coefficient_charZero N
  have : IsDomain R := chartRing_isDomain N _ (by norm_num)
  have h3 : IsUnit (3 : R) := by
    simpa only [map_ofNat] using IsLocalization.Away.algebraMap_isUnit (S := R) (3 : B)
  let _ := SectionFive.ThreeTorsionChart.elliptic R h3
  exact finite_over_chart_of_weierstrass N hN 3 (SectionFive.ThreeTorsionChart.equation R)
    (SectionFive.ThreeTorsionChart.j_map_finite_surjective R)

private theorem chart_two (hN : 4 ≤ N) :
    IsFinite (pullback.fst (chart N 2) (primeToLevelModularAffineJMap N)) := by
  let R := ChartRing N (2 : B)
  have : CharZero B := coefficient_charZero N
  have : IsDomain R := chartRing_isDomain N _ (by norm_num)
  have h2 : IsUnit (2 : R) := by
    simpa only [map_ofNat] using IsLocalization.Away.algebraMap_isUnit (S := R) (2 : B)
  let _ := h2.invertible
  let W : WeierstrassCurve (LegendreRing R) := freyCurve 1 (-LegendreRing.lambda R)
  have h256 : IsUnit (256 : R) := by
    simpa only [show (2 : R)^8 = 256 by norm_num] using h2.pow 8
  obtain ⟨hfin, hinj⟩ := legendreJRingHom_finite_injective R h256
  apply finite_over_chart_of_weierstrass N hN 2 W
  have hw : W.j = 256 * algebraMap R[X] (LegendreRing R) X :=
    LegendreRing.freyCurve_one_neg_lambda_j R
  change IsFinite (Spec.map (CommRingCat.ofHom (eval₂RingHom (algebraMap R _) W.j))) ∧ _
  rw [hw]
  exact ⟨(IsFinite.SpecMap_iff _).mpr hfin,
    ⟨(RingHom.finite_iff_isIntegral_and_finiteType.mp hfin).1.comap_surjective hinj⟩⟩

/-- The fine affine j-map is finite at any level at least four. The two
charts use the Legendre family away from two and the three-torsion family away from three. -/
theorem affineJMap_isFinite (hN : 4 ≤ N) : IsFinite (primeToLevelModularAffineJMap N) := by
  apply IsZariskiLocalAtTarget.of_openCover (affineChartCover N).openCover
  intro b
  let j := primeToLevelModularAffineJMap N
  let u := chart N (if (show Bool from b) then 2 else 3)
  change IsFinite (pullback.snd j u)
  have h : IsFinite (pullback.fst u j) := by
    change IsFinite (pullback.fst (chart N (if (show Bool from b) then 2 else 3)) j)
    change Bool at b
    cases b
    · exact chart_three N hN
    · exact chart_two N hN
  rw [← pullbackSymmetry_hom_comp_fst]
  infer_instance

open SectionFive.GoodPrime

/-- The canonical arithmetic normalization has good reduction at all primes away from
the level. The affine chart is smooth by the fine moduli theorem, and the tame Tate charts
give the necessary regularity at infinity. -/
theorem gammaOne_model_good (p : ℕ) [Fact p.Prime] (hN : 4 ≤ N) (hp : ¬ p ∣ N) :
    SmoothOfRelativeDimension 1 (modelStructure p N hp) ∧
      IsProper (modelStructure p N hp) ∧ GeometricallyIntegral (modelStructure p N hp) := by
  let _ := affineJMap_isFinite N hN
  apply model_good_of_infinity_regular_of_affine_finite p N hp hN
  let _ := modularJLineCoefficientAlgebra N (ZMod p) (level_nonzero_residue p N hp)
  intro y hy
  exact canonicalJLine_regular_stalk_of_infinity_tame_of_signComparison N (ZMod p) hN
    (hasPuncturedSignComparison N) y hy

#print axioms affineJMap_isFinite
#print axioms gammaOne_model_good

end
end TheoremTwelve
