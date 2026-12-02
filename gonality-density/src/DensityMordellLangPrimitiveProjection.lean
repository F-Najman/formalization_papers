import DensityMordellLangGenericSliceComponent
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # Coefficient heights of primitive equations of a generic projection -/

namespace GonalityDensity

open scoped nonZeroDivisors Polynomial
open MvPolynomial

/-- Clear denominators and remove content. Over the function field the
resulting primitive polynomial agrees with the input up to a unit. -/
private theorem exists_primitive_model (B K : Type*) [CommRing B] [IsDomain B]
    [NormalizedGCDMonoid B] [Field K] [Algebra B K] [IsFractionRing B K]
    (f : K[X]) (hf : f ≠ 0) : ∃ F : B[X], F.IsPrimitive ∧ Associated (F.map (algebraMap B K)) f := by
  let G := IsLocalization.integerNormalization B⁰ f
  let φ := algebraMap B K
  have hφ := IsFractionRing.injective B K
  have hG : G ≠ 0 := (IsFractionRing.integerNormalization_eq_zero_iff.mp.mt hf)
  have hc : IsUnit (Polynomial.C (φ G.content)) :=
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φ hφ).mpr (Polynomial.content_eq_zero_iff.mp.mt hG))).map Polynomial.C
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec B⁰ f
  have hb' : IsUnit (Polynomial.C (φ b)) :=
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φ hφ).mpr (nonZeroDivisors.ne_zero hb))).map Polynomial.C
  refine ⟨G.primPart, G.isPrimitive_primPart, ?_⟩
  apply (associated_unit_mul_right (G.primPart.map φ) _ hc).trans
  rw [← Polynomial.map_C, ← Polynomial.map_mul, ← G.eq_C_content_mul_primPart]
  change G.map φ = _ at h
  rw [h, Algebra.smul_def, Polynomial.algebraMap_apply]
  exact associated_unit_mul_left _ _ hb'

/-- For nonzero polynomials over a rational function field, a factor
with multiplicity has primitive polynomial models with simultaneous
degree and height bounds in the projection parameters and the last
coordinate. Both models exist without an integrality or monicity
assumption over the polynomial parameter ring. -/
theorem exists_primitive_models_with_degree_height
    (k K : Type*) [Field k] [NumberField k] [Field K] {n : ℕ}
    [Algebra (MvPolynomial (Fin n) k) K] [IsFractionRing (MvPolynomial (Fin n) k) K]
    (f h : K[X]) (hf : f ≠ 0) (hh : h ≠ 0) (e : ℕ) (hd : f ^ e ∣ h) :
    let B := MvPolynomial (Fin n) k
    ∃ F H : MvPolynomial (Fin (n + 1)) k,
      ((finSuccEquiv k n) F).IsPrimitive ∧ ((finSuccEquiv k n) H).IsPrimitive ∧
      Associated (((finSuccEquiv k n) F).map (algebraMap B K)) f ∧
      Associated (((finSuccEquiv k n) H).map (algebraMap B K)) h ∧
      F ^ e ∣ H ∧ (∀ w, e * F.weightedTotalDegree w ≤ H.weightedTotalDegree w) ∧
      e * F.logHeight ≤ H.logHeight + Module.finrank ℚ k *
        ((∏ j, (H.degreeOf j + 1) : ℕ) - 1 : ℕ) * Real.log 2 := by
  classical
  intro B
  let : NormalizedGCDMonoid B := Classical.choice inferInstance
  obtain ⟨F, hF, hFm⟩ := exists_primitive_model B K f hf
  obtain ⟨H, hH, hHm⟩ := exists_primitive_model B K h hh
  let E := (finSuccEquiv k n).symm
  have hp (l : ℕ) : (F ^ l).IsPrimitive := by
    induction l with
    | zero => simp
    | succ l ih => simpa only [pow_succ] using ih.mul hF
  have hdiv : F ^ e ∣ H := by
    apply (hp e).dvd_of_fraction_map_dvd_fraction_map (K := K)
    rw [Polynomial.map_pow]
    exact (hFm.pow_pow.dvd.trans hd).trans hHm.dvd'
  have hdiv' : (E F) ^ e ∣ E H := by simpa only [map_pow] using map_dvd E hdiv
  have hnF : E F ≠ 0 := (map_ne_zero_iff _ E.injective).mpr hF.ne_zero
  have hnH : E H ≠ 0 := (map_ne_zero_iff _ E.injective).mpr hH.ne_zero
  refine ⟨E F, E H, ?_, ?_, ?_, ?_, hdiv', fun w ↦ weighted_degree_factor_with_multiplicity
    w _ _ e hnF hnH hdiv', ?_⟩
  · simpa only [E, AlgEquiv.apply_symm_apply] using hF
  · simpa only [E, AlgEquiv.apply_symm_apply] using hH
  · simpa only [E, AlgEquiv.apply_symm_apply] using hFm
  · simpa only [E, AlgEquiv.apply_symm_apply] using hHm
  · rcases Nat.eq_zero_or_pos e with rfl | he
    · simp only [Nat.cast_zero, zero_mul]
      exact add_nonneg (MvPolynomial.logHeight_nonneg _) (by positivity)
    · exact multivariate_factor_height_with_multiplicity _ _ he hnF hnH hdiv'

/-- The selected component of a cut ideal of arbitrary codimension over a
finite generic projection has a primitive projected norm equation. Its
local intersection length multiplies every block degree and the global
coefficient height, including the coefficients in the base parameters. -/
theorem genericallyFinite_primitive_projection_bounds
    (k K R : Type*) [Field k] [NumberField k] [Field K] [Infinite K] [CommRing R] {n : ℕ}
    [Algebra (MvPolynomial (Fin n) k) K] [IsFractionRing (MvPolynomial (Fin n) k) K]
    (J p : Ideal R) [p.IsPrime] (hJ : J ≤ p) (S : Submonoid (R ⧸ J))
    (hS : Disjoint (S : Set (R ⧸ J)) (p.map (Ideal.Quotient.mk J) : Set (R ⧸ J)))
    [Algebra K (Localization S)] [Module.Finite K (Localization S)] (a : Localization S) :
    let B := MvPolynomial (Fin n) k
    let C := Localization S
    let q := (p.map (Ideal.Quotient.mk J)).map (algebraMap _ C)
    let L := Localization.AtPrime p
    let e := (Module.length L (L ⧸ J.map (algebraMap R L))).toNat
    ∃ F H : MvPolynomial (Fin (n + 1)) k,
      ((finSuccEquiv k n) F).IsPrimitive ∧ ((finSuccEquiv k n) H).IsPrimitive ∧
      Associated (((finSuccEquiv k n) F).map (algebraMap B K))
        ((Algebra.lsmul K K (C ⧸ q) a).charpoly) ∧
      Associated (((finSuccEquiv k n) H).map (algebraMap B K))
        ((Algebra.lsmul K K C a).charpoly) ∧
      F ^ e ∣ H ∧ (∀ w, e * F.weightedTotalDegree w ≤ H.weightedTotalDegree w) ∧
      e * F.logHeight ≤ H.logHeight + Module.finrank ℚ k *
        ((∏ j, (H.degreeOf j + 1) : ℕ) - 1 : ℕ) * Real.log 2 := by
  classical
  intro B C q L e
  let x (_ : Unit) := a
  obtain ⟨_, _, h⟩ := genericallyFinite_component_normForm K R J p hJ S hS x
  have hd := map_dvd (Polynomial.mapRingHom (MvPolynomial.eval fun _ : Unit ↦ (1 : K))) h
  let v := Algebra.lsmul K K (C ⧸ q) a
  let u := Algebra.lsmul K K C a
  apply exists_primitive_models_with_degree_height k K v.charpoly u.charpoly
    (LinearMap.charpoly_monic v).ne_zero (LinearMap.charpoly_monic u).ne_zero e
  simpa only [Polynomial.coe_mapRingHom, Polynomial.map_pow, sliceNormPolynomial_specialize,
    Finset.univ_unique, Finset.sum_singleton, one_smul, x] using hd

end GonalityDensity

#print axioms GonalityDensity.genericallyFinite_primitive_projection_bounds
