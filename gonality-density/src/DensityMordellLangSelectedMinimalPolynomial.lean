import DensityMordellLangSelectedTraceEquation
import DensityMordellLangGenericSeparatorResidues

namespace GonalityDensity

open MvPolynomial
open scoped Polynomial

/-- The selected minimal polynomial of a separator gives a bounded equation
vanishing on the selected generic residue and nonvanishing on every other
component. This polynomial is a factor of the original annihilator. -/
theorem exists_bounded_selected_minimal_polynomial
    {k A : Type*} [Field k] [NumberField k] {n : ℕ}
    [CommRing A] [Algebra (FractionRing (MvPolynomial (Fin n) k)) A]
    [Module.Finite (FractionRing (MvPolynomial (Fin n) k)) A]
    (p : MaximalSpectrum A) (t : A)
    (P : MvPolynomial (Fin (n+1)) k) (hP : P ≠ 0)
    (hVan : Polynomial.aeval t
      (normVariableMap (K := FractionRing (MvPolynomial (Fin n) k)) P) = 0)
    (hdistinct : ∀ q : MaximalSpectrum A, q ≠ p →
      minpoly (FractionRing (MvPolynomial (Fin n) k)) (Ideal.Quotient.mk q.asIdeal t) ≠
        minpoly (FractionRing (MvPolynomial (Fin n) k)) (Ideal.Quotient.mk p.asIdeal t)) :
    let K := FractionRing (MvPolynomial (Fin n) k)
    ∃ F : MvPolynomial (Fin (n+1)) k,
      F ≠ 0 ∧ ((finSuccEquiv k n) F).IsPrimitive ∧ F ∣ P ∧
      Associated (normVariableMap (K := K) F) (minpoly K (Ideal.Quotient.mk p.asIdeal t)) ∧
      (∀ w : Fin (n+1) → ℕ, F.weightedTotalDegree w ≤ P.weightedTotalDegree w) ∧
      F.logHeight ≤ P.logHeight +
        Module.finrank ℚ k * (2 * ∑ j, P.degreeOf j : ℕ) * Real.log 2 ∧
      ∀ q : MaximalSpectrum A,
        Ideal.Quotient.mk q.asIdeal (Polynomial.aeval t (normVariableMap (K := K) F)) = 0 ↔ q = p := by
  classical
  intro K
  let m := minpoly K (Ideal.Quotient.mk p.asIdeal t)
  let H := normVariableMap (K := K) P
  have hH : H ≠ 0 := normVariableMap_ne_zero P hP
  letI : Field (A ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  have hInt : IsIntegral K (Ideal.Quotient.mk p.asIdeal t) :=
    Algebra.IsIntegral.isIntegral (R := K) _
  have hm : Irreducible m := minpoly.irreducible hInt
  have hmap (q : MaximalSpectrum A) (G : K[X]) :
      Ideal.Quotient.mk q.asIdeal (Polynomial.aeval t G) =
        Polynomial.aeval (Ideal.Quotient.mk q.asIdeal t) G :=
    (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ K q.asIdeal) t G).symm
  have hdiv : m ∣ H := by
    apply minpoly.dvd
    rw [← hmap,hVan,map_zero]
  have hdiv' : m^1 ∣ H := by simpa only [pow_one] using hdiv
  obtain ⟨F,Q,hF,_,hFmap,_,_,_,_⟩ :=
    exists_primitive_models_with_degree_height k K (n := n) m H hm.ne_zero hH 1 hdiv'
  have hFP : F ∣ P := by
    let E := finSuccEquiv k n
    have hh : E F ∣ E P := hF.dvd_of_fraction_map_dvd_fraction_map (K := K)
      (hFmap.dvd.trans hdiv)
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd E.symm hh
  have hF0 : F ≠ 0 := fun h ↦ hF.ne_zero (by simp [h])
  have hD1 : F ^ 1 ∣ P := by simpa only [pow_one] using hFP
  change Associated (normVariableMap (K := K) F) m at hFmap
  refine ⟨F,hF0,hF,hFP,hFmap,?_,?_,?_⟩
  · intro w
    simpa only [one_mul] using weighted_degree_factor_with_multiplicity w F P 1 hF0 hP hD1
  · simpa only [Nat.cast_one,one_mul] using
      factor_height_with_multiplicity_le_partial_degrees F P hF0 hP hD1
  · intro q
    rw [hmap]
    constructor
    · intro hz
      by_contra hn
      letI : Field (A ⧸ q.asIdeal) := Ideal.Quotient.field q.asIdeal
      let g := minpoly K (Ideal.Quotient.mk q.asIdeal t)
      have hd : g ∣ m := (minpoly.dvd K _ hz).trans hFmap.dvd
      have hintegral : IsIntegral K (Ideal.Quotient.mk q.asIdeal t) :=
        Algebra.IsIntegral.isIntegral (R := K) _
      have hgm : g = m := Polynomial.eq_of_monic_of_associated
        (minpoly.monic hintegral) (minpoly.monic hInt)
        ((minpoly.irreducible hintegral).associated_of_dvd hm hd)
      exact hdistinct q hn hgm
    · rintro rfl
      obtain ⟨V,hV⟩ := hFmap.dvd'
      rw [hV,map_mul,show Polynomial.aeval (Ideal.Quotient.mk q.asIdeal t) m = 0 from minpoly.aeval _ _,zero_mul]

end GonalityDensity

#print axioms GonalityDensity.exists_bounded_selected_minimal_polynomial
