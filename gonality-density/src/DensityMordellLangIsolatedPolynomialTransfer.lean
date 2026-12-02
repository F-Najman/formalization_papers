import DensityMordellLangFiniteChartTransfer
import DensityMordellLangIsolatedDeformation

/-! # Specializing to one isolated closed intersection point -/

namespace GonalityDensity

open scoped Polynomial
open Polynomial

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The generic cut characteristic polynomial controls the whole local special intersection
algebra at an isolated closed point. Positive-dimensional components elsewhere in the
special fibre are allowed. -/
theorem isolated_charpoly_dvd_first_deformation_coefficient_of_polynomial_cuts
    {k : Type*} [Field k] {m : ℕ} (g : Fin m → MvPolynomial (Fin m) k[X]) (v : Fin m)
    [Module.Finite (FractionRing k[X]) (MvPolynomial (Fin m) (FractionRing k[X]) ⧸
      Ideal.span (Set.range (fun j ↦ MvPolynomial.map (algebraMap k[X] (FractionRing k[X])) (g j))))]
    (p : Ideal (MvPolynomial (Fin m) k)) [p.IsMaximal] :
    let E := FractionRing k[X]
    let P := MvPolynomial (Fin m) k
    let f i := MvPolynomial.map (Polynomial.evalRingHom (0 : k)) (g i)
    let I₀ := Ideal.span (Set.range f)
    let L := Localization.AtPrime p
    let Q := I₀.map (algebraMap P L)
    let IE := Ideal.span (Set.range (fun j ↦ MvPolynomial.map (algebraMap k[X] E) (g j)))
    p ∈ I₀.minimalPrimes →
    ∀ D : Polynomial (Polynomial k), D ≠ 0 →
      (Algebra.lmul E (MvPolynomial (Fin m) E ⧸ IE)
        (Ideal.Quotient.mk IE (MvPolynomial.X v))).charpoly ∣
        deformationParameterMap (algebraMap k[X] E X) D →
      D.trailingCoeff ≠ 0 ∧
        ∃ hFin : Module.Finite k (L ⧸ Q),
          letI : Module.Finite k (L ⧸ Q) := hFin
          (Algebra.lmul k (L ⧸ Q)
            (Ideal.Quotient.mk Q (algebraMap P L (MvPolynomial.X v)))).charpoly ∣ D.trailingCoeff := by
  classical
  intro E P f I₀ L Q IE hp D hD hdiv
  let hFin := finite_isolated_cut_algebra I₀ p hp
  have hseq := (regular_cuts_at_isolated_point f p hp).toIsWeaklyRegular
  have hsurj := isolated_cut_polynomials_surjective I₀ p hp
  obtain ⟨hn,hs⟩ := chart_charpoly_dvd_first_deformation_coefficient g v L hseq hsurj D hD hdiv
  exact ⟨hn,hFin,hs⟩

end GonalityDensity

#print axioms GonalityDensity.isolated_charpoly_dvd_first_deformation_coefficient_of_polynomial_cuts
