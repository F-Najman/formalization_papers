import IgusaLegendreHasse
import IgusaPrincipalMassDeuring
import IgusaSmallCharacteristic
import Mathlib.Algebra.Polynomial.Taylor

/-! # Supersingular discs in the Legendre family

The formal group Hasse invariant of the family λ+t has a simple zero
at every supersingular smooth Legendre parameter in odd characteristic.
-/

open TauCeti PowerSeries IsLocalRing
open IgusaLegendreHasse IgusaPrimitiveChart IgusaPrincipalMass
open scoped PowerSeries
namespace IgusaLegendreDisc
noncomputable section

/-- The coefficient identity over an integral base follows on its fraction field. -/
theorem hasse_eq_binomial_domain {R : Type*} [CommRing R] [IsDomain R]
    (l : R) {p m : ℕ} [Fact p.Prime] [CharP R p]
    (hp : p = 2*m+1) (h2 : (2:R) ≠ 0) :
    coeff (p-1) (legendre l).formalGroup.invariantDifferential =
      (-1 : R)^m * ∑ i ∈ Finset.range (m+1), (m.choose i : R)^2 * l^i := by
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  let : CharP (FractionRing R) p := charP_of_injective_ringHom hf p
  have ht : (2 : FractionRing R) ≠ 0 := by
    intro h
    apply h2
    exact hf (by simpa only [map_ofNat, map_zero] using h)
  apply hf
  have h := hasse_eq_binomial (f l) hp ht
  rw [← map_legendre, WeierstrassCurve.map_formalGroup, ← FormalGroup.map_invariantDifferential,
    coeff_map] at h
  simpa only [map_mul, map_pow, map_neg, map_one, map_sum, map_natCast] using h

variable {K : Type*} [Field K]

theorem hasse_eq_deuring (l : K) {p m : ℕ} [Fact p.Prime] [CharP K p]
    (hp : p = 2*m+1) (h2 : (2:K) ≠ 0) :
    coeff (p-1) (legendre l).formalGroup.invariantDifferential =
      (-1 : K)^m * (deuringPolynomial K m).eval l := by
  rw [hasse_eq_binomial l hp h2]
  simp [deuringPolynomial, Polynomial.eval_finsetSum]

/-- At λ+t the polynomial expansion is the Taylor polynomial at λ. -/
theorem hasse_on_disc (l : K) {p m : ℕ} [Fact p.Prime] [CharP K p]
    (hp : p = 2*m+1) (h2 : (2:K) ≠ 0) :
    coeff (p-1) (legendre (X+C l)).formalGroup.invariantDifferential =
      (-1 : K⟦X⟧)^m * ((Polynomial.taylor l (deuringPolynomial K m) : Polynomial K) : K⟦X⟧) := by
  let : CharP K⟦X⟧ p := charP_of_injective_ringHom C_injective p
  have ht : (2 : K⟦X⟧) ≠ 0 := by
    intro h
    exact h2 (by simpa only [map_ofNat, map_zero] using congrArg (constantCoeff (R := K)) h)
  rw [hasse_eq_binomial_domain _ hp ht]
  congr 1
  simp [deuringPolynomial, Polynomial.taylor_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have h : ((↑(m.choose i) : Polynomial K) : K⟦X⟧) = (m.choose i : K⟦X⟧) :=
    map_natCast (Polynomial.coeToPowerSeries.ringHom (R := K)) _
  rw [h]

/-- A series on a disc with zero constant term and nonzero linear term is a uniformizer. -/
theorem irreducible_of_simple_zero (s : K⟦X⟧) (h0 : constantCoeff s = 0)
    (h1 : coeff 1 s ≠ 0) : Irreducible s := by
  obtain ⟨v,rfl⟩ := X_dvd_iff.mpr h0
  have h : IsUnit v := isUnit_iff_constantCoeff.mpr ((isUnit_iff_ne_zero).mpr (by
    intro h
    have hh := coeff_X_pow_mul v 1 0
    exact h1 ((by simpa only [zero_add, pow_one, coeff_zero_eq_constantCoeff_apply] using hh :
      coeff 1 (X*v) = constantCoeff v).trans h)))
  exact (irreducible_mul_isUnit h).mpr irreducible_X

/-- The actual Hasse invariant is a uniformizer on the disc through a supersingular
Legendre parameter. -/
theorem hasse_irreducible (l : K) [(legendre l).IsElliptic] {p m : ℕ}
    [Fact p.Prime] [CharP K p] (hp : p = 2*m+1) (h2 : (2:K) ≠ 0)
    (hs : (legendre l).IsSupersingular p) :
    Irreducible (coeff (p-1) (legendre (X+C l)).formalGroup.invariantDifferential) := by
  have hz := ((legendre l).isSupersingular_iff_coeff_invariantDifferential_formalGroup_eq_zero).mp hs
  rw [hasse_eq_deuring l hp h2] at hz
  have hr : (deuringPolynomial K m).eval l = 0 :=
    (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hd := deuringPolynomial_eval_derivative_ne_zero (Fact.out : p.Prime)
    (show 2*m < p by omega) hr
  rw [hasse_on_disc l hp h2]
  apply (irreducible_isUnit_mul ((isUnit_one.neg).pow m)).mpr
  apply irreducible_of_simple_zero
  · simpa only [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.taylor_coeff_zero] using hr
  · simpa only [Polynomial.coeff_coe, Polynomial.taylor_coeff_one] using hd

private theorem special (l : K) :
    (legendre (X+C l)).map constantCoeff = legendre l := by simp [map_legendre]

instance (l : K) [(legendre l).IsElliptic] : (legendre (X+C l)).IsElliptic :=
  IgusaSmallCharacteristic.elliptic_of_special _ (special l)

local instance discChar (p : ℕ) [CharP K p] : CharP K⟦X⟧ p :=
  charP_of_injective_ringHom C_injective p

local instance residueChar (p : ℕ) [CharP K p] : CharP (ResidueField K⟦X⟧) p :=
  charP_of_injective_ringHom (PowerSeries.residueFieldOfPowerSeries (k := K)).symm.toRingHom.injective p

local instance discComplete : IsAdicComplete (maximalIdeal K⟦X⟧) K⟦X⟧ := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  infer_instance

/-- All primitive Igusa charts of the Legendre disc through a supersingular parameter. -/
theorem chart (l : K) [(legendre l).IsElliptic] {p m : ℕ} [Fact p.Prime] [CharP K p]
    (hp : p = 2*m+1) (h2 : (2:K) ≠ 0) (hs : (legendre l).IsSupersingular p) (r : ℕ) :
    Chart (primitive (verschiebungSeries (legendre (X+C l)).formalGroup p) r)
      ((p-1)*p^r) :=
  primitive_chart_of_supersingular _ p
    (IgusaSmallCharacteristic.supersingular_residue (legendre l) (special l) p hs)
    (hasse_irreducible l hp h2 hs) r

end
end IgusaLegendreDisc
