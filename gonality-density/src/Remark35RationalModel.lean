import TauCeti.FieldTheory.GaloisGroups.Certificate.Cyclic.Basic
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import TauCeti.FieldTheory.FunctionField.Gonality.Extension

/-! # The plane quintic used for the level-25 modular upper bound

The equation is the optimized model from the Sutherland–van Hoeij equation table.
Its quintic specialization at `u = 1` is Lehmer's cyclic quintic.
-/

open Polynomial TauCeti
open scoped Polynomial IntermediateField

namespace Remark35Rational

noncomputable section

abbrev Base := ℚ[X]

def planePolynomial (u : R) [CommRing R] : R[X] :=
  C u * X ^ 5 + C (u^4 - 2*u^3 - u^2 + 2*u + 1) * X^4 -
  C (2*u^6 - 2*u^4 + 4*u^3 + 2*u^2 - 2) * X^3 +
  C (u^8 + u^7 - 2*u^6 + u^5 - u^4 - u^3 - 2*u^2 - u + 1) * X^2 +
  C (u^8 + u^7 + 2*u^6 + u^5 - 2*u^4 + u^3 - u^2) * X + C (u^6)

theorem map_planePolynomial {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u : R) : (planePolynomial u).map f = planePolynomial (f u) := by
  simp [planePolynomial, map_ofNat]

private theorem planePolynomial_natDegree {R : Type*} [CommRing R] {u : R} (hu : u ≠ 0) :
    (planePolynomial u).natDegree = 5 := by
  unfold planePolynomial
  compute_degree!

private theorem planePolynomial_leadingCoeff {R : Type*} [CommRing R] {u : R} (hu : u ≠ 0) :
    (planePolynomial u).leadingCoeff = u := by
  rw [leadingCoeff, planePolynomial_natDegree hu]
  norm_num only [planePolynomial, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C, ite_eq_left, ite_eq_right, mul_zero, mul_one, sub_zero, add_zero]

private theorem cyclicQuintic_irreducible : Irreducible (planePolynomial (1 : ℚ)) := by
  let q : ℤ[X] := X ^ 5 + X ^ 4 - 4 * X ^ 3 - 3 * X ^ 2 + 3 * X + 1
  have hm : q.Monic := by dsimp [q]; monicity!
  have hmap : q.map (Int.castRingHom (ZMod 2)) = (X ^ 5 + X ^ 4 + X ^ 2 + X + 1 : (ZMod 2)[X]) := by
    dsimp [q]
    norm_num
    linear_combination (-2 * X ^ 3 - 2 * X ^ 2 + X : (ZMod 2)[X]) *
      (CharTwo.two_eq_zero : (2 : (ZMod 2)[X]) = 0)
  have hq : Irreducible q := by
    apply hm.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
    rw [hmap]
    exact Polynomial.irreducible_X5_add_X4_sub_4X3_sub_3X2_add_3X_add_1_zmod_two
  have hs : q.map (algebraMap ℤ ℚ) = planePolynomial (1 : ℚ) := by
    norm_num [q, planePolynomial, C_ofNat]
    ring
  exact hs ▸ (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hq

private theorem planePolynomial_primitive : (planePolynomial (X : Base)).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro a ha
  have h := (C_dvd_iff_dvd_coeff _ _).mp ha
  have hx : a ∣ (X : Base) := by
    have hl := planePolynomial_leadingCoeff (show (X : Base) ≠ 0 from X_ne_zero)
    rw [leadingCoeff, planePolynomial_natDegree (show (X : Base) ≠ 0 from X_ne_zero)] at hl
    exact hl ▸ h 5
  by_contra hn
  have hxa : (X : Base) ∣ a := (irreducible_X.dvd_iff.mp hx).resolve_left hn |>.dvd
  have hc := X_dvd_iff.mp (hxa.trans (h 4))
  rw [coeff_zero_eq_eval_zero] at hc
  change ((evalRingHom 0) ((planePolynomial (X : Base)).coeff 4)) = 0 at hc
  rw [← coeff_map, map_planePolynomial, show evalRingHom 0 (X : Base) = 0 by simp] at hc
  norm_num only [planePolynomial, zero_pow, Nat.succ_ne_zero, mul_zero, sub_zero, add_zero,
    zero_add, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul, coeff_X, coeff_C,
    Nat.reduceEqDiff, ite_false, ite_true, C_eq_zero, zero_mul] at hc
  simp at hc

private theorem planePolynomial_irreducible : Irreducible (planePolynomial (X : Base)) := by
  let φ : Base →+* ℚ := evalRingHom 1
  let f := planePolynomial (X : Base)
  have hs : f.map φ = planePolynomial (1 : ℚ) := by rw [map_planePolynomial]; simp [φ]
  have hu : φ f.leadingCoeff ≠ 0 := by
    rw [planePolynomial_leadingCoeff X_ne_zero]; simp [φ]
  refine ⟨fun h ↦ cyclicQuintic_irreducible.not_isUnit (hs ▸ h.map (mapRingHom φ)), ?_⟩
  intro g h hgh
  have hlead : φ g.leadingCoeff * φ h.leadingCoeff ≠ 0 := by
    simpa only [← map_mul, ← leadingCoeff_mul, ← hgh] using hu
  have hgdeg := (natDegree_map_eq_iff (f := φ) (p := g)).mpr (Or.inl (left_ne_zero_of_mul hlead))
  have hhdeg := (natDegree_map_eq_iff (f := φ) (p := h)).mpr (Or.inl (right_ne_zero_of_mul hlead))
  have hh : IsUnit (g.map φ) ∨ IsUnit (h.map φ) := cyclicQuintic_irreducible.isUnit_or_isUnit (by
    rw [← Polynomial.map_mul, ← hgh]
    exact hs.symm)
  have hprimitive : f.IsPrimitive := planePolynomial_primitive
  rcases hh with hg | hh
  · left
    have hgd := hgdeg ▸ natDegree_eq_of_degree_eq_some (isUnit_iff_degree_eq_zero.mp hg)
    rw [eq_C_of_natDegree_eq_zero hgd, isUnit_C]
    exact isPrimitive_iff_isUnit_of_C_dvd.mp hprimitive _ ⟨h, hgh.trans (by rw [← eq_C_of_natDegree_eq_zero hgd])⟩
  · right
    have hhd := hhdeg ▸ natDegree_eq_of_degree_eq_some (isUnit_iff_degree_eq_zero.mp hh)
    rw [eq_C_of_natDegree_eq_zero hhd, isUnit_C]
    exact isPrimitive_iff_isUnit_of_C_dvd.mp hprimitive _ ⟨g, hgh.trans ((mul_comm g h).trans (by rw [← eq_C_of_natDegree_eq_zero hhd]))⟩

abbrev polynomial : (RatFunc ℚ)[X] := planePolynomial RatFunc.X

instance polynomial_irreducible : Fact (Irreducible polynomial) := by
  constructor
  have h := (planePolynomial_primitive.irreducible_iff_irreducible_map_fraction_map
    (K := RatFunc ℚ)).mp planePolynomial_irreducible
  rw [map_planePolynomial, RatFunc.algebraMap_X] at h
  exact h

/-- The function field of the explicit plane quintic. -/
abbrev PlaneField := AdjoinRoot polynomial

abbrev u : PlaneField := algebraMap (RatFunc ℚ) PlaneField RatFunc.X
abbrev v : PlaneField := AdjoinRoot.root polynomial

local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ

local instance : Algebra ℚ PlaneField := AdjoinRoot.instAlgebra polynomial


theorem u_transcendental : Transcendental ℚ u :=
  (transcendental_algebraMap_iff (algebraMap (RatFunc ℚ) PlaneField).injective).mpr
    RatFunc.transcendental_X

theorem plane_equation : (planePolynomial u).eval v = 0 := by
  rw [← map_planePolynomial, eval_map, ← aeval_def, AdjoinRoot.aeval_eq]
  exact AdjoinRoot.mk_self

theorem planeField_degree : Module.finrank (RatFunc ℚ) PlaneField = 5 := by
  rw [(AdjoinRoot.powerBasis polynomial_irreducible.out.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  exact planePolynomial_natDegree RatFunc.X_ne_zero

theorem planeField_gonality_le : gonality ℚ PlaneField ≤ 5 := by
  have he : Module.finrank ℚ⟮u⟯ PlaneField = Module.finrank (RatFunc ℚ) PlaneField := by
    rw [IntermediateField.finrank_adjoin_simple_algebraMap]
    rw [RatFunc.adjoin_X (K := ℚ), IntermediateField.finrank_top, one_mul]
  exact (gonality_le_finrank_adjoin u_transcendental).trans_eq (he.trans planeField_degree)

#print axioms polynomial_irreducible
#print axioms planeField_gonality_le

end
end Remark35Rational
