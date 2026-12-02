import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.InfiniteOrder
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount

/-! # The rational torsion and point of infinite order in Remark 4.4

The point groups at the good primes 2 and 5 have orders 3 and 7. A prime
divisor of the order of a rational torsion point would have to divide both
`2 * 3` and `5 * 7`. The finite point counts include the point at infinity.

This follows the two-prime torsion certificate in Tau Ceti's
`MordellWeil.WorkedExamples.X3SubXAddOne.Torsion`.
-/

namespace Remark44

open WeierstrassCurve IsDedekindDomain

/-- The model (y^2+y=x^3+2x) used in Remark 4.4. -/
def equation (R : Type*) [CommRing R] : WeierstrassCurve R :=
  ⟨0, 0, 1, 2, 0⟩

instance rationalEquation_isElliptic : (equation ℚ).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  norm_num [equation, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]

private theorem nonsingular {x y : ℚ} (h : y ^ 2 + y = x ^ 3 + 2 * x) :
    (equation ℚ).toAffine.Nonsingular x y := by
  apply Affine.equation_iff_nonsingular_of_Δ_ne_zero (isUnit_Δ (W := equation ℚ)).ne_zero |>.mp
  rw [Affine.equation_iff]
  simpa [equation, sub_eq_zero] using h

/-- The point ((0,0)) on the rational model. -/
def rationalPoint : (equation ℚ).toAffine.Point :=
  .some 0 0 (nonsingular (by norm_num))

private instance prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

@[simp] theorem equation_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (equation R).map f = equation S := by
  ext <;> simp [equation, map_ofNat]

private theorem equation_baseChange_rat : (equation ℤ).baseChange ℚ = equation ℚ :=
  equation_map (algebraMap ℤ ℚ)

private theorem equation_discriminant_int : (equation ℤ).Δ = -539 := by
  norm_num [equation, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]

private instance elliptic_zmod_two : (equation (ZMod 2)).IsElliptic := by
  rw [isElliptic_iff]
  decide

private instance elliptic_zmod_five : (equation (ZMod 5)).IsElliptic := by
  rw [isElliptic_iff]
  decide

private theorem card_point_zmod (p : ℕ) [Fact p.Prime] [(equation (ZMod p)).IsElliptic] :
    Nat.card (equation (ZMod p)).toAffine.Point =
      Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + 2 * xy.1} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod p × ZMod p ↦ xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + 2 * xy.1)
      (fun xy => by rw [Affine.equation_iff]; simp [equation])),
    Nat.card_eq_fintype_card]

/-- The good reduction at 2 has three points, including infinity. -/
theorem card_point_zmod_two : Nat.card (equation (ZMod 2)).toAffine.Point = 3 := by
  rw [card_point_zmod]
  decide

/-- The good reduction at 5 has seven points, including infinity. -/
theorem card_point_zmod_five : Nat.card (equation (ZMod 5)).toAffine.Point = 7 := by
  rw [card_point_zmod]
  decide

/-- The rational torsion is trivial, by good reduction at 2 and 5. -/
theorem rationalTorsion_eq_bot : AddCommGroup.torsion (equation ℚ).toAffine.Point = ⊥ := by
  classical
  rw [← equation_baseChange_rat]
  let v := HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp Nat.prime_two))
  let w := HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp Nat.prime_five))
  have hv : v.asIdeal = Ideal.span {(2 : ℤ)} := rfl
  have hw : w.asIdeal = Ideal.span {(5 : ℤ)} := rfl
  have := (equation ℤ).isElliptic_integralModel_baseChange (K := ℚ) v (by
    rw [equation_discriminant_int, hv, Ideal.mem_span_singleton]
    norm_num)
  have := (equation ℤ).isElliptic_integralModel_baseChange (K := ℚ) w (by
    rw [equation_discriminant_int, hw, Ideal.mem_span_singleton]
    norm_num)
  apply le_antisymm ?_ bot_le
  intro P hP
  apply AddSubgroup.mem_bot.mpr
  by_contra hP0
  exact Affine.Point.not_isOfFinAddOrder_of_coprime v w
    (p := 2) (q := 5) (m := 3) (n := 7) hP0
    (hv ▸ Ideal.mem_span_singleton_self _) (hw ▸ Ideal.mem_span_singleton_self _)
    (by norm_num)
    (by simpa only [equation_map, card_point_zmod_two] using
      (equation ℤ).card_nsmul_reductionHom_baseChange_eq_zero v 2 hv P)
    (by simpa only [equation_map, card_point_zmod_five] using
      (equation ℤ).card_nsmul_reductionHom_baseChange_eq_zero w 5 hw P) hP

/-- The rational point \((0,0)\) has infinite order. -/
theorem rationalPoint_infiniteOrder : ¬ IsOfFinAddOrder rationalPoint := by
  intro h
  have ht : rationalPoint ∈ AddCommGroup.torsion (equation ℚ).toAffine.Point := h
  rw [rationalTorsion_eq_bot] at ht
  exact Affine.Point.some_ne_zero _ (AddSubgroup.mem_bot.mp ht)

/-- The rational point group is infinite. -/
theorem rationalPoints_infinite : Infinite (equation ℚ).toAffine.Point :=
  Infinite.of_injective (fun n : ℕ => n • rationalPoint)
    (injective_nsmul_iff_not_isOfFinAddOrder.mpr rationalPoint_infiniteOrder)

end Remark44

#print axioms Remark44.rationalTorsion_eq_bot
#print axioms Remark44.rationalPoint_infiniteOrder
#print axioms Remark44.rationalPoints_infinite
