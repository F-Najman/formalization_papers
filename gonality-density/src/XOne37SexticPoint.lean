import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.FieldPoints
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.ResidueDegree
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.Div

/-!
# Binary polynomial certificates

Natural-number bits encode the coefficients of a polynomial over `ZMod 2`. The arithmetic
lemmas reduce certificate arithmetic to computations on the bit representation.
-/

open Polynomial

namespace SexticBinaryPolynomial

abbrev F₂ := ZMod 2

def bitValue (b : Bool) : F₂ := if b then 1 else 0

noncomputable def decode (a : ℕ) : F₂[X] :=
  Nat.binaryRec 0 (fun b _ p ↦ C (bitValue b) + X * p) a

@[simp] theorem decode_zero : decode 0 = 0 := rfl

theorem decode_bit (b : Bool) (n : ℕ) :
    decode (Nat.bit b n) = C (bitValue b) + X * decode n :=
  Nat.binaryRec_eq b n (.inl (by simp [bitValue]))

@[simp] theorem decode_one : decode 1 = 1 := by
  rw [show (1 : ℕ) = Nat.bit true 0 by rfl, decode_bit, decode_zero]
  simp [bitValue]

@[simp] theorem decode_two : decode 2 = X := by
  change decode (Nat.bit false 1) = X
  rw [decode_bit, decode_one]
  simp [bitValue]

theorem coeff_decode (a i : ℕ) : (decode a).coeff i = bitValue (a.testBit i) := by
  induction a using Nat.binaryRec generalizing i with
  | zero => simp [bitValue]
  | bit b n ih =>
    rw [decode_bit]
    cases i with
    | zero => simp
    | succ i => simp [Nat.testBit_bit_succ, ih]

@[simp] theorem decode_xor (a b : ℕ) : decode (a ^^^ b) = decode a + decode b := by
  ext i
  simp only [coeff_decode, coeff_add, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

@[simp] theorem decode_shift (a m : ℕ) : decode (a <<< m) = X ^ m * decode a := by
  ext i
  rw [coeff_decode, coeff_X_pow_mul', Nat.testBit_shiftLeft]
  by_cases h : m ≤ i <;> simp [h, coeff_decode, bitValue]

def mul (a b : ℕ) : ℕ :=
  Nat.binaryRec 0 (fun c _ q ↦ (if c then b else 0) ^^^ (q <<< 1)) a

@[simp] theorem decode_mul (a b : ℕ) : decode (mul a b) = decode a * decode b := by
  induction a using Nat.binaryRec with
  | zero => simp [mul]
  | bit c n ih =>
    have hm : mul (Nat.bit c n) b = (if c then b else 0) ^^^ (mul n b <<< 1) :=
      Nat.binaryRec_eq c n (.inl (by simp))
    rw [hm, decode_xor, decode_shift, ih, pow_one, decode_bit, add_mul, mul_assoc]
    cases c <;> simp [bitValue]

def square (a : ℕ) : ℕ :=
  Nat.binaryRec 0 (fun c _ q ↦ (if c then 1 else 0) ^^^ (q <<< 2)) a

@[simp] theorem decode_square (a : ℕ) : decode (square a) = decode a ^ 2 := by
  induction a using Nat.binaryRec with
  | zero => simp [square]
  | bit c n ih =>
    have hs : square (Nat.bit c n) = (if c then 1 else 0) ^^^ (square n <<< 2) :=
      Nat.binaryRec_eq c n (.inl (by simp))
    rw [hs, decode_xor, decode_shift, ih, decode_bit, add_pow_char, mul_pow]
    cases c <;> simp [bitValue]

def remainderStep (p q : ℕ) : ℕ :=
  if q.log2 ≤ p.log2 then p ^^^ (q <<< (p.log2 - q.log2)) else p

def rem (p q : ℕ) : ℕ :=
  (fun r ↦ remainderStep r q)^[p.log2 + 1] p

private theorem decode_remainderStep_modEq (p q : ℕ) :
    Ideal.Quotient.mk (Ideal.span {decode q}) (decode (remainderStep p q)) =
      Ideal.Quotient.mk (Ideal.span {decode q}) (decode p) := by
  unfold remainderStep
  split
  · rw [decode_xor, decode_shift, map_add, map_mul]
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)),
      mul_zero, add_zero]
  · rfl

theorem decode_rem_modEq (p q : ℕ) :
    Ideal.Quotient.mk (Ideal.span {decode q}) (decode (rem p q)) =
      Ideal.Quotient.mk (Ideal.span {decode q}) (decode p) := by
  unfold rem
  generalize p.log2 + 1 = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', decode_remainderStep_modEq, ih]

def frobResidue (q : ℕ) (n : ℕ) : ℕ :=
  (fun r ↦ rem (square r) q)^[n] 2

theorem frobResidue_spec (q n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {decode q}) (decode (frobResidue q n)) =
      Ideal.Quotient.mk (Ideal.span {decode q}) ((X : F₂[X]) ^ (2 ^ n)) := by
  induction n with
  | zero => simp [frobResidue]
  | succ n ih =>
    unfold frobResidue at *
    rw [Function.iterate_succ_apply', decode_rem_modEq, decode_square, map_pow, ih, pow_succ 2 n, pow_mul]
    simp only [map_pow]

theorem dvd_pow_sub_X (q n : ℕ) (h : frobResidue q n = 2) :
    decode q ∣ (X : F₂[X]) ^ (2 ^ n) - X := by
  have hc := frobResidue_spec q n
  rw [h, decode_two] at hc
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, ← hc, sub_self]

/-- Verification of a Bézout identity for a modular power. -/
theorem coprime_pow_sub_X (q n a b : ℕ)
    (h : (mul a q ^^^ mul b (frobResidue q n ^^^ 2)) = 1) :
    IsCoprime (decode q) ((X : F₂[X]) ^ (2 ^ n) - X) := by
  let I := Ideal.span ({decode q} : Set F₂[X])
  let mk := Ideal.Quotient.mk I
  have h₁ := congrArg decode h
  simp only [decode_xor, decode_mul, decode_two, decode_one] at h₁
  have h₂ := congrArg mk h₁
  have hq : mk (decode q) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simp only [map_add, map_mul, map_one, hq, mul_zero, zero_add] at h₂
  rw [frobResidue_spec] at h₂
  have h₃ : mk (1 - decode b * ((X : F₂[X]) ^ (2 ^ n) - X)) = 0 := by
    rw [CharTwo.sub_eq_add ((X : F₂[X]) ^ (2 ^ n)) X, map_sub, map_one, map_mul, map_add]
    change 1 - (mk (decode b) * (mk (X ^ (2 ^ n)) + mk X)) = 0
    rw [h₂, sub_self]
  obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h₃)
  refine ⟨a', decode b, ?_⟩
  linear_combination -ha'

theorem natDegree_decode (n : ℕ) (hn : n ≠ 0) : (decode n).natDegree = n.log2 := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) ?_
  · intro i hi
    rw [coeff_decode, Nat.testBit_eq_false_of_lt (Nat.lt_log2_self.trans_le
      (Nat.pow_le_pow_right (by decide) hi)), bitValue]
    rfl
  · apply le_natDegree_of_ne_zero
    simp [coeff_decode, Nat.testBit_log2 hn, bitValue]

theorem irreducible_decode (q : ℕ) (hq : q ≠ 0) (hd : 0 < q.log2)
    (hdiv : frobResidue q q.log2 = 2)
    (hcop : ∀ m, m ∣ q.log2 → m ≠ q.log2 →
      IsCoprime (decode q) ((X : F₂[X]) ^ (2 ^ m) - X)) :
    Irreducible (decode q) := by
  have hdeg := natDegree_decode q hq
  have hc : Nat.card F₂ = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  apply (irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (hdeg.symm ▸ hd)).mpr
  rw [hdeg, hc]
  exact ⟨dvd_pow_sub_X q q.log2 hdiv, hcop⟩

end SexticBinaryPolynomial

/-!
# The explicit degree-six point of Y₁(37)

This file verifies van Hoeij's sextic Tate curve and its marked point of order 37.
The primitive element used here is van Hoeij's parameter `c`.
The coordinate identities are checked by polynomial equalities modulo its sextic equation.

Check with `lake env lean /path/to/XOne37SexticPoint.lean` in a built Tau Ceti checkout
at commit 0f7badd622bda95ada899548faae284fd15f0cde (Lean 4.37.0-rc1).
-/

open Polynomial WeierstrassCurve CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace XOne37Sextic

noncomputable section

private def modelPolynomialInt : ℤ[X] :=
  X ^ 6 - 9 * X ^ 5 + 9 * X ^ 4 + 18 * X ^ 3 - 26 * X ^ 2 + 5 * X + 1

def fieldPolynomial : ℚ[X] := modelPolynomialInt.map (Int.castRingHom ℚ)

private theorem fieldPolynomial_formula :
    fieldPolynomial =
      X ^ 6 - 9 * X ^ 5 + 9 * X ^ 4 + 18 * X ^ 3 - 26 * X ^ 2 + 5 * X + 1 := by
  simp [fieldPolynomial, modelPolynomialInt]

private theorem modelPolynomialInt_monic : modelPolynomialInt.Monic := by
  unfold modelPolynomialInt
  monicity!

private theorem modTwo_irreducible : Irreducible (SexticBinaryPolynomial.decode 115) := by
  apply SexticBinaryPolynomial.irreducible_decode 115 (by decide) (by decide) (by decide +kernel)
  intro m hm hne
  change m ∣ 6 at hm
  change m ≠ 6 at hne
  have hpos : 0 < m := Nat.pos_of_dvd_of_pos hm (by decide)
  have hle : m ≤ 6 := Nat.le_of_dvd (by decide) hm
  interval_cases m
  · exact SexticBinaryPolynomial.coprime_pow_sub_X 115 1 1 23 (by decide +kernel)
  · exact SexticBinaryPolynomial.coprime_pow_sub_X 115 2 11 54 (by decide +kernel)
  · exact SexticBinaryPolynomial.coprime_pow_sub_X 115 3 31 38 (by decide +kernel)
  · norm_num at hm
  · norm_num at hm
  · exact (hne rfl).elim

private theorem modTwo_formula :
    modelPolynomialInt.map (Int.castRingHom (ZMod 2)) = SexticBinaryPolynomial.decode 115 := by
  have hdeg1 : (modelPolynomialInt.map (Int.castRingHom (ZMod 2))).natDegree = 6 := by
    rw [modelPolynomialInt_monic.natDegree_map]
    unfold modelPolynomialInt
    compute_degree!
  have hdeg2 : (SexticBinaryPolynomial.decode 115).natDegree = 6 :=
    SexticBinaryPolynomial.natDegree_decode 115 (by decide)
  ext i
  by_cases hi : 6 < i
  · rw [coeff_eq_zero_of_natDegree_lt (hdeg1 ▸ hi), coeff_eq_zero_of_natDegree_lt (hdeg2 ▸ hi)]
  · have hi' : i ≤ 6 := by omega
    interval_cases i <;>
      norm_num [modelPolynomialInt, ← C_ofNat, coeff_map, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
        coeff_X, coeff_one, SexticBinaryPolynomial.coeff_decode, SexticBinaryPolynomial.bitValue] <;> decide +kernel

theorem fieldPolynomial_irreducible : Irreducible fieldPolynomial := by
  unfold fieldPolynomial
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast modelPolynomialInt_monic.isPrimitive).mp
  exact Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _
    modelPolynomialInt_monic (modTwo_formula.symm ▸ modTwo_irreducible)

instance : Fact (Irreducible fieldPolynomial) := ⟨fieldPolynomial_irreducible⟩

abbrev Sextic := AdjoinRoot fieldPolynomial

def c : Sextic := AdjoinRoot.root fieldPolynomial

theorem degree_sextic : Module.finrank ℚ Sextic = 6 := by
  change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {fieldPolynomial}) = 6
  rw [finrank_quotient_span_eq_natDegree, fieldPolynomial_formula]
  compute_degree!

private theorem fieldPolynomial_monic : fieldPolynomial.Monic :=
  modelPolynomialInt_monic.map _

private theorem fieldPolynomial_natDegree : fieldPolynomial.natDegree = 6 := by
  rw [fieldPolynomial_formula]
  compute_degree!

private theorem root_relation : c ^ 6 - 9 * c ^ 5 + 9 * c ^ 4 + 18 * c ^ 3 -
    26 * c ^ 2 + 5 * c + 1 = 0 := by
  have h : aeval c fieldPolynomial = 0 := by
    change aeval (AdjoinRoot.root fieldPolynomial) fieldPolynomial = 0
    convert (AdjoinRoot.aeval_eq (f := fieldPolynomial) fieldPolynomial).trans AdjoinRoot.mk_self using 1
    rfl
  norm_num [fieldPolynomial_formula, map_ofNat] at h
  exact h

private theorem aeval_ne_zero_of_degree_lt (p : ℚ[X]) (hne : p ≠ 0) (hdeg : p.natDegree < 6) :
    aeval c p ≠ 0 := by
  change aeval (AdjoinRoot.root fieldPolynomial) p ≠ 0
  have hm := AdjoinRoot.mk_ne_zero_of_natDegree_lt fieldPolynomial_monic hne
    (fieldPolynomial_natDegree.symm ▸ hdeg)
  have h := AdjoinRoot.aeval_eq (f := fieldPolynomial) p
  have hh : aeval (AdjoinRoot.root fieldPolynomial) p = AdjoinRoot.mk fieldPolynomial p := by
    convert h using 1
    rfl
  rwa [hh]

def b : Sextic :=
  (93 * c ^ 5 - 785 * c ^ 4 + 558 * c ^ 3 + 596 * c ^ 2 - 70 * c - 30) / 139

def curve : WeierstrassCurve Sextic := tateNormalForm (1 - c) (-b)

local instance : DecidableEq Sextic := Classical.decEq Sextic

private theorem certified_double {W : WeierstrassCurve.Affine Sextic}
    {x y xx yy l : Sextic} (h : W.Nonsingular x y) (hh : W.Nonsingular xx yy)
    (hd : y - W.negY x y ≠ 0)
    (hl : l * (y - W.negY x y) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y)
    (hx : W.addX x x l = xx) (hy : W.addY x x y l = yy) :
    Affine.Point.some x y h + Affine.Point.some x y h = Affine.Point.some xx yy hh := by
  have hne := sub_ne_zero.mp hd
  have hs : W.slope x x y y = l := by
    rw [W.slope_of_Y_ne rfl hne]
    exact (eq_div_iff hd).mpr hl |>.symm
  rw [Affine.Point.add_self_of_Y_ne hne]
  simp only [hs, hx, hy]

private theorem certified_add {W : WeierstrassCurve.Affine Sextic}
    {x y x' y' xx yy l : Sextic}
    (h : W.Nonsingular x y) (h' : W.Nonsingular x' y') (hh : W.Nonsingular xx yy)
    (hd : x - x' ≠ 0) (hl : l * (x - x') = y - y')
    (hx : W.addX x x' l = xx) (hy : W.addY x x' y l = yy) :
    Affine.Point.some x y h + Affine.Point.some x' y' h' = Affine.Point.some xx yy hh := by
  have hne := sub_ne_zero.mp hd
  have hs : W.slope x x' y y' = l := by
    rw [W.slope_of_X_ne hne]
    exact (eq_div_iff hd).mpr hl |>.symm
  rw [Affine.Point.add_of_X_ne hne]
  simp only [hs, hx, hy]

/-! The following identities are polynomial certificates modulo the sextic relation. -/

private def discriminantValue : Sextic :=
  (816438519 / 139) * c ^ 5 - (8574770544 / 139) * c ^ 4 + (20230763821 / 139) * c ^ 3
      - (15697722416 / 139) * c ^ 2 + (2355550140 / 139) * c + (543455819 / 139)

private def c4Value : Sextic :=
  -(13816 / 139) * c ^ 5 + (150931 / 139) * c ^ 4 - (394812 / 139) * c ^ 3 + (338954 / 139) * c ^ 2
      - (52668 / 139) * c - (11869 / 139)

private theorem curve_discriminant : curve.Δ = discriminantValue := by
  simp only [curve, tateNormalForm, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, b, discriminantValue]
  linear_combination ((111310139088 / 51888844699) * c ^ 19 - (3695975371008 / 51888844699) * c ^ 18
      + (48380117353776 / 51888844699) * c ^ 17 - (311995709467560 / 51888844699) * c ^ 16
      + (1000598324059068 / 51888844699) * c ^ 15 - (1377514067742593 / 51888844699) * c ^ 14
      + (515260632457140 / 51888844699) * c ^ 13 - (485076065474131 / 51888844699) * c ^ 12
      + (2667723800251868 / 51888844699) * c ^ 11 - (4100690574692942 / 51888844699) * c ^ 10
      + (4961245551900514 / 51888844699) * c ^ 9 - (7683436751267063 / 51888844699) * c ^ 8
      + (11799438496494247 / 51888844699) * c ^ 7 - (17653480384648905 / 51888844699) * c ^ 6
      + (26500330559576290 / 51888844699) * c ^ 5 - (39820943011606653 / 51888844699) * c ^ 4
      + (59826207932967456 / 51888844699) * c ^ 3 - (89881050967781773 / 51888844699) * c ^ 2
      + (135033791627099155 / 51888844699) * c - (202872623246417579 / 51888844699)) * root_relation

private theorem curve_c4 : curve.c₄ = c4Value := by
  simp only [curve, tateNormalForm, c₄, b₂, b₄, b, c4Value]
  linear_combination ((138384 / 19321) * c ^ 4 - (1090704 / 19321) * c ^ 3 + (458416 / 19321) * c ^ 2
      - (895512 / 19321) * c + (1616792 / 19321)) * root_relation

private theorem discriminant_ne_zero : curve.Δ ≠ 0 := by
  rw [curve_discriminant]
  unfold discriminantValue
  let r : ℚ[X] := C (816438519 / 139) * X ^ 5 - C (8574770544 / 139) * X ^ 4 + C (20230763821 / 139) * X ^ 3
      - C (15697722416 / 139) * X ^ 2 + C (2355550140 / 139) * X + C (543455819 / 139)
  have hr : r.coeff 5 ≠ 0 := by
    norm_num [r, coeff_add, coeff_sub, coeff_neg, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  have hn : r ≠ 0 := fun he ↦ hr (by simp [he])
  have hdeg : r.natDegree < 6 := by dsimp only [r]; compute_degree!
  simpa [r] using aeval_ne_zero_of_degree_lt r hn hdeg

instance : curve.IsElliptic := ⟨isUnit_iff_ne_zero.mpr discriminant_ne_zero⟩

theorem curve_j : curve.j = -9317 := by
  have hj : curve.c₄ ^ 3 = (-9317 : Sextic) * curve.Δ := by
    rw [curve_c4, curve_discriminant]
    unfold c4Value discriminantValue
    linear_combination (-(2637223722496 / 2685619) * c ^ 9 + (62694954721344 / 2685619) * c ^ 8
      - (582290087908584 / 2685619) * c ^ 7 + (2814658911794851 / 2685619) * c ^ 6
      - (8337964298083409 / 2685619) * c ^ 5 + (17240511792380954 / 2685619) * c ^ 4
      - (28574752630171319 / 2685619) * c ^ 3 + (43413066934892996 / 2685619) * c ^ 2
      - (65130086610425034 / 2685619) * c + (97827851718154074 / 2685619)) * root_relation
  rw [WeierstrassCurve.j, hj, ← coe_Δ' curve]
  calc
    _ = ((↑curve.Δ'⁻¹ : Sextic) * ↑curve.Δ') * (-9317) := by ring
    _ = _ := by simp [discriminant_ne_zero]

private def x1 : Sextic :=
  0

private def y1 : Sextic :=
  0

private theorem nonsingular1 : curve.toAffine.Nonsingular x1 y1 := by
  apply (curve.toAffine.equation_iff_nonsingular_of_Δ_ne_zero discriminant_ne_zero).mp
  rw [curve.toAffine.equation_iff]
  simp only [curve, tateNormalForm, x1, y1, b]
  ring

def point : curve.toAffine.Point :=
  Affine.Point.some x1 y1 nonsingular1

private def x2 : Sextic :=
  b

private def y2 : Sextic :=
  (52 / 139) * c ^ 5 - (279 / 139) * c ^ 4 - (1078 / 139) * c ^ 3 + (2348 / 139) * c ^ 2
      - (495 / 139) * c - (93 / 139)

private theorem nonsingular2 : curve.toAffine.Nonsingular x2 y2 := by
  apply (curve.toAffine.equation_iff_nonsingular_of_Δ_ne_zero discriminant_ne_zero).mp
  rw [curve.toAffine.equation_iff]
  simp only [curve, tateNormalForm, x2, y2, b]
  linear_combination (-(4836 / 19321) * c ^ 5 + (25947 / 19321) * c ^ 4 + (100254 / 19321) * c ^ 3
      - (218364 / 19321) * c ^ 2 + (46035 / 19321) * c + (8649 / 19321)) * root_relation

private def point2 : curve.toAffine.Point :=
  Affine.Point.some x2 y2 nonsingular2

private def x4 : Sextic :=
  -(384 / 139) * c ^ 5 + (4156 / 139) * c ^ 4 - (10644 / 139) * c ^ 3 + (8964 / 139) * c ^ 2
      - (1370 / 139) * c - (329 / 139)

private def y4 : Sextic :=
  (11321 / 139) * c ^ 5 - (118766 / 139) * c ^ 4 + (279345 / 139) * c ^ 3 - (216072 / 139) * c ^ 2
      + (32433 / 139) * c + (7486 / 139)

private theorem nonsingular4 : curve.toAffine.Nonsingular x4 y4 := by
  apply (curve.toAffine.equation_iff_nonsingular_of_Δ_ne_zero discriminant_ne_zero).mp
  rw [curve.toAffine.equation_iff]
  simp only [curve, tateNormalForm, x4, y4, b]
  linear_combination ((70336512 / 2685619) * c ^ 9 - (1618043904 / 2685619) * c ^ 8 + (14365286352 / 2685619) * c ^ 7
      - (65623323744 / 2685619) * c ^ 6 + (184862020224 / 2685619) * c ^ 5
      - (357151124576 / 2685619) * c ^ 4 + (421212364513 / 2685619) * c ^ 3
      - (234346160292 / 2685619) * c ^ 2 + (27994371472 / 2685619) * c + (7510825657 / 2685619)) * root_relation

private def point4 : curve.toAffine.Point :=
  Affine.Point.some x4 y4 nonsingular4

private def x8 : Sextic :=
  -(123 / 139) * c ^ 5 + (1240 / 139) * c ^ 4 - (2545 / 139) * c ^ 3 + (1503 / 139) * c ^ 2
      - (24 / 139) * c - (50 / 139)

private def y8 : Sextic :=
  (1481 / 139) * c ^ 5 - (15535 / 139) * c ^ 4 + (36547 / 139) * c ^ 3 - (28278 / 139) * c ^ 2
      + (4242 / 139) * c + (984 / 139)

private theorem nonsingular8 : curve.toAffine.Nonsingular x8 y8 := by
  apply (curve.toAffine.equation_iff_nonsingular_of_Δ_ne_zero discriminant_ne_zero).mp
  rw [curve.toAffine.equation_iff]
  simp only [curve, tateNormalForm, x8, y8, b]
  linear_combination ((3267864 / 2685619) * c ^ 9 - (67114089 / 2685619) * c ^ 8 + (498566430 / 2685619) * c ^ 7
      - (1752558762 / 2685619) * c ^ 6 + (3783204505 / 2685619) * c ^ 5
      - (6193048540 / 2685619) * c ^ 4 + (7080510778 / 2685619) * c ^ 3
      - (4058461232 / 2685619) * c ^ 2 + (502168000 / 2685619) * c + (131902064 / 2685619)) * root_relation

private def point8 : curve.toAffine.Point :=
  Affine.Point.some x8 y8 nonsingular8

private def x16 : Sextic :=
  (144 / 139) * c ^ 5 - (1072 / 139) * c ^ 4 - (526 / 139) * c ^ 3 + (3241 / 139) * c ^ 2
      - (911 / 139) * c - (172 / 139)

private def y16 : Sextic :=
  (486 / 139) * c ^ 5 - (4313 / 139) * c ^ 4 + (4723 / 139) * c ^ 3 + (1191 / 139) * c ^ 2
      - (729 / 139) * c - (94 / 139)

private theorem nonsingular16 : curve.toAffine.Nonsingular x16 y16 := by
  apply (curve.toAffine.equation_iff_nonsingular_of_Δ_ne_zero discriminant_ne_zero).mp
  rw [curve.toAffine.equation_iff]
  simp only [curve, tateNormalForm, x16, y16, b]
  linear_combination (-(1057536 / 2685619) * c ^ 9 + (12178944 / 2685619) * c ^ 8 + (2116416 / 2685619) * c ^ 7
      - (279823648 / 2685619) * c ^ 6 + (66847700 / 2685619) * c ^ 5
      + (1024219078 / 2685619) * c ^ 4 - (894991088 / 2685619) * c ^ 3 - (890026 / 2685619) * c ^ 2
      + (75138536 / 2685619) * c + (7284504 / 2685619)) * root_relation

private def point16 : curve.toAffine.Point :=
  Affine.Point.some x16 y16 nonsingular16

private def x18 : Sextic :=
  (60 / 139) * c ^ 5 - (493 / 139) * c ^ 4 + (221 / 139) * c ^ 3 + (667 / 139) * c ^ 2
      - (229 / 139) * c + (21 / 139)

private def y18 : Sextic :=
  c ^ 4 - 9 * c ^ 3 + 12 * c ^ 2 - c - 1

private theorem nonsingular18 : curve.toAffine.Nonsingular x18 y18 := by
  apply (curve.toAffine.equation_iff_nonsingular_of_Δ_ne_zero discriminant_ne_zero).mp
  rw [curve.toAffine.equation_iff]
  simp only [curve, tateNormalForm, x18, y18, b]
  linear_combination ((118800 / 2685619) * c ^ 9 - (1934280 / 2685619) * c ^ 8 + (8905977 / 2685619) * c ^ 7
      - (8032333 / 2685619) * c ^ 6 + (337502 / 2685619) * c ^ 5 - (9150776 / 2685619) * c ^ 4
      + (18754643 / 2685619) * c ^ 3 - (14482896 / 2685619) * c ^ 2 + (35499 / 2685619) * c
      + (1677757 / 2685619)) * root_relation

private def point18 : curve.toAffine.Point :=
  Affine.Point.some x18 y18 nonsingular18

private def x36 : Sextic :=
  0

private def y36 : Sextic :=
  b

private theorem nonsingular36 : curve.toAffine.Nonsingular x36 y36 := by
  apply (curve.toAffine.equation_iff_nonsingular_of_Δ_ne_zero discriminant_ne_zero).mp
  rw [curve.toAffine.equation_iff]
  simp only [curve, tateNormalForm, x36, y36, b]
  ring

private def point36 : curve.toAffine.Point :=
  Affine.Point.some x36 y36 nonsingular36

private def slope2 : Sextic :=
  0

private theorem denominator2_ne_zero : y1 - curve.toAffine.negY x1 y1 ≠ 0 := by
  have he : y1 - curve.toAffine.negY x1 y1 = -(93 / 139) * c ^ 5 + (785 / 139) * c ^ 4 - (558 / 139) * c ^ 3 - (596 / 139) * c ^ 2
      + (70 / 139) * c + (30 / 139) := by
    simp only [Affine.negY, curve, tateNormalForm, x1, y1, b]
    ring
  rw [he]
  let r : ℚ[X] := -C (93 / 139) * X ^ 5 + C (785 / 139) * X ^ 4 - C (558 / 139) * X ^ 3 - C (596 / 139) * X ^ 2
      + C (70 / 139) * X + C (30 / 139)
  have hr : r.coeff 5 ≠ 0 := by
    norm_num [r, coeff_add, coeff_sub, coeff_neg, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  have hn : r ≠ 0 := fun he ↦ hr (by simp [he])
  have hdeg : r.natDegree < 6 := by dsimp only [r]; compute_degree!
  simpa [r] using aeval_ne_zero_of_degree_lt r hn hdeg

private theorem add_to_2 : point + point = point2 := by
  refine certified_double (l := slope2) nonsingular1 nonsingular2 denominator2_ne_zero ?_ ?_ ?_
  · simp only [Affine.negY, curve, tateNormalForm, x1, y1, b, slope2]
    ring
  · simp only [Affine.addX, curve, tateNormalForm, x1, x2, b, slope2]
    ring
  · simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, curve, tateNormalForm, x1, y1, y2, b, slope2]
    linear_combination ((93 / 139)) * root_relation

private def slope4 : Sextic :=
  (30 / 139) * c ^ 5 - (177 / 139) * c ^ 4 - (515 / 139) * c ^ 3 + (1098 / 139) * c ^ 2
      - (45 / 139) * c - (59 / 139)

private theorem denominator4_ne_zero : y2 - curve.toAffine.negY x2 y2 ≠ 0 := by
  have he : y2 - curve.toAffine.negY x2 y2 = (52 / 139) * c ^ 5 - (279 / 139) * c ^ 4 - (1078 / 139) * c ^ 3 + (2348 / 139) * c ^ 2
      - (495 / 139) * c - (93 / 139) := by
    simp only [Affine.negY, curve, tateNormalForm, x2, y2, b]
    linear_combination (-(93 / 139)) * root_relation
  rw [he]
  let r : ℚ[X] := C (52 / 139) * X ^ 5 - C (279 / 139) * X ^ 4 - C (1078 / 139) * X ^ 3 + C (2348 / 139) * X ^ 2
      - C (495 / 139) * X - C (93 / 139)
  have hr : r.coeff 5 ≠ 0 := by
    norm_num [r, coeff_add, coeff_sub, coeff_neg, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  have hn : r ≠ 0 := fun he ↦ hr (by simp [he])
  have hdeg : r.natDegree < 6 := by dsimp only [r]; compute_degree!
  simpa [r] using aeval_ne_zero_of_degree_lt r hn hdeg

private theorem add_to_4 : point2 + point2 = point4 := by
  refine certified_double (l := slope4) nonsingular2 nonsingular4 denominator4_ne_zero ?_ ?_ ?_
  · simp only [Affine.negY, curve, tateNormalForm, x2, y2, b, slope4]
    linear_combination (-(2790 / 19321) * c ^ 5 + (9372 / 19321) * c ^ 4 + (112530 / 19321) * c ^ 3
      - (186348 / 19321) * c ^ 2 + (19197 / 19321) * c - (2853 / 19321)) * root_relation
  · simp only [Affine.addX, curve, tateNormalForm, x2, x4, b, slope4]
    linear_combination ((900 / 19321) * c ^ 4 - (2520 / 19321) * c ^ 3 - (30351 / 19321) * c ^ 2 - (18489 / 19321) * c
      + (45181 / 19321)) * root_relation
  · simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, curve, tateNormalForm, x2, y2, y4, b, slope4]
    linear_combination (-(27000 / 2685619) * c ^ 9 + (234900 / 2685619) * c ^ 8 + (927990 / 2685619) * c ^ 7
      - (7103457 / 2685619) * c ^ 6 - (17326188 / 2685619) * c ^ 5 + (33254010 / 2685619) * c ^ 4
      + (23748362 / 2685619) * c ^ 3 - (64294845 / 2685619) * c ^ 2 + (96523837 / 2685619) * c
      - (143129753 / 2685619)) * root_relation

private def slope8 : Sextic :=
  (30 / 139) * c ^ 5 - (316 / 139) * c ^ 4 + (736 / 139) * c ^ 3 - (431 / 139) * c ^ 2
      - (45 / 139) * c - (59 / 139)

private theorem denominator8_ne_zero : y4 - curve.toAffine.negY x4 y4 ≠ 0 := by
  have he : y4 - curve.toAffine.negY x4 y4 = (21465 / 139) * c ^ 5 - (225403 / 139) * c ^ 4 + (531612 / 139) * c ^ 3 - (412422 / 139) * c ^ 2
      + (61975 / 139) * c + (14289 / 139) := by
    simp only [Affine.negY, curve, tateNormalForm, x4, y4, b]
    linear_combination ((384 / 139)) * root_relation
  rw [he]
  let r : ℚ[X] := C (21465 / 139) * X ^ 5 - C (225403 / 139) * X ^ 4 + C (531612 / 139) * X ^ 3
      - C (412422 / 139) * X ^ 2 + C (61975 / 139) * X + C (14289 / 139)
  have hr : r.coeff 5 ≠ 0 := by
    norm_num [r, coeff_add, coeff_sub, coeff_neg, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  have hn : r ≠ 0 := fun he ↦ hr (by simp [he])
  have hdeg : r.natDegree < 6 := by dsimp only [r]; compute_degree!
  simpa [r] using aeval_ne_zero_of_degree_lt r hn hdeg

private theorem add_to_8 : point4 + point4 = point8 := by
  refine certified_double (l := slope8) nonsingular4 nonsingular8 denominator8_ne_zero ?_ ?_ ?_
  · simp only [Affine.negY, curve, tateNormalForm, x4, y4, b, slope8]
    linear_combination ((11520 / 19321) * c ^ 5 + (8814 / 19321) * c ^ 4 - (1139664 / 19321) * c ^ 3
      + (3562398 / 19321) * c ^ 2 - (2887897 / 19321) * c - (130136 / 19321)) * root_relation
  · simp only [Affine.addX, curve, tateNormalForm, x4, x8, b, slope8]
    linear_combination ((900 / 19321) * c ^ 4 - (10860 / 19321) * c ^ 3 + (38176 / 19321) * c ^ 2 - (65888 / 19321) * c
      + (89522 / 19321)) * root_relation
  · simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, curve, tateNormalForm, x4, y4, y8, b, slope8]
    linear_combination (-(27000 / 2685619) * c ^ 9 + (610200 / 2685619) * c ^ 8 - (5239440 / 2685619) * c ^ 7
      + (22421116 / 2685619) * c ^ 6 - (56118864 / 2685619) * c ^ 5 + (90077766 / 2685619) * c ^ 4
      - (72564182 / 2685619) * c ^ 3 - (30897732 / 2685619) * c ^ 2 + (128946143 / 2685619) * c
      - (168136131 / 2685619)) * root_relation

private def slope16 : Sextic :=
  -(29 / 139) * c ^ 5 + (185 / 139) * c ^ 4 + (382 / 139) * c ^ 3 - (978 / 139) * c ^ 2
      + (252 / 139) * c - (31 / 139)

private theorem denominator16_ne_zero : y8 - curve.toAffine.negY x8 y8 ≠ 0 := by
  have he : y8 - curve.toAffine.negY x8 y8 = (2613 / 139) * c ^ 5 - (27607 / 139) * c ^ 4 + (66274 / 139) * c ^ 3 - (52427 / 139) * c ^ 2
      + (7965 / 139) * c + (1825 / 139) := by
    simp only [Affine.negY, curve, tateNormalForm, x8, y8, b]
    linear_combination ((123 / 139)) * root_relation
  rw [he]
  let r : ℚ[X] := C (2613 / 139) * X ^ 5 - C (27607 / 139) * X ^ 4 + C (66274 / 139) * X ^ 3 - C (52427 / 139) * X ^ 2
      + C (7965 / 139) * X + C (1825 / 139)
  have hr : r.coeff 5 ≠ 0 := by
    norm_num [r, coeff_add, coeff_sub, coeff_neg, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  have hn : r ≠ 0 := fun he ↦ hr (by simp [he])
  have hdeg : r.natDegree < 6 := by dsimp only [r]; compute_degree!
  simpa [r] using aeval_ne_zero_of_degree_lt r hn hdeg

private theorem add_to_16 : point8 + point8 = point16 := by
  refine certified_double (l := slope16) nonsingular8 nonsingular16 denominator16_ne_zero ?_ ?_ ?_
  · simp only [Affine.negY, curve, tateNormalForm, x8, y8, b, slope16]
    linear_combination (-(3567 / 19321) * c ^ 5 - (121287 / 19321) * c ^ 4 + (1373486 / 19321) * c ^ 3
      - (1964939 / 19321) * c ^ 2 + (319578 / 19321) * c + (71888 / 19321)) * root_relation
  · simp only [Affine.addX, curve, tateNormalForm, x8, x16, b, slope16]
    linear_combination ((841 / 19321) * c ^ 4 - (3161 / 19321) * c ^ 3 - (23949 / 19321) * c ^ 2 - (4166 / 19321) * c
      + (30290 / 19321)) * root_relation
  · simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, curve, tateNormalForm, x8, y8, y16, b, slope16]
    linear_combination ((24389 / 2685619) * c ^ 9 - (247254 / 2685619) * c ^ 8 - (430998 / 2685619) * c ^ 7
      + (6339751 / 2685619) * c ^ 6 + (7611147 / 2685619) * c ^ 5 - (26091718 / 2685619) * c ^ 4
      - (19096587 / 2685619) * c ^ 3 + (17917124 / 2685619) * c ^ 2 + (17418597 / 2685619) * c
      - (18249126 / 2685619)) * root_relation

private def slope18 : Sextic :=
  (87 / 139) * c ^ 5 - (694 / 139) * c ^ 4 + (105 / 139) * c ^ 3 + (1405 / 139) * c ^ 2
      - (478 / 139) * c - (46 / 139)

private theorem denominator18_ne_zero : x16 - x2 ≠ 0 := by
  have he : x16 - x2 = (51 / 139) * c ^ 5 - (287 / 139) * c ^ 4 - (1084 / 139) * c ^ 3 + (2645 / 139) * c ^ 2
      - (841 / 139) * c - (142 / 139) := by
    simp only [x16, x2, b]
    ring
  rw [he]
  let r : ℚ[X] := C (51 / 139) * X ^ 5 - C (287 / 139) * X ^ 4 - C (1084 / 139) * X ^ 3 + C (2645 / 139) * X ^ 2
      - C (841 / 139) * X - C (142 / 139)
  have hr : r.coeff 5 ≠ 0 := by
    norm_num [r, coeff_add, coeff_sub, coeff_neg, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  have hn : r ≠ 0 := fun he ↦ hr (by simp [he])
  have hdeg : r.natDegree < 6 := by dsimp only [r]; compute_degree!
  simpa [r] using aeval_ne_zero_of_degree_lt r hn hdeg

private theorem add_to_18 : point16 + point2 = point18 := by
  refine certified_add (l := slope18) nonsingular16 nonsingular2 nonsingular18 denominator18_ne_zero ?_ ?_ ?_
  · simp only [x16, y16, x2, y2, b, slope18]
    linear_combination ((4437 / 19321) * c ^ 4 - (20430 / 19321) * c ^ 3 - (113578 / 19321) * c ^ 2 + (105733 / 19321) * c
      + (6671 / 19321)) * root_relation
  · simp only [Affine.addX, curve, tateNormalForm, x16, x18, b, slope18, x2]
    linear_combination ((7569 / 19321) * c ^ 4 - (52635 / 19321) * c ^ 3 - (41930 / 19321) * c ^ 2 + (58833 / 19321) * c
      + (16711 / 19321)) * root_relation
  · simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, curve, tateNormalForm, x16, y16, y18, b, slope18, x2]
    linear_combination (-(658503 / 2685619) * c ^ 9 + (9832131 / 2685619) * c ^ 8 - (33675525 / 2685619) * c ^ 7
      - (39325661 / 2685619) * c ^ 6 + (122401143 / 2685619) * c ^ 5 + (32167719 / 2685619) * c ^ 4
      - (111353458 / 2685619) * c ^ 3 + (1960364 / 2685619) * c ^ 2 + (18519320 / 2685619) * c
      + (3196341 / 2685619)) * root_relation

private def slope36 : Sextic :=
  (19 / 139) * c ^ 5 - (126 / 139) * c ^ 4 - (164 / 139) * c ^ 3 + (195 / 139) * c ^ 2
      + (458 / 139) * c - (181 / 139)

private theorem denominator36_ne_zero : y18 - curve.toAffine.negY x18 y18 ≠ 0 := by
  have he : y18 - curve.toAffine.negY x18 y18 = -(80 / 139) * c ^ 5 + (889 / 139) * c ^ 4 - (2426 / 139) * c ^ 3 + (2076 / 139) * c ^ 2
      - (158 / 139) * c - (167 / 139) := by
    simp only [Affine.negY, curve, tateNormalForm, x18, y18, b]
    linear_combination (-(60 / 139)) * root_relation
  rw [he]
  let r : ℚ[X] := -C (80 / 139) * X ^ 5 + C (889 / 139) * X ^ 4 - C (2426 / 139) * X ^ 3 + C (2076 / 139) * X ^ 2
      - C (158 / 139) * X - C (167 / 139)
  have hr : r.coeff 5 ≠ 0 := by
    norm_num [r, coeff_add, coeff_sub, coeff_neg, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  have hn : r ≠ 0 := fun he ↦ hr (by simp [he])
  have hdeg : r.natDegree < 6 := by dsimp only [r]; compute_degree!
  simpa [r] using aeval_ne_zero_of_degree_lt r hn hdeg

private theorem add_to_36 : point18 + point18 = point36 := by
  refine certified_double (l := slope36) nonsingular18 nonsingular36 denominator36_ne_zero ?_ ?_ ?_
  · simp only [Affine.negY, curve, tateNormalForm, x18, y18, b, slope36]
    linear_combination (-(1140 / 19321) * c ^ 5 + (6400 / 19321) * c ^ 4 + (17953 / 19321) * c ^ 3 + (138 / 19321) * c ^ 2
      - (77329 / 19321) * c + (19183 / 19321)) * root_relation
  · simp only [Affine.addX, curve, tateNormalForm, x18, x36, b, slope36]
    linear_combination ((361 / 19321) * c ^ 4 - (1539 / 19321) * c ^ 3 - (7456 / 19321) * c ^ 2 - (11013 / 19321) * c
      - (2406 / 19321)) * root_relation
  · simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, curve, tateNormalForm, x18, y18, y36, b, slope36]
    linear_combination (-(6859 / 2685619) * c ^ 9 + (74727 / 2685619) * c ^ 8 + (6954 / 2685619) * c ^ 7
      - (1053000 / 2685619) * c ^ 6 - (2379762 / 2685619) * c ^ 5 + (9195 / 2685619) * c ^ 4
      + (3140064 / 2685619) * c ^ 3 + (1752911 / 2685619) * c ^ 2 - (697500 / 2685619) * c
      + (2056228 / 2685619)) * root_relation

private theorem thirtySix_smul : (36 : ℕ) • point = -point := by
  have h2 : (2 : ℕ) • point = point2 := by rw [two_nsmul, add_to_2]
  have h4 : (4 : ℕ) • point = point4 := by
    rw [show (4 : ℕ) = 2 + 2 by decide, add_nsmul, h2, add_to_4]
  have h8 : (8 : ℕ) • point = point8 := by
    rw [show (8 : ℕ) = 4 + 4 by decide, add_nsmul, h4, add_to_8]
  have h16 : (16 : ℕ) • point = point16 := by
    rw [show (16 : ℕ) = 8 + 8 by decide, add_nsmul, h8, add_to_16]
  have h18 : (18 : ℕ) • point = point18 := by
    rw [show (18 : ℕ) = 16 + 2 by decide, add_nsmul, h16, h2, add_to_18]
  rw [show (36 : ℕ) = 18 + 18 by decide, add_nsmul, h18, add_to_36]
  unfold point36 point
  rw [Affine.Point.neg_some nonsingular1]
  simp [x36, x1, y36, y1, curve, tateNormalForm, Affine.negY]

/-- Van Hoeij's marked point has exact order 37, with the calculation checked in Lean. -/
theorem point_order : addOrderOf point = 37 := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  apply addOrderOf_eq_prime
  · rw [show (37 : ℕ) = 36 + 1 by decide, add_nsmul, thirtySix_smul, one_nsmul]
    exact neg_add_cancel point
  · exact Affine.Point.some_ne_zero nonsingular1

open TauCeti TauCeti.AlgebraicGeometry
open WeierstrassCurve.UniversalTate
open TauCeti.AlgebraicGeometry.UniversalTate

private def tateCoordinates : PointedWeierstrassCurve.tateNormalFormExactOrder Sextic 37 :=
  ⟨(1 - c, -b), by
    have hb : -b ≠ 0 := (isUnit_of_isUnit_tateNormalForm_Δ curve.isUnit_Δ).ne_zero
    exact ⟨hb, (PointedWeierstrassCurve.mem_exactOrder_iff _).mpr ⟨by change curve.IsElliptic; infer_instance, point_order⟩⟩⟩

private abbrev universalOpen := TauCeti.AlgebraicGeometry.UniversalTate.yOne.{0} 37

/-- The rational base change of the universal open level-37 Tate moduli scheme. -/
abbrev rationalOpen : Scheme := Spec (.of ℚ) ⨯ universalOpen

instance : rationalOpen.Over (Spec (.of ℚ)) := ⟨prod.fst⟩

private instance : Algebra ℚ Γ(rationalOpen, ⊤) :=
  ((Scheme.ΓSpecIso (.of ℚ)).inv ≫
    (prod.fst : rationalOpen ⟶ Spec (.of ℚ)).appTop).hom.toAlgebra

private def universalPoint : Spec (.of Sextic) ⟶ universalOpen :=
  (yOnePointsEquiv Sextic 37).symm tateCoordinates

/-- Van Hoeij's degree-six point as a morphism into the actual rational modular scheme. -/
def rationalPoint : Spec (.of Sextic) ⟶ rationalOpen :=
  prod.lift (Spec.map (CommRingCat.ofHom (algebraMap ℚ Sextic))) universalPoint

private abbrev ParameterRing := ULift.{0} WeierstrassCurve.UniversalTate.Ring

private def toTateBase : rationalOpen ⟶ Spec (.of ParameterRing) :=
  prod.snd ≫ TauCeti.AlgebraicGeometry.UniversalTate.yOneι 37

private def parameter : Γ(rationalOpen, ⊤) :=
  1 - ((Scheme.ΓSpecIso (.of ParameterRing)).inv ≫ toTateBase.appTop) curveULift.a₁

private def evalRationalPoint : Γ(rationalOpen, ⊤) →ₐ[ℚ] Sextic where
  toRingHom := (rationalPoint.appTop ≫ (Scheme.ΓSpecIso (.of Sextic)).hom).hom
  commutes' q := by
    let φ := (rationalPoint.appTop ≫ (Scheme.ΓSpecIso (.of Sextic)).hom).hom
    change φ (algebraMap ℚ Γ(rationalOpen, ⊤) q) = algebraMap ℚ Sextic q
    have h : φ.comp (algebraMap ℚ Γ(rationalOpen, ⊤)) = algebraMap ℚ Sextic :=
      Subsingleton.elim _ _
    exact DFunLike.congr_fun h q

private theorem spec_preimage_eq_global {R S : CommRingCat} (f : Spec R ⟶ Spec S) :
    Spec.preimage f = (Scheme.ΓSpecIso S).inv ≫ f.appTop ≫ (Scheme.ΓSpecIso R).hom := by
  apply Spec.map_injective
  rw [Spec.map_preimage, Spec.map_comp, Spec.map_comp, SpecMap_ΓSpecIso_hom,
    Category.assoc, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

private theorem eval_parameter : evalRationalPoint parameter = c := by
  unfold parameter
  rw [map_sub, map_one]
  have hc : evalRationalPoint
      (((Scheme.ΓSpecIso (.of ParameterRing)).inv ≫ toTateBase.appTop) curveULift.a₁) = 1 - c := by
    have he : rationalPoint ≫ toTateBase = universalPoint ≫
        TauCeti.AlgebraicGeometry.UniversalTate.yOneι 37 := by simp [rationalPoint, toTateBase]
    have hv := congrArg (fun p : PointedWeierstrassCurve.tateNormalFormExactOrder Sextic 37 ↦
      (p : Sextic × Sextic).1) ((yOnePointsEquiv Sextic 37).apply_symm_apply tateCoordinates)
    change (Spec.preimage (universalPoint ≫
      TauCeti.AlgebraicGeometry.UniversalTate.yOneι 37)) curveULift.a₁ = 1 - c at hv
    rw [← he] at hv
    have hcat : Spec.preimage (rationalPoint ≫ toTateBase) =
        ((Scheme.ΓSpecIso (.of ParameterRing)).inv ≫ toTateBase.appTop) ≫
          (rationalPoint.appTop ≫ (Scheme.ΓSpecIso (.of Sextic)).hom) := by
      rw [spec_preimage_eq_global, Scheme.Hom.comp_appTop]
      simp only [Category.assoc]
    rw [hcat, ConcreteCategory.comp_apply] at hv
    exact hv
  rw [hc, sub_sub_cancel]

private def parameterMap : rationalOpen ⟶ Spec (.of (ℚ[X])) :=
  rationalOpen.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Polynomial.aeval parameter).toRingHom)

private theorem rationalPoint_parameterMap :
    rationalPoint ≫ parameterMap = Spec.map (CommRingCat.ofHom (AdjoinRoot.mk fieldPolynomial)) := by
  unfold parameterMap
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp,
    ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
  apply congrArg Spec.map
  have h : evalRationalPoint.comp (Polynomial.aeval parameter) = AdjoinRoot.mkₐ fieldPolynomial := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, aeval_X, eval_parameter]
    rfl
  rw [Category.assoc]
  change CommRingCat.ofHom (evalRationalPoint.comp (Polynomial.aeval parameter)).toRingHom =
    CommRingCat.ofHom (AdjoinRoot.mk fieldPolynomial)
  rw [h]
  rfl

private instance : universalOpen.IsSeparated := Scheme.IsSeparated.of_isSeparated
  (TauCeti.AlgebraicGeometry.UniversalTate.yOneι 37)

private instance : rationalOpen.IsSeparated := by
  have hp : IsSeparated (prod.snd : rationalOpen ⟶ universalOpen) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' (Spec (.of ℚ)) universalOpen)
      (inferInstance : IsSeparated (terminal.from (Spec (.of ℚ))))
  exact Scheme.IsSeparated.of_isSeparated (prod.snd : rationalOpen ⟶ universalOpen)

private instance : IsSeparated parameterMap := inferInstance

/-- The marked point is a closed immersion of the sextic field into the rational modular curve. -/
instance rationalPoint_isClosedImmersion : IsClosedImmersion rationalPoint := by
  have : IsClosedImmersion (rationalPoint ≫ parameterMap) := by
    rw [rationalPoint_parameterMap]
    exact IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (AdjoinRoot.mk fieldPolynomial))
      (AdjoinRoot.mk_surjective (g := fieldPolynomial))
  exact IsClosedImmersion.of_comp rationalPoint parameterMap

/-- The corresponding closed point of the rational open modular curve. -/
def modularPoint : rationalOpen := rationalPoint (IsLocalRing.closedPoint Sextic)

theorem modularPoint_closed : IsClosed ({modularPoint} : Set rationalOpen) := by
  have h : Set.range rationalPoint = {modularPoint} :=
    Set.range_eq_singleton fun x ↦ congrArg rationalPoint
      (Subsingleton.elim x (IsLocalRing.closedPoint Sextic))
  exact h ▸ rationalPoint.isClosedEmbedding.isClosed_range

private theorem residueDegree_baseMap :
    (Spec.map (CommRingCat.ofHom (algebraMap ℚ Sextic))).residueDegree
      (IsLocalRing.closedPoint Sextic) = 6 := by
  let S := Spec (.of Sextic)
  let x : S := IsLocalRing.closedPoint Sextic
  let g := Spec.map (CommRingCat.ofHom (algebraMap ℚ Sextic))
  let : Algebra ℚ (S.residueField x) :=
    Algebra.compHom (S.residueField x)
      ((S.Γevaluation x).hom.comp ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ g.appTop).hom)
  let e := (Scheme.Spec.residueFieldIsoOfField x).commRingCatIsoToRingEquiv
  change g.residueDegree x = 6
  rw [g.residueDegree_eq_finrank x]
  exact (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl ℚ) e
    (Subsingleton.elim _ _)).trans degree_sextic

/-- The residue degree of van Hoeij's closed point is exactly six. -/
theorem modularPoint_residueDegree :
    (prod.fst : rationalOpen ⟶ Spec (.of ℚ)).residueDegree modularPoint = 6 := by
  let x : Spec (.of Sextic) := IsLocalRing.closedPoint Sextic
  have h := Scheme.Hom.residueDegree_comp rationalPoint
    (prod.fst : rationalOpen ⟶ Spec (.of ℚ)) x
  have hx : rationalPoint.residueDegree x = 1 :=
    Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks rationalPoint x
  rw [show rationalPoint ≫ (prod.fst : rationalOpen ⟶ Spec (.of ℚ)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ Sextic)) from prod.lift_fst _ _,
    residueDegree_baseMap, hx, mul_one] at h
  exact h.symm

/-- The roots of the cubic and quadratic used in van Hoeij's original coordinates. -/
def alpha : Sextic := 
  -(19 / 139) * c ^ 5 + (126 / 139) * c ^ 4 + (164 / 139) * c ^ 3 - (195 / 139) * c ^ 2 - (319 / 139)
      * c - (97 / 139)

def tau : Sextic := 
  -(26 / 139) * c ^ 5 + (209 / 139) * c ^ 4 - (17 / 139) * c ^ 3 - (618 / 139) * c ^ 2 + (178 / 139) *
      c + (255 / 139)

theorem alpha_equation : alpha ^ 3 + alpha ^ 2 - 2 * alpha - 1 = 0 := by
  unfold alpha
  linear_combination (-(6859 / 2685619) * c ^ 9 + (74727 / 2685619) * c ^ 8 + (6954 / 2685619) * c ^ 7 - (1053000 /
      2685619) * c ^ 6 - (2329583 / 2685619) * c ^ 5 - (585030 / 2685619) * c ^ 4 + (4034112 / 2685619) *
      c ^ 3 + (6548411 / 2685619) * c ^ 2 + (4635374 / 2685619) * c + (1457833 / 2685619)) * root_relation

theorem tau_equation : tau ^ 2 - tau - 1 = 0 := by
  unfold tau
  linear_combination ((676 / 19321) * c ^ 4 - (4784 / 19321) * c ^ 3 - (4575 / 19321) * c ^ 2 + (14743 / 19321) * c +
      (10259 / 19321)) * root_relation

theorem c_vanHoeij : c = tau * alpha ^ 2 + 2 * tau * alpha + 1 := by
  unfold alpha tau
  linear_combination ((9386 / 2685619) * c ^ 9 - (115463 / 2685619) * c ^ 8 + (133932 / 2685619) * c ^ 7 + (1468901 /
      2685619) * c ^ 6 + (1028383 / 2685619) * c ^ 5 - (3554705 / 2685619) * c ^ 4 - (5139833 / 2685619) *
      c ^ 3 + (290798 / 2685619) * c ^ 2 + (3686665 / 2685619) * c + (1791416 / 2685619)) * root_relation

theorem b_vanHoeij : b = (6 * tau - 3) * alpha ^ 2 + (14 * tau - 8) * alpha + 5 * tau - 3 := by
  unfold alpha tau b
  linear_combination ((56316 / 2685619) * c ^ 9 - (692778 / 2685619) * c ^ 8 + (803592 / 2685619) * c ^ 7 + (8813406 /
      2685619) * c ^ 6 + (6170298 / 2685619) * c ^ 5 - (21315025 / 2685619) * c ^ 4 - (30702083 / 2685619)
      * c ^ 3 + (654472 / 2685619) * c ^ 2 + (17553979 / 2685619) * c + (5511949 / 2685619)) * root_relation

/-- The minimal Weierstrass equation of the rational curve 1225.b2. -/
def rationalCurve1225b2 : WeierstrassCurve ℚ := ⟨1, 1, 1, -8, 6⟩

theorem rationalCurve1225b2_discriminant : rationalCurve1225b2.Δ = -6125 := by
  norm_num [rationalCurve1225b2, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]

instance : rationalCurve1225b2.IsElliptic := ⟨by rw [rationalCurve1225b2_discriminant]; norm_num⟩

theorem rationalCurve1225b2_j : rationalCurve1225b2.j = -9317 := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ', rationalCurve1225b2_discriminant]
  norm_num [rationalCurve1225b2, c₄, b₂, b₄]

/-- Over the algebraic closure of the sextic field, the marked curve is isomorphic
to the base change of 1225.b2. -/
theorem geometric_changeOfVariables :
    ∃ C : VariableChange (AlgebraicClosure Sextic),
      C • curve.map (algebraMap Sextic (AlgebraicClosure Sextic)) =
        rationalCurve1225b2.map (algebraMap ℚ (AlgebraicClosure Sextic)) := by
  apply WeierstrassCurve.exists_variableChange_of_j_eq
  rw [map_j, map_j, curve_j, rationalCurve1225b2_j]
  simp only [map_neg, map_ofNat]

#print axioms b_vanHoeij
#print axioms c_vanHoeij
#print axioms geometric_changeOfVariables

#print axioms rationalPoint_isClosedImmersion
#print axioms modularPoint_residueDegree

#print axioms degree_sextic
#print axioms curve_j
#print axioms point_order

end
end XOne37Sextic
