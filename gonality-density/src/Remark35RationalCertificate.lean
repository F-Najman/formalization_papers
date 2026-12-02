import Remark35RationalModel

/-! A coefficient checker for identities in the degree-five plane field. -/

open Polynomial
open scoped Polynomial

namespace Remark35Rational.Certificate

private abbrev IntPolynomial := List ℤ

private def add : IntPolynomial → IntPolynomial → IntPolynomial
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: add p q

private def scale (n : ℤ) (p : IntPolynomial) : IntPolynomial :=
  if n = 0 then [] else p.map (n * ·)

private def mul : IntPolynomial → IntPolynomial → IntPolynomial
  | [], _ => []
  | _ :: _, [] => []
  | n :: p, q@(_ :: _) => add (scale n q) (0 :: mul p q)

private def value {R : Type*} [CommRing R] (z : R) : IntPolynomial → R
  | [] => 0
  | n :: p => (n : R) + z * value z p

private theorem value_add {R : Type*} [CommRing R] (z : R) (p q : IntPolynomial) :
    value z (add p q) = value z p + value z q := by
  induction p generalizing q with
  | nil => simp [add, value]
  | cons a p ih =>
    cases q with
    | nil => simp [add, value]
    | cons b q => simp only [add, value, Int.cast_add, ih]; ring

private theorem value_scale {R : Type*} [CommRing R] (z : R) (n : ℤ) (p : IntPolynomial) :
    value z (scale n p) = (n : R) * value z p := by
  unfold scale
  split
  · simp_all [value]
  · induction p with
    | nil => simp [value]
    | cons a p ih => simp only [List.map_cons, value, Int.cast_mul, ih]; ring

private theorem value_mul {R : Type*} [CommRing R] (z : R) (p q : IntPolynomial) :
    value z (mul p q) = value z p * value z q := by
  induction p with
  | nil => simp [mul, value]
  | cons n p ih =>
    cases q with
    | nil => simp [mul, value]
    | cons b q => simp only [mul, value_add, value_scale, value, Int.cast_zero, ih]; ring

/-- Coefficients in ascending powers of `w = uv`. -/
structure Reduced where
  c0 : IntPolynomial
  c1 : IntPolynomial
  c2 : IntPolynomial
  c3 : IntPolynomial
  c4 : IntPolynomial

private def addR (p q : Reduced) : Reduced :=
  ⟨add p.c0 q.c0, add p.c1 q.c1, add p.c2 q.c2, add p.c3 q.c3, add p.c4 q.c4⟩

private def negR (p : Reduced) : Reduced :=
  ⟨scale (-1) p.c0, scale (-1) p.c1, scale (-1) p.c2, scale (-1) p.c3, scale (-1) p.c4⟩

private def scaleR (a : IntPolynomial) (p : Reduced) : Reduced :=
  ⟨mul a p.c0, mul a p.c1, mul a p.c2, mul a p.c3, mul a p.c4⟩

private def shiftR (p : Reduced) : Reduced :=
  ⟨mul p.c4 [0,0,0,0,0,0,0,0,0,0,-1],
    add p.c0 (mul p.c4 [0,0,0,0,0,1,-1,2,-1,-2,-1,-1]),
    add p.c1 (mul p.c4 [0,0,-1,1,2,1,1,-1,2,-1,-1]),
    add p.c2 (mul p.c4 [0,-2,0,2,4,-2,0,2]),
    add p.c3 (mul p.c4 [-1,-2,1,2,-1])⟩

private def mulR (p q : Reduced) : Reduced :=
  addR (scaleR p.c0 q) (shiftR (addR (scaleR p.c1 q) (shiftR
    (addR (scaleR p.c2 q) (shiftR (addR (scaleR p.c3 q) (shiftR (scaleR p.c4 q))))))))

instance : Add Reduced := ⟨addR⟩
instance : Sub Reduced := ⟨fun p q ↦ addR p (negR q)⟩
instance : Neg Reduced := ⟨negR⟩
instance : Mul Reduced := ⟨mulR⟩
instance (n : ℕ) : OfNat Reduced n := ⟨⟨[n], [], [], [], []⟩⟩

private def powR (p : Reduced) : ℕ → Reduced
  | 0 => 1
  | n + 1 => p * powR p n

instance : Pow Reduced ℕ := ⟨powR⟩

def paramU : Reduced := ⟨[0,1], [], [], [], []⟩
def paramW : Reduced := ⟨[], [1], [], [], []⟩

noncomputable abbrev w : PlaneField := u*v

noncomputable def decode (p : Reduced) : PlaneField :=
  value u p.c0 + w*value u p.c1 + w^2*value u p.c2 + w^3*value u p.c3 + w^4*value u p.c4

@[simp] theorem decode_u : decode paramU = u := by simp [decode, paramU, value]
@[simp] theorem decode_w : decode paramW = w := by simp [decode, paramW, value]
@[simp] theorem decode_nat (n : ℕ) : decode (OfNat.ofNat n) = (n : PlaneField) := by
  change value u [Int.ofNat n] + w * value u [] + w^2 * value u [] +
    w^3 * value u [] + w^4 * value u [] = _
  simp [value]

@[simp] theorem decode_add (p q : Reduced) : decode (p + q) = decode p + decode q := by
  change decode (addR p q) = _
  simp only [decode, addR, value_add]
  ring

@[simp] theorem decode_neg (p : Reduced) : decode (-p) = -decode p := by
  change decode (negR p) = _
  simp only [decode, negR, value_scale, Int.cast_neg, Int.cast_one]
  ring

@[simp] theorem decode_sub (p q : Reduced) : decode (p - q) = decode p - decode q := by
  change decode (p + -q) = _
  rw [decode_add, decode_neg, sub_eq_add_neg]

private theorem decode_scale (a : IntPolynomial) (p : Reduced) :
    decode (scaleR a p) = value u a * decode p := by
  simp only [decode, scaleR, value_mul]
  ring

private theorem w_relation : w^5 = -u^10 + w * value u [0,0,0,0,0,1,-1,2,-1,-2,-1,-1] +
    w^2 * value u [0,0,-1,1,2,1,1,-1,2,-1,-1] + w^3 * value u [0,-2,0,2,4,-2,0,2] +
    w^4 * value u [-1,-2,1,2,-1] := by
  have h := plane_equation
  simp only [planePolynomial, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow] at h
  simp only [w, value, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  linear_combination u^4*h

private theorem decode_shift (p : Reduced) : decode (shiftR p) = w * decode p := by
  simp only [decode, shiftR, value_add, value_mul]
  have hs : value u [0,0,0,0,0,0,0,0,0,0,-1] = -u^10 := by
    simp only [value, Int.cast_zero, Int.cast_one, Int.cast_neg]
    ring
  rw [hs]
  linear_combination -(value u p.c4) * w_relation

@[simp] theorem decode_mul (p q : Reduced) : decode (p*q) = decode p * decode q := by
  change decode (mulR p q) = _
  simp only [mulR, show ∀ p q, decode (addR p q) = decode p + decode q from decode_add,
    decode_scale, decode_shift]
  simp only [decode]
  ring

@[simp] theorem decode_pow (p : Reduced) (n : ℕ) : decode (p^n) = decode p ^ n := by
  induction n with
  | zero =>
    rw [show p ^ (0 : ℕ) = (1 : Reduced) from rfl, pow_zero]
    simpa only [Nat.cast_one] using decode_nat 1
  | succ n ih => change decode (p*(p^n)) = _; rw [decode_mul, ih, pow_succ']

private def zeroP (p : IntPolynomial) : Bool := p.all (· == 0)

def checksZero (p : Reduced) : Bool :=
  zeroP p.c0 && zeroP p.c1 && zeroP p.c2 && zeroP p.c3 && zeroP p.c4

private theorem value_eq_zero (p : IntPolynomial) (h : zeroP p = true) : value u p = 0 := by
  induction p with
  | nil => rfl
  | cons n p ih =>
    simp only [zeroP, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [value, h.1, ih h.2]

theorem decode_eq_zero (p : Reduced) (h : checksZero p = true) : decode p = 0 := by
  simp only [checksZero, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩
  simp [decode, value_eq_zero _ h0, value_eq_zero _ h1, value_eq_zero _ h2,
    value_eq_zero _ h3, value_eq_zero _ h4]


/-- Equality is tested by subtracting the reduced coefficient vectors. -/
def checksEqual (p q : Reduced) : Bool := checksZero (p-q)

theorem decode_eq_of_checksEqual (p q : Reduced) (h : checksEqual p q = true) :
    decode p = decode q := by
  have he := decode_eq_zero (p-q) h
  rwa [decode_sub, sub_eq_zero] at he

private theorem value_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (z : R) (p : IntPolynomial) : f (value z p) = value (f z) p := by
  induction p with
  | nil => simp [value]
  | cons n p ih => simp [value, ih]

private noncomputable def poly (p : Reduced) : (RatFunc ℚ)[X] :=
  let t : RatFunc ℚ := RatFunc.X
  C (value t p.c0) + C (t * value t p.c1) * X + C (t^2 * value t p.c2) * X^2 +
    C (t^3 * value t p.c3) * X^3 + C (t^4 * value t p.c4) * X^4

private theorem mk_poly_eq (p : Reduced) : (AdjoinRoot.mk polynomial) (poly p) = decode p := by
  rw [← AdjoinRoot.aeval_eq]
  simp [poly, decode, value_map, w, u]
  ring

private theorem poly_natDegree_le (p : Reduced) : (poly p).natDegree ≤ 4 := by
  dsimp only [poly]
  compute_degree!

private theorem polynomial_natDegree : polynomial.natDegree = 5 := by
  unfold polynomial planePolynomial
  compute_degree!
  exact RatFunc.X_ne_zero

private theorem value_at_integer_eq_zero (p : IntPolynomial) (n : ℤ)
    (h : value (RatFunc.X : RatFunc ℚ) p = 0) : value n p = 0 := by
  have h₀ : value (X : ℚ[X]) p = 0 := (IsFractionRing.injective ℚ[X] (RatFunc ℚ)) (by
    rwa [value_map, RatFunc.algebraMap_X, map_zero])
  have h₁ := congrArg (evalRingHom (n : ℚ)) h₀
  rw [value_map, map_zero] at h₁
  change value (eval (n : ℚ) X) p = 0 at h₁
  rw [eval_X] at h₁
  have h₂ : ((value n p : ℤ) : ℚ) = 0 := by
    change (Int.castRingHom ℚ) (value n p) = 0
    rwa [value_map]
  exact_mod_cast h₂

/-- Test the integer coefficient specializations in the basis `1,w,…,w⁴`. -/
def checksNonzeroAt (n : ℤ) (p : Reduced) : Bool :=
  (value n p.c0 != 0) || (value n p.c1 != 0) || (value n p.c2 != 0) ||
    (value n p.c3 != 0) || (value n p.c4 != 0)

/-- Any nonzero specialized coefficient proves nonzero evaluation in the model field. -/
theorem decode_ne_zero (n : ℤ) (p : Reduced) (hn : checksNonzeroAt n p = true) : decode p ≠ 0 := by
  intro h
  have hdiv : polynomial ∣ poly p := AdjoinRoot.mk_eq_zero.mp ((mk_poly_eq p).trans h)
  have he : poly p = 0 := by
    by_contra hp
    have H := (natDegree_le_of_dvd hdiv hp).trans (poly_natDegree_le p)
    rw [polynomial_natDegree] at H
    omega
  have hcoeff (i : ℕ) := congrArg (fun q : (RatFunc ℚ)[X] ↦ q.coeff i) he
  have h₀ : value (RatFunc.X : RatFunc ℚ) p.c0 = 0 := by
    simpa only [poly, coeff_add, coeff_zero, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow,
      Nat.reduceEqDiff, ite_eq_left, ite_eq_right, ite_false, mul_zero, add_zero] using hcoeff 0
  have h₁ : value (RatFunc.X : RatFunc ℚ) p.c1 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left RatFunc.X_ne_zero
    simpa only [poly, coeff_add, coeff_zero, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow,
      Nat.reduceEqDiff, ite_eq_left, ite_eq_right, ite_false, mul_zero, add_zero, zero_add, mul_one] using hcoeff 1
  have h₂ : value (RatFunc.X : RatFunc ℚ) p.c2 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 RatFunc.X_ne_zero)
    simpa only [poly, coeff_add, coeff_zero, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow,
      Nat.reduceEqDiff, ite_eq_left, ite_eq_right, ite_false, mul_zero, add_zero, zero_add, mul_one] using hcoeff 2
  have h₃ : value (RatFunc.X : RatFunc ℚ) p.c3 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 3 RatFunc.X_ne_zero)
    simpa only [poly, coeff_add, coeff_zero, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow,
      Nat.reduceEqDiff, ite_eq_left, ite_eq_right, ite_false, mul_zero, add_zero, zero_add, mul_one] using hcoeff 3
  have h₄ : value (RatFunc.X : RatFunc ℚ) p.c4 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 4 RatFunc.X_ne_zero)
    simpa only [poly, coeff_add, coeff_zero, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow,
      Nat.reduceEqDiff, ite_eq_left, ite_eq_right, ite_false, mul_zero, add_zero, zero_add, mul_one] using hcoeff 4
  simp [checksNonzeroAt, value_at_integer_eq_zero _ n h₀, value_at_integer_eq_zero _ n h₁,
    value_at_integer_eq_zero _ n h₂, value_at_integer_eq_zero _ n h₃, value_at_integer_eq_zero _ n h₄] at hn


/-- Coefficients after specializing the first coordinate at `1`. -/
structure AtOne where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ

private def addS (p q : AtOne) : AtOne := ⟨p.c0+q.c0, p.c1+q.c1, p.c2+q.c2, p.c3+q.c3, p.c4+q.c4⟩
private def negS (p : AtOne) : AtOne := ⟨-p.c0, -p.c1, -p.c2, -p.c3, -p.c4⟩
private def scaleS (a : ℤ) (p : AtOne) : AtOne := ⟨a*p.c0, a*p.c1, a*p.c2, a*p.c3, a*p.c4⟩
private def shiftS (p : AtOne) : AtOne :=
  ⟨-p.c4, p.c0-3*p.c4, p.c1+3*p.c4, p.c2+4*p.c4, p.c3-p.c4⟩
private def mulS (p q : AtOne) : AtOne :=
  addS (scaleS p.c0 q) (shiftS (addS (scaleS p.c1 q) (shiftS
    (addS (scaleS p.c2 q) (shiftS (addS (scaleS p.c3 q) (shiftS (scaleS p.c4 q))))))))

instance : Add AtOne := ⟨addS⟩
instance : Sub AtOne := ⟨fun p q ↦ addS p (negS q)⟩
instance : Neg AtOne := ⟨negS⟩
instance : Mul AtOne := ⟨mulS⟩
instance (n : ℕ) : OfNat AtOne n := ⟨⟨n, 0, 0, 0, 0⟩⟩

private def powS (p : AtOne) : ℕ → AtOne
  | 0 => 1
  | n + 1 => p * powS p n

instance : Pow AtOne ℕ := ⟨powS⟩

def specializeOne (p : Reduced) : AtOne :=
  ⟨value 1 p.c0, value 1 p.c1, value 1 p.c2, value 1 p.c3, value 1 p.c4⟩

@[simp] theorem specializeOne_u : specializeOne paramU = 1 := rfl
@[simp] theorem specializeOne_w : specializeOne paramW = ⟨0,1,0,0,0⟩ := rfl
@[simp] theorem specializeOne_ofNat (n : ℕ) : specializeOne (OfNat.ofNat n) = OfNat.ofNat n := by
  change (⟨value (1 : ℤ) [Int.ofNat n],0,0,0,0⟩ : AtOne) = ⟨Int.ofNat n,0,0,0,0⟩
  simp [value]

@[simp] theorem specializeOne_add (p q : Reduced) :
    specializeOne (p + q) = specializeOne p + specializeOne q := by
  change specializeOne (addR p q) = addS (specializeOne p) (specializeOne q)
  simp [specializeOne, addR, addS, value_add]

@[simp] theorem specializeOne_neg (p : Reduced) : specializeOne (-p) = -specializeOne p := by
  change specializeOne (negR p) = negS (specializeOne p)
  simp [specializeOne, negR, negS, value_scale]

@[simp] theorem specializeOne_sub (p q : Reduced) :
    specializeOne (p - q) = specializeOne p - specializeOne q := by
  change specializeOne (p + -q) = specializeOne p + -specializeOne q
  rw [specializeOne_add, specializeOne_neg]

private theorem specializeOne_scale (a : IntPolynomial) (p : Reduced) :
    specializeOne (scaleR a p) = scaleS (value 1 a) (specializeOne p) := by
  simp [specializeOne, scaleR, scaleS, value_mul]

private theorem specializeOne_shift (p : Reduced) :
    specializeOne (shiftR p) = shiftS (specializeOne p) := by
  simp [specializeOne, shiftR, shiftS, value_add, value_mul, value, sub_eq_add_neg]
  ring_nf
  simp

@[simp] theorem specializeOne_mul (p q : Reduced) :
    specializeOne (p * q) = specializeOne p * specializeOne q := by
  change specializeOne (mulR p q) = mulS (specializeOne p) (specializeOne q)
  simp only [mulR, show ∀ p q, specializeOne (addR p q) = addS (specializeOne p) (specializeOne q)
      from specializeOne_add, specializeOne_shift, specializeOne_scale]
  rfl

@[simp] theorem specializeOne_pow (p : Reduced) (n : ℕ) :
    specializeOne (p^n) = specializeOne p^n := by
  induction n with
  | zero => change specializeOne (1 : Reduced) = (1 : AtOne); exact specializeOne_ofNat 1
  | succ n ih => change specializeOne (p*p^n) = specializeOne p*specializeOne p^n; rw [specializeOne_mul, ih]

def AtOne.hasNonzeroCoefficient (p : AtOne) : Bool :=
  (p.c0 != 0) || (p.c1 != 0) || (p.c2 != 0) || (p.c3 != 0) || (p.c4 != 0)

/-- Computing in the specialized quotient is enough to detect a nonzero model element. -/
theorem decode_ne_zero_of_specializeOne (p : Reduced)
    (h : (specializeOne p).hasNonzeroCoefficient = true) : decode p ≠ 0 :=
  decode_ne_zero 1 p h

private def coefBound : IntPolynomial → ℕ
  | [] => 0
  | n :: p => n.natAbs + coefBound p

private theorem coefBound_add (p q : IntPolynomial) : coefBound (add p q) ≤ coefBound p + coefBound q := by
  induction p generalizing q with
  | nil => simp [add,coefBound]
  | cons a p ih =>
    cases q with
    | nil => simp [add,coefBound]
    | cons b q =>
      simp only [add,coefBound]
      have hn := Int.natAbs_add_le a b
      have hp := ih q
      omega

private theorem coefBound_scale (a : ℤ) (p : IntPolynomial) :
    coefBound (scale a p) = a.natAbs * coefBound p := by
  unfold scale
  split
  · simp_all [coefBound]
  · induction p with
    | nil => simp [coefBound]
    | cons b p ih => simp only [List.map_cons, coefBound, Int.natAbs_mul, ih, Nat.mul_add]

private theorem coefBound_mul (p q : IntPolynomial) :
    coefBound (mul p q) ≤ coefBound p * coefBound q := by
  induction p with
  | nil => simp [mul,coefBound]
  | cons a p ih =>
    cases q with
    | nil => simp [mul,coefBound]
    | cons b q =>
      simp only [mul, coefBound, Nat.add_mul]
      exact (coefBound_add _ _).trans (by
        rw [coefBound_scale]
        simpa [coefBound, mul] using Nat.add_le_add_left ih (a.natAbs * coefBound (b::q)))

private def bound (p : Reduced) : ℕ :=
  coefBound p.c0 + coefBound p.c1 + coefBound p.c2 + coefBound p.c3 + coefBound p.c4

private theorem bound_add (p q : Reduced) : bound (addR p q) ≤ bound p + bound q := by
  dsimp only [bound,addR]
  have h0 := coefBound_add p.c0 q.c0
  have h1 := coefBound_add p.c1 q.c1
  have h2 := coefBound_add p.c2 q.c2
  have h3 := coefBound_add p.c3 q.c3
  have h4 := coefBound_add p.c4 q.c4
  omega

private theorem bound_neg (p : Reduced) : bound (negR p) = bound p := by
  simp [bound, negR, coefBound_scale]

private theorem bound_scale (a : IntPolynomial) (p : Reduced) :
    bound (scaleR a p) ≤ coefBound a * bound p := by
  simp only [bound, scaleR, Nat.mul_add]
  gcongr <;> apply coefBound_mul

private theorem bound_shift (p : Reduced) : bound (shiftR p) ≤ 100 * bound p := by
  have h0 := coefBound_mul p.c4 [0,0,0,0,0,0,0,0,0,0,-1]
  have h1 := (coefBound_add p.c0 _).trans (Nat.add_le_add_left
    (coefBound_mul p.c4 [0,0,0,0,0,1,-1,2,-1,-2,-1,-1]) _)
  have h2 := (coefBound_add p.c1 _).trans (Nat.add_le_add_left
    (coefBound_mul p.c4 [0,0,-1,1,2,1,1,-1,2,-1,-1]) _)
  have h3 := (coefBound_add p.c2 _).trans (Nat.add_le_add_left
    (coefBound_mul p.c4 [0,-2,0,2,4,-2,0,2]) _)
  have h4 := (coefBound_add p.c3 _).trans (Nat.add_le_add_left
    (coefBound_mul p.c4 [-1,-2,1,2,-1]) _)
  change _ ≤ 100 * _
  simp only [bound, shiftR]
  norm_num [coefBound] at h0 h1 h2 h3 h4
  omega

private theorem bound_mul (p q : Reduced) : bound (mulR p q) ≤ 100^4 * bound p * bound q := by
  unfold mulR
  calc
    _ ≤ coefBound p.c0 * bound q + 100 * (coefBound p.c1 * bound q + 100 *
        (coefBound p.c2 * bound q + 100 * (coefBound p.c3 * bound q + 100 * (coefBound p.c4 * bound q)))) := by
      refine (bound_add _ _).trans (Nat.add_le_add (bound_scale _ _) ?_)
      refine (bound_shift _).trans (Nat.mul_le_mul_left _ ?_)
      refine (bound_add _ _).trans (Nat.add_le_add (bound_scale _ _) ?_)
      refine (bound_shift _).trans (Nat.mul_le_mul_left _ ?_)
      refine (bound_add _ _).trans (Nat.add_le_add (bound_scale _ _) ?_)
      refine (bound_shift _).trans (Nat.mul_le_mul_left _ ?_)
      refine (bound_add _ _).trans (Nat.add_le_add (bound_scale _ _) ?_)
      exact (bound_shift _).trans (Nat.mul_le_mul_left _ (bound_scale _ _))
    _ = (coefBound p.c0 + 100*coefBound p.c1 + 100^2*coefBound p.c2 +
        100^3*coefBound p.c3 + 100^4*coefBound p.c4) * bound q := by ring
    _ ≤ 100^4 * bound p * bound q := by
      refine Nat.mul_le_mul_right _ ?_
      unfold bound
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have h0 : coefBound p.c0 ≤ 100^4 * coefBound p.c0 := Nat.le_mul_of_pos_left _ (by decide)
      have h1 := Nat.mul_le_mul_right (coefBound p.c1) (by decide : 100 ≤ 100^4)
      have h2 := Nat.mul_le_mul_right (coefBound p.c2) (by decide : 100^2 ≤ 100^4)
      have h3 := Nat.mul_le_mul_right (coefBound p.c3) (by decide : 100^3 ≤ 100^4)
      omega

private theorem zeroP_of_value_zero (p : IntPolynomial) (n : ℕ) (hn : coefBound p < n)
    (hz : value (n : ℤ) p = 0) : zeroP p = true := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have hp : coefBound p < n := lt_of_le_of_lt (by simp [coefBound]) hn
    have hb : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hv : a + (n : ℤ)*value (n : ℤ) p = 0 := by simpa [value] using hz
    have ha : a = -((n : ℤ)*value (n : ℤ) p) := eq_neg_of_add_eq_zero_left hv
    have htail : value (n : ℤ) p = 0 := by
      by_contra ht
      have hAbs : a.natAbs < n := by simp only [coefBound] at hn; omega
      rw [ha, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at hAbs
      exact (not_lt_of_ge (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr ht))) hAbs
    change (a == 0 && zeroP p) = true
    rw [ha, htail, ih hp htail]
    simp


/-- Embed a single coefficient polynomial in the `w`-constant slot. -/
def ofCoefficient (p : List ℤ) : Reduced := ⟨p,[],[],[],[]⟩

/-- Evaluate a coefficient vector at a specified value of the second coordinate. -/
noncomputable def decodeAt (p : Reduced) (z : PlaneField) : PlaneField :=
  value u p.c0 + z*value u p.c1 + z^2*value u p.c2 + z^3*value u p.c3 + z^4*value u p.c4

@[simp] theorem decode_ofCoefficient (p : List ℤ) :
    decode (ofCoefficient p) = value u p := by simp [decode, ofCoefficient, value]

theorem decodeAt_eq_ofCoefficient (p : Reduced) (z : PlaneField) :
    decodeAt p z = decode (ofCoefficient p.c0) + z*decode (ofCoefficient p.c1) +
      z^2*decode (ofCoefficient p.c2) + z^3*decode (ofCoefficient p.c3) + z^4*decode (ofCoefficient p.c4) := by
  simp [decodeAt]

theorem map_decode (σ : PlaneField →+* PlaneField) (hu : σ u = u) (p : Reduced) :
    σ (decode p) = decodeAt p (σ w) := by
  simp only [decode, decodeAt, map_add, map_mul, map_pow, value_map, hu]

theorem map_decode_ofCoefficient (σ : PlaneField →+* PlaneField) (hu : σ u = u) (p : List ℤ) :
    σ (decode (ofCoefficient p)) = decode (ofCoefficient p) := by
  rw [map_decode σ hu]
  rw [decode_ofCoefficient]
  simp [decodeAt, ofCoefficient, value]

/-- Integer evaluation of the five coefficient polynomials, with the quintic relation
specialized at the same integer. -/
def evaluateAt (n : ℤ) (p : Reduced) : AtOne :=
  ⟨value n p.c0, value n p.c1, value n p.c2, value n p.c3, value n p.c4⟩

private def shiftAt (n : ℤ) (p : AtOne) : AtOne :=
  ⟨p.c4 * value n [0,0,0,0,0,0,0,0,0,0,-1],
    p.c0 + p.c4 * value n [0,0,0,0,0,1,-1,2,-1,-2,-1,-1],
    p.c1 + p.c4 * value n [0,0,-1,1,2,1,1,-1,2,-1,-1],
    p.c2 + p.c4 * value n [0,-2,0,2,4,-2,0,2],
    p.c3 + p.c4 * value n [-1,-2,1,2,-1]⟩

def multiplyAt (n : ℤ) (p q : AtOne) : AtOne :=
  addS (scaleS p.c0 q) (shiftAt n (addS (scaleS p.c1 q) (shiftAt n
    (addS (scaleS p.c2 q) (shiftAt n (addS (scaleS p.c3 q) (shiftAt n (scaleS p.c4 q))))))))

def powerAt (n : ℤ) (p : AtOne) : ℕ → AtOne
  | 0 => 1
  | k+1 => multiplyAt n p (powerAt n p k)

@[simp] theorem evaluateAt_add (n : ℤ) (p q : Reduced) :
    evaluateAt n (p+q) = evaluateAt n p + evaluateAt n q := by
  change evaluateAt n (addR p q) = addS (evaluateAt n p) (evaluateAt n q)
  simp [evaluateAt, addR, addS, value_add]

@[simp] theorem evaluateAt_neg (n : ℤ) (p : Reduced) : evaluateAt n (-p) = -evaluateAt n p := by
  change evaluateAt n (negR p) = negS (evaluateAt n p)
  simp [evaluateAt, negR, negS, value_scale]

@[simp] theorem evaluateAt_sub (n : ℤ) (p q : Reduced) :
    evaluateAt n (p-q) = evaluateAt n p - evaluateAt n q := by
  change evaluateAt n (p + -q) = evaluateAt n p + -evaluateAt n q
  rw [evaluateAt_add, evaluateAt_neg]

private theorem evaluateAt_scale (n : ℤ) (a : IntPolynomial) (p : Reduced) :
    evaluateAt n (scaleR a p) = scaleS (value n a) (evaluateAt n p) := by
  simp [evaluateAt, scaleR, scaleS, value_mul]

private theorem evaluateAt_shift (n : ℤ) (p : Reduced) :
    evaluateAt n (shiftR p) = shiftAt n (evaluateAt n p) := by
  simp [evaluateAt, shiftR, shiftAt, value_add, value_mul]

@[simp] theorem evaluateAt_mul (n : ℤ) (p q : Reduced) :
    evaluateAt n (p*q) = multiplyAt n (evaluateAt n p) (evaluateAt n q) := by
  change evaluateAt n (mulR p q) = multiplyAt n (evaluateAt n p) (evaluateAt n q)
  simp only [mulR, show ∀ p q, evaluateAt n (addR p q) = addS (evaluateAt n p) (evaluateAt n q)
      from evaluateAt_add n, evaluateAt_shift, evaluateAt_scale]
  rfl

@[simp] theorem evaluateAt_pow (n : ℤ) (p : Reduced) (k : ℕ) :
    evaluateAt n (p^k) = powerAt n (evaluateAt n p) k := by
  induction k with
  | zero =>
    change (⟨value n [1],0,0,0,0⟩ : AtOne) = ⟨1,0,0,0,0⟩
    simp [value]
  | succ k ih => change evaluateAt n (p*p^k) = multiplyAt n (evaluateAt n p) (powerAt n (evaluateAt n p) k)
                 rw [evaluateAt_mul, ih]

@[simp] theorem evaluateAt_nat (n : ℤ) (k : ℕ) : evaluateAt n (OfNat.ofNat k) = OfNat.ofNat k := by
  change (⟨value n [Int.ofNat k],0,0,0,0⟩ : AtOne) = ⟨Int.ofNat k,0,0,0,0⟩
  simp [value]

/-- A coefficient vector together with a bound on the sum of its absolute coefficients. -/
structure Bounded where
  representative : Reduced
  budget : ℕ
  withinBudget : bound representative ≤ budget

def Bounded.ofReduced (p : Reduced) : Bounded := ⟨p, bound p, le_rfl⟩

instance : Add Bounded := ⟨fun p q ↦ ⟨p.representative+q.representative, p.budget+q.budget,
  (bound_add p.representative q.representative).trans (Nat.add_le_add p.withinBudget q.withinBudget)⟩⟩
instance : Neg Bounded := ⟨fun p ↦ ⟨-p.representative, p.budget,
  (bound_neg p.representative).symm ▸ p.withinBudget⟩⟩
instance : Sub Bounded := ⟨fun p q ↦ p + -q⟩
instance : Mul Bounded := ⟨fun p q ↦ ⟨p.representative*q.representative, 100^4*p.budget*q.budget,
  (bound_mul p.representative q.representative).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ p.withinBudget) q.withinBudget)⟩⟩
instance (n : ℕ) : OfNat Bounded n := ⟨⟨OfNat.ofNat n, n, by
  change bound ⟨[Int.ofNat n], [], [], [], []⟩ ≤ n
  simp [bound, coefBound]⟩⟩

private def boundedPow (p : Bounded) : ℕ → Bounded
  | 0 => 1
  | n+1 => p * boundedPow p n

instance : Pow Bounded ℕ := ⟨boundedPow⟩

@[simp] theorem ofReduced_representative (p : Reduced) : (Bounded.ofReduced p).representative = p := rfl
@[simp] theorem bounded_add_repr (p q : Bounded) :
    (p+q).representative = p.representative + q.representative := rfl
@[simp] theorem bounded_sub_repr (p q : Bounded) :
    (p-q).representative = p.representative - q.representative := rfl
@[simp] theorem bounded_neg_repr (p : Bounded) : (-p).representative = -p.representative := rfl
@[simp] theorem bounded_mul_repr (p q : Bounded) :
    (p*q).representative = p.representative * q.representative := rfl
@[simp] theorem bounded_pow_repr (p : Bounded) (n : ℕ) :
    (p^n).representative = p.representative^n := by
  induction n with
  | zero => rfl
  | succ n ih => change (p * p^n).representative = p.representative * p.representative^n
                 rw [bounded_mul_repr, ih]
@[simp] theorem bounded_nat_repr (n : ℕ) : (OfNat.ofNat n : Bounded).representative = OfNat.ofNat n := rfl

/-- Zero checking via integer evaluation at a base exceeding all coefficient magnitudes. -/
theorem bounded_decode_eq_zero (p : Bounded) (n : ℕ) (hn : p.budget < n)
    (hz : (evaluateAt (n : ℤ) p.representative).hasNonzeroCoefficient = false) :
    decode p.representative = 0 := by
  have h := p.withinBudget.trans_lt hn
  unfold bound at h
  simp only [AtOne.hasNonzeroCoefficient, evaluateAt, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hz
  rcases hz with ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩
  apply decode_eq_zero
  simp only [checksZero, Bool.and_eq_true]
  exact ⟨⟨⟨⟨zeroP_of_value_zero _ n (by omega) h0,
    zeroP_of_value_zero _ n (by omega) h1⟩, zeroP_of_value_zero _ n (by omega) h2⟩,
    zeroP_of_value_zero _ n (by omega) h3⟩, zeroP_of_value_zero _ n (by omega) h4⟩

end Remark35Rational.Certificate
