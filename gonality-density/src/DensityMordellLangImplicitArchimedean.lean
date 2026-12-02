import DensityMordellLangImplicitDerivatives
import DensityMordellLangPolynomialLength
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absolute-value bound for implicit derivatives

The recurrence for the numerator gives a factorial bound with a fixed
exponential base. This yields an estimate after dividing by the
factorial and the appropriate power of the implicit partial derivative.
-/

open MvPolynomial

namespace GonalityDensity

noncomputable section

variable {k σ : Type*} [Field k]

private theorem polynomialLength_mul_le_of_le (v : AbsoluteValue k ℝ)
    {U V : MvPolynomial σ k} {a b : ℝ}
    (hU : polynomialLength v U ≤ a) (hV : polynomialLength v V ≤ b) :
    polynomialLength v (U * V) ≤ a * b :=
  (polynomialLength_mul_le v U V).trans
    (mul_le_mul hU hV (polynomialLength_nonneg v V) ((polynomialLength_nonneg v U).trans hU))

/-- For a numerator of degree at most m times the defining degree, one
recurrence step multiplies the length by at most 4 m D³ L². -/
theorem polynomialLength_implicitNumeratorStep_le (v : AbsoluteValue k ℝ)
    (P Q : MvPolynomial (Option σ) k) (i : σ) (m : ℕ)
    (hQ : Q.totalDegree ≤ m * P.totalDegree) :
    polynomialLength v (implicitNumeratorStep P i m Q) ≤
      4 * (m : ℝ) * (P.totalDegree : ℝ) ^ 3 * polynomialLength v P ^ 2 *
        polynomialLength v Q := by
  let R := pderiv none P
  let S := pderiv (some i) P
  let D : ℝ := P.totalDegree
  let L := polynomialLength v P
  let q := polynomialLength v Q
  let T := (m : ℝ) * D ^ 3 * L ^ 2 * q
  have hR : polynomialLength v R ≤ D * L := polynomialLength_pderiv_le v P _ le_rfl
  have hS : polynomialLength v S ≤ D * L := polynomialLength_pderiv_le v P _ le_rfl
  have hDerR (j : Option σ) : polynomialLength v (pderiv j R) ≤ D * (D * L) := by
    refine (polynomialLength_pderiv_le v R j ?_).trans
      (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _))
    exact (totalDegree_pderiv_le _ _).trans (Nat.sub_le _ _)
  have hDerQ (j : Option σ) : polynomialLength v (pderiv j Q) ≤ (m : ℝ) * D * q := by
    simpa only [Nat.cast_mul] using polynomialLength_pderiv_le v Q j hQ
  have hFirst : polynomialLength v (R ^ 2 * pderiv (some i) Q) ≤ T := by
    rw [pow_two]
    refine (polynomialLength_mul_le_of_le v (polynomialLength_mul_le_of_le v hR hR)
      (hDerQ _)).trans_eq ?_
    unfold T
    ring
  have hSecond : polynomialLength v (R * S * pderiv none Q) ≤ T := by
    refine (polynomialLength_mul_le_of_le v (polynomialLength_mul_le_of_le v hR hS)
      (hDerQ _)).trans_eq ?_
    unfold T
    ring
  have hC : polynomialLength v (C (m : k) : MvPolynomial (Option σ) k) ≤ (m : ℝ) := by
    rw [polynomialLength_C]
    exact v.apply_nat_le_self m
  have hDifference : polynomialLength v (S * pderiv none R - R * pderiv (some i) R) ≤
      (D * L) * (D * (D * L)) + (D * L) * (D * (D * L)) :=
    (polynomialLength_sub_le v _ _).trans <|
      add_le_add (polynomialLength_mul_le_of_le v hS (hDerR _))
        (polynomialLength_mul_le_of_le v hR (hDerR _))
  have hThird : polynomialLength v
      (C (m : k) * Q * (S * pderiv none R - R * pderiv (some i) R)) ≤ 2 * T := by
    refine (polynomialLength_mul_le_of_le v (polynomialLength_mul_le_of_le v hC le_rfl)
      hDifference).trans_eq ?_
    unfold T
    ring
  change polynomialLength v (R ^ 2 * pderiv (some i) Q - R * S * pderiv none Q +
    C (m : k) * Q * (S * pderiv none R - R * pderiv (some i) R)) ≤ _
  refine (polynomialLength_add_le v _ _).trans (add_le_add
    ((polynomialLength_sub_le v _ _).trans (add_le_add hFirst hSecond)) hThird) |>.trans_eq ?_
  unfold T D L q
  ring

/-- The absolute-value length grows at most factorially with a fixed
exponential factor independent of the order of differentiation. -/
theorem polynomialLength_implicitDerivativeNumerator_le (v : AbsoluteValue k ℝ)
    (P : MvPolynomial (Option σ) k) (i₀ : σ) (w : List σ) :
    let D : ℝ := P.totalDegree
    let L := polynomialLength v P
    polynomialLength v (implicitDerivativeNumerator P i₀ w) ≤
      D * (8 * D ^ 3) ^ w.length * (w.length.factorial : ℝ) * L ^ (2 * w.length + 1) := by
  let D : ℝ := P.totalDegree
  let L := polynomialLength v P
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hL : 0 ≤ L := polynomialLength_nonneg _ _
  induction w with
  | nil =>
    simpa [implicitDerivativeNumerator, D, L] using polynomialLength_pderiv_le v P (some i₀) le_rfl
  | cons i w ih =>
    let n := w.length
    have hNum : 0 ≤ polynomialLength v (implicitDerivativeNumerator P i₀ w) :=
      polynomialLength_nonneg _ _
    change polynomialLength v (implicitDerivativeNumerator P i₀ w) ≤
      D * (8 * D ^ 3) ^ n * (n.factorial : ℝ) * L ^ (2 * n + 1) at ih
    change polynomialLength v (implicitNumeratorStep P i (2 * n + 1)
        (implicitDerivativeNumerator P i₀ w)) ≤
      D * (8 * D ^ 3) ^ (n + 1) * ((n + 1).factorial : ℝ) * L ^ (2 * (n + 1) + 1)
    let a : ℝ := 4 * ((2 * n + 1 : ℕ) : ℝ) * D ^ 3 * L ^ 2
    let b : ℝ := (8 * D ^ 3) * ((n : ℝ) + 1) * L ^ 2
    have ha : a ≤ b := by
      dsimp [a, b]
      push_cast
      nlinarith [mul_nonneg (pow_nonneg hD 3) (sq_nonneg L)]
    calc
      _ ≤ a * polynomialLength v (implicitDerivativeNumerator P i₀ w) :=
        polynomialLength_implicitNumeratorStep_le v P _ i _
          (totalDegree_implicitDerivativeNumerator_le P i₀ w)
      _ ≤ b * (D * (8 * D ^ 3) ^ n * (n.factorial : ℝ) * L ^ (2 * n + 1)) :=
        mul_le_mul ha ih hNum (by dsimp [b]; positivity)
      _ = _ := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ,
          show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]
        dsimp [b]
        ring

section Specialize

variable {A F : Type*} [CommRing A] [Algebra k A] [Field F] [Algebra k F] [DecidableEq σ]

/-- An absolute-value estimate on the residue of an actual iterated
derivative. The derivation acts on the chart ring before specialization. -/
theorem abv_implicitDerivative_specialization_le (v : AbsoluteValue F ℝ) (φ : A →ₐ[k] F)
    (D : σ → Derivation k A A) (x : σ → A) (y : A)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : ∀ i, v (φ (x i)) ≤ 1) (hy : v (φ y) ≤ 1)
    (P : MvPolynomial (Option σ) k) (hP : aeval (fun j => j.elim y x) P = 0)
    (hR : φ (aeval (fun j => j.elim y x) (pderiv none P)) ≠ 0)
    (i₀ : σ) (w : List σ) :
    let r := v (φ (aeval (fun j => j.elim y x) (pderiv none P)))
    let L := polynomialLength (pullbackAbsoluteValue v (algebraMap k F)) P
    let d : ℝ := P.totalDegree
    v (φ (w.foldr (fun i z => D i z) (D i₀ y))) ≤
      d * (8 * d ^ 3) ^ w.length * (w.length.factorial : ℝ) * (L / r) ^ (2 * w.length + 1) := by
  let e := 2 * w.length + 1
  let z := w.foldr (fun i t => D i t) (D i₀ y)
  let ev : MvPolynomial (Option σ) k →ₐ[k] A := aeval (fun j => j.elim y x)
  let r := v (φ (ev (pderiv none P)))
  let d : ℝ := P.totalDegree
  let L := polynomialLength (pullbackAbsoluteValue v (algebraMap k F)) P
  let B := d * (8 * d ^ 3) ^ w.length * (w.length.factorial : ℝ)
  have hPos : 0 < r := v.pos hR
  have hEq : (ev (pderiv none P)) ^ e * z = ev (implicitDerivativeNumerator P i₀ w) :=
    implicitDerivativeNumerator_evaluation D x y hD P hP i₀ w
  have hMap : φ ((ev (pderiv none P)) ^ e * z) = φ (ev (implicitDerivativeNumerator P i₀ w)) :=
    congrArg φ hEq
  have hSpec (Q : MvPolynomial (Option σ) k) : φ (ev Q) =
      eval₂ (algebraMap k F) (fun j : Option σ => j.elim (φ y) (φ ∘ x)) Q := by
    have hp : φ.comp ev = aeval (fun j : Option σ => j.elim (φ y) (φ ∘ x)) := by
      ext j
      cases j <;> simp [ev, Function.comp_def]
    exact DFunLike.congr_fun hp Q
  have hE : v (φ (ev (implicitDerivativeNumerator P i₀ w))) ≤
      polynomialLength (pullbackAbsoluteValue v (algebraMap k F))
        (implicitDerivativeNumerator P i₀ w) := by
    rw [hSpec]
    exact abv_eval₂_le_polynomialLength v (algebraMap k F) _ _ fun j =>
      j.casesOn hy hx
  have h := hE.trans (polynomialLength_implicitDerivativeNumerator_le _ P i₀ w)
  rw [← hMap, map_mul, map_pow, map_mul, map_pow] at h
  change r ^ e * v (φ z) ≤ B * L ^ e at h
  change v (φ z) ≤ B * (L / r) ^ e
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hPos _), mul_comm]
  exact h

/-- Direct evaluation when the derivations act on the valued field. -/
theorem abv_implicitDerivative_le (v : AbsoluteValue F ℝ)
    (D : σ → Derivation k F F) (x : σ → F) (y : F)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : ∀ i, v (x i) ≤ 1) (hy : v y ≤ 1)
    (P : MvPolynomial (Option σ) k) (hP : aeval (fun j => j.elim y x) P = 0)
    (hR : aeval (fun j => j.elim y x) (pderiv none P) ≠ 0)
    (i₀ : σ) (w : List σ) :
    let r := v (aeval (fun j => j.elim y x) (pderiv none P))
    let L := polynomialLength (pullbackAbsoluteValue v (algebraMap k F)) P
    let d : ℝ := P.totalDegree
    v (w.foldr (fun i z => D i z) (D i₀ y)) ≤
      d * (8 * d ^ 3) ^ w.length * (w.length.factorial : ℝ) * (L / r) ^ (2 * w.length + 1) :=
  abv_implicitDerivative_specialization_le v (AlgHom.id k F) D x y hD hx hy P hP hR i₀ w

end Specialize
end
end GonalityDensity

#print axioms GonalityDensity.polynomialLength_implicitNumeratorStep_le
#print axioms GonalityDensity.polynomialLength_implicitDerivativeNumerator_le
#print axioms GonalityDensity.abv_implicitDerivative_specialization_le
#print axioms GonalityDensity.abv_implicitDerivative_le
