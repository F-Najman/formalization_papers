import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Clearing denominators in iterated implicit derivatives

The iterated derivatives of an implicit algebraic coordinate are
polynomial numerators divided by powers of its partial derivative.
The recurrence is the one used at the infinite places in Rémond's
Lemma 6.1. The lemmas accept the actual derivations on the extension field.
-/

open MvPolynomial

namespace GonalityDensity

noncomputable section

variable {k : Type*} [CommRing k] {σ : Type*}

/-- The numerator update after taking one more partial derivative. -/
def implicitNumeratorStep (P : MvPolynomial (Option σ) k) (i : σ) (m : ℕ)
    (Q : MvPolynomial (Option σ) k) : MvPolynomial (Option σ) k :=
  let R := pderiv none P
  let S := pderiv (some i) P
  R ^ 2 * pderiv (some i) Q - R * S * pderiv none Q +
    C (m : k) * Q * (S * pderiv none R - R * pderiv (some i) R)

/-- Starting with one derivative, prepend the derivatives specified by
the list. This form does not require commutativity of the derivations. -/
def implicitDerivativeNumerator (P : MvPolynomial (Option σ) k) (i₀ : σ) :
    List σ → MvPolynomial (Option σ) k
  | [] => -pderiv (some i₀) P
  | i :: w => implicitNumeratorStep P i (2 * w.length + 1) (implicitDerivativeNumerator P i₀ w)

private theorem derivativeDegree_le (i : Option σ) (Q : MvPolynomial (Option σ) k) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree :=
  (MvPolynomial.totalDegree_pderiv_le i Q).trans (Nat.sub_le _ _)

/-- Each recurrence step increases the total degree by at most twice
the degree of the defining polynomial. -/
theorem totalDegree_implicitNumeratorStep_le (P Q : MvPolynomial (Option σ) k) (i : σ) (m : ℕ) :
    (implicitNumeratorStep P i m Q).totalDegree ≤ Q.totalDegree + 2 * P.totalDegree := by
  let R := pderiv none P
  let S := pderiv (some i) P
  have hR : R.totalDegree ≤ P.totalDegree := derivativeDegree_le _ P
  have hS : S.totalDegree ≤ P.totalDegree := derivativeDegree_le _ P
  have hCross : (S * pderiv none R - R * pderiv (some i) R).totalDegree ≤ 2 * P.totalDegree := by
    apply (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by
        have := derivativeDegree_le (σ := σ) none R
        omega)
    · exact (totalDegree_mul _ _).trans (by
        have := derivativeDegree_le (some i) R
        omega)
  change (R ^ 2 * pderiv (some i) Q - R * S * pderiv none Q +
    C (m : k) * Q * (S * pderiv none R - R * pderiv (some i) R)).totalDegree ≤ _
  apply (totalDegree_add _ _).trans (max_le ?_ ?_)
  · apply (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by
        have := totalDegree_pow R 2
        have := derivativeDegree_le (some i) Q
        omega)
    · exact (totalDegree_mul _ _).trans (by
        have := totalDegree_mul R S
        have := derivativeDegree_le (σ := σ) none Q
        omega)
  · exact (totalDegree_mul _ _).trans (by
      have h := totalDegree_mul (C (m : k) : MvPolynomial (Option σ) k) Q
      rw [totalDegree_C, zero_add] at h
      omega)

/-- The numerator of a derivative of positive order `r` has total
degree at most `(2r - 1) * deg P`. -/
theorem totalDegree_implicitDerivativeNumerator_le (P : MvPolynomial (Option σ) k) (i₀ : σ)
    (w : List σ) :
    (implicitDerivativeNumerator P i₀ w).totalDegree ≤ (2 * w.length + 1) * P.totalDegree := by
  induction w with
  | nil =>
    simpa only [implicitDerivativeNumerator, totalDegree_neg, List.length_nil, mul_zero, zero_add,
      one_mul] using derivativeDegree_le (some i₀) P
  | cons i w ih =>
    exact (totalDegree_implicitNumeratorStep_le P _ i _).trans (by
      simp only [List.length_cons, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at *
      omega)

section Evaluation

variable {F : Type*} [CommRing F] [Algebra k F] [DecidableEq σ]

/-- The chain rule with one distinguished dependent coordinate. -/
theorem derivation_aeval_option (D : Derivation k F F) (x : σ → F) (y : F) (i : σ)
    (hD : ∀ j, D (x j) = if i = j then 1 else 0) (P : MvPolynomial (Option σ) k) :
    D (aeval (fun j => j.elim y x) P) =
      aeval (fun j => j.elim y x) (pderiv (some i) P) +
        aeval (fun j => j.elim y x) (pderiv none P) * D y := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]; ring
  | mul_X P j hP =>
    cases j with
    | none =>
      simp [Derivation.leibniz, hP, pderiv_X, smul_eq_mul]
      ring
    | some j =>
      by_cases hij : i = j
      · subst j
        simp [Derivation.leibniz, hP, hD, pderiv_X, smul_eq_mul]
        ring
      · simp [Derivation.leibniz, hP, hD, hij, pderiv_X, smul_eq_mul]
        ring

private theorem implicitNumeratorStep_evaluation (D : Derivation k F F) (x : σ → F) (y : F) (i : σ)
    (hD : ∀ j, D (x j) = if i = j then 1 else 0) (P Q : MvPolynomial (Option σ) k)
    (m : ℕ) (hm : 0 < m) (t : F)
    (hR : let ev := aeval (fun j => j.elim y x)
      ev (pderiv none P) * D y = -ev (pderiv (some i) P))
    (hQ : let ev := aeval (fun j => j.elim y x)
      ev (pderiv none P) ^ m * t = ev Q) :
    let ev := aeval (fun j => j.elim y x)
    ev (pderiv none P) ^ (m + 2) * D t = ev (implicitNumeratorStep P i m Q) := by
  let ev : MvPolynomial (Option σ) k →ₐ[k] F := aeval (fun j : Option σ => j.elim y x)
  let R := pderiv none P
  let S := pderiv (some i) P
  have hDy : ev R * D y = -ev S := hR
  have hQt : ev R ^ m * t = ev Q := hQ
  have hPow : ev R ^ (m - 1) * ev R ^ 2 = ev R ^ m * ev R := by
    rw [← pow_add, ← pow_succ]
    congr 1
    omega
  have hPart (U : MvPolynomial (Option σ) k) :
      D (ev U) = ev (pderiv (some i) U) + ev (pderiv none U) * D y :=
    derivation_aeval_option D x y i hD U
  have hCalc : ev R ^ 2 * D (ev R ^ m * t) =
      ev R ^ (m + 2) * D t + (m : F) * ev R * ev Q * D (ev R) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    rw [pow_add, ← hQt]
    linear_combination (m : F) * t * D (ev R) * hPow
  change ev R ^ (m + 2) * D t = _
  calc
    ev R ^ (m + 2) * D t =
        ev R ^ 2 * D (ev Q) - (m : F) * ev R * ev Q * D (ev R) := by
      rw [hQt] at hCalc
      exact (eq_sub_iff_add_eq).mpr hCalc.symm
    _ = ev (implicitNumeratorStep P i m Q) := by
      rw [hPart Q, hPart R]
      change _ = ev (R ^ 2 * pderiv (some i) Q - R * S * pderiv none Q +
        C (m : k) * Q * (S * pderiv none R - R * pderiv (some i) R))
      simp only [map_add, map_sub, map_mul, map_pow, map_natCast]
      linear_combination
        (ev R * ev (pderiv none Q) - (m : F) * ev Q * ev (pderiv none R)) * hDy

/-- An exact identity for every iterated derivative of an algebraic
coordinate, before taking absolute values. -/
theorem implicitDerivativeNumerator_evaluation
    (D : σ → Derivation k F F) (x : σ → F) (y : F)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (P : MvPolynomial (Option σ) k) (hP : aeval (fun j => j.elim y x) P = 0)
    (i₀ : σ) (w : List σ) :
    let ev := aeval (fun j => j.elim y x)
    ev (pderiv none P) ^ (2 * w.length + 1) * w.foldr (fun i z => D i z) (D i₀ y) =
      ev (implicitDerivativeNumerator P i₀ w) := by
  let ev : MvPolynomial (Option σ) k →ₐ[k] F := aeval (fun j : Option σ => j.elim y x)
  have hImp (i : σ) : ev (pderiv none P) * D i y = -ev (pderiv (some i) P) := by
    have h := derivation_aeval_option (D i) x y i (hD i) P
    change D i (ev P) = _ at h
    rw [show ev P = 0 from hP, map_zero] at h
    linear_combination -h
  induction w with
  | nil =>
    simpa only [List.length_nil, mul_zero, zero_add, pow_one, List.foldr_nil,
      implicitDerivativeNumerator, map_neg] using hImp i₀
  | cons i w ih =>
    have h := implicitNumeratorStep_evaluation (D i) x y i (hD i) P
      (implicitDerivativeNumerator P i₀ w) (2 * w.length + 1) (by omega) _ (hImp i) ih
    simpa only [List.length_cons, List.foldr_cons, implicitDerivativeNumerator,
      show 2 * (w.length + 1) + 1 = (2 * w.length + 1) + 2 by omega] using h

end Evaluation
end
end GonalityDensity

#print axioms GonalityDensity.totalDegree_implicitDerivativeNumerator_le
#print axioms GonalityDensity.implicitDerivativeNumerator_evaluation
