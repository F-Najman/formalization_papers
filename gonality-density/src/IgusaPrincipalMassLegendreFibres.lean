import IgusaPrincipalMassDeuring
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Equation
import Mathlib.Tactic.ComputeDegree

/-!
# Geometric fibres of the Legendre j-map

The degree-six relation has six simple roots away from `j = 0, 1728`.
At the exceptional invariants, the quadratic and cubic factors give two and
three geometric points respectively.
-/

open TauCeti WeierstrassCurve Polynomial

namespace IgusaPrincipalMass

noncomputable section

variable {K : Type*} [Field K]

private def legendreB (K : Type*) [Field K] : K[X] := X * (X - 1)

/-- The polynomial relation of a Legendre parameter with its prescribed j-invariant. -/
def legendreFibrePolynomial (j : K) : K[X] :=
  C 256 * (legendreB K + 1) ^ 3 - C j * (legendreB K) ^ 2

/-- The parameter set of the geometric Legendre j-fibre. -/
abbrev LegendreFibre (j : K) := {l : K // (legendreFibrePolynomial j).eval l = 0}

theorem legendreFibrePolynomial_eval (j l : K) :
    (legendreFibrePolynomial j).eval l =
      256 * (l * (l - 1) + 1) ^ 3 - j * (l * (l - 1)) ^ 2 := by
  simp [legendreFibrePolynomial, legendreB]

private theorem two_pow_eight_ne_zero (h₂ : (2 : K) ≠ 0) : (256 : K) ≠ 0 := by
  rw [show (256 : K) = 2 ^ 8 by ring]
  exact pow_ne_zero _ h₂

private theorem two_pow_six_ne_zero (h₂ : (2 : K) ≠ 0) : (64 : K) ≠ 0 := by
  rw [show (64 : K) = 2 ^ 6 by ring]
  exact pow_ne_zero _ h₂

theorem legendreFibre_ne_zero_one (h₂ : (2 : K) ≠ 0) {j : K} (l : LegendreFibre j) :
    l.val ≠ 0 ∧ l.val ≠ 1 := by
  constructor <;> intro h
  · have hl := l.property
    rw [legendreFibrePolynomial_eval, h] at hl
    simp at hl
    exact two_pow_eight_ne_zero h₂ hl
  · have hl := l.property
    rw [legendreFibrePolynomial_eval, h] at hl
    simp at hl
    exact two_pow_eight_ne_zero h₂ hl

/-- A fibre root is an elliptic Legendre parameter with the prescribed `j`. -/
theorem legendre_j_eq_iff_eval_zero (l j : K) [(legendre l).IsElliptic] (h₂ : (2 : K) ≠ 0) :
    (legendre l).j = j ↔ (legendreFibrePolynomial j).eval l = 0 := by
  have hl := (isElliptic_legendre_iff_ne_zero l h₂).mp ‹_›
  have hden : l ^ 2 * (1 - l) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hl.1) (pow_ne_zero _ (sub_ne_zero.mpr hl.2.symm))
  have hA : l ^ 2 - l + 1 = l * (l - 1) + 1 := by ring
  have hB : l ^ 2 * (1 - l) ^ 2 = (l * (l - 1)) ^ 2 := by ring
  rw [legendre_j, div_eq_iff hden, hA, hB, legendreFibrePolynomial_eval, sub_eq_zero]

private theorem legendreFibrePolynomial_1728 :
    legendreFibrePolynomial (1728 : K) = C 64 * ((X + 1) * (X - 2) * (C 2 * X - 1)) ^ 2 := by
  simp only [legendreFibrePolynomial, legendreB, map_ofNat]
  ring

private theorem eq_inv_two_iff (h₂ : (2 : K) ≠ 0) (l : K) :
    l = (2 : K)⁻¹ ↔ 2 * l = 1 := by
  rw [← one_div, eq_div_iff h₂, mul_comm l]

private theorem legendreFibrePolynomial_eval_1728_ne_zero_iff (h₂ : (2 : K) ≠ 0) (l : K) :
    (legendreFibrePolynomial (1728 : K)).eval l = 0 ↔
      l = -1 ∨ l = 2 ∨ l = (2 : K)⁻¹ := by
  rw [legendreFibrePolynomial_1728]
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one, eval_sub, eval_ofNat,
    mul_eq_zero, two_pow_six_ne_zero h₂, false_or, pow_eq_zero_iff two_ne_zero, add_eq_zero_iff_eq_neg,
    sub_eq_zero, or_assoc]
  rw [eq_inv_two_iff h₂ l]

variable [IsAlgClosed K]

theorem card_legendreFibre_zero (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) :
    Nat.card (LegendreFibre (0 : K)) = 2 := by
  let f : K[X] := legendreB K + 1
  let e : LegendreFibre (0 : K) ≃ {l : K // f.eval l = 0} :=
    Equiv.subtypeEquivRight fun l ↦ by
      simp only [legendreFibrePolynomial, map_zero, zero_mul, sub_zero, eval_mul, eval_C, f,
        eval_pow, mul_eq_zero, two_pow_eight_ne_zero h₂, false_or,
        pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)]
  have hs : f.Separable := separable_of_eval_derivative_ne_zero f fun l hl hd ↦ by
    have hl' : l * (l - 1) + 1 = 0 := by simpa [f, legendreB] using hl
    have hd' : 2 * l - 1 = 0 := by
      convert hd using 1
      simp [f, legendreB, derivative_mul]
      ring
    have hh : (2 * l - 1) ^ 2 = -(3 : K) := by linear_combination 4 * hl'
    rw [hd', zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
    exact h₃ (neg_eq_zero.mp hh.symm)
  rw [Nat.card_congr e, card_evalRoots_of_separable f hs]
  simp only [f, legendreB]
  compute_degree!

private def branch1728 (K : Type*) [Field K] : Fin 3 → K := ![-1, 2, (2 : K)⁻¹]

omit [IsAlgClosed K] in
theorem card_legendreFibre_1728 (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) :
    Nat.card (LegendreFibre (1728 : K)) = 3 := by
  have h12 : (-1 : K) ≠ 2 := fun h ↦ h₃ (by linear_combination -h)
  have h13 : (-1 : K) ≠ (2 : K)⁻¹ := by
    intro h
    have hh := (eq_inv_two_iff h₂ _).mp h
    exact h₃ (by linear_combination -hh)
  have h23 : (2 : K) ≠ (2 : K)⁻¹ := by
    intro h
    have hh := (eq_inv_two_iff h₂ _).mp h
    exact h₃ (by linear_combination hh)
  let e : Fin 3 → LegendreFibre (1728 : K) := fun i ↦
    ⟨branch1728 K i, (legendreFibrePolynomial_eval_1728_ne_zero_iff h₂ _).mpr (by
      fin_cases i <;> simp [branch1728])⟩
  have hi : Function.Injective e := by
    intro i j h
    have hh := congrArg Subtype.val h
    change branch1728 K i = branch1728 K j at hh
    fin_cases i <;> fin_cases j <;>
      simp_all [branch1728, Ne.symm h12, Ne.symm h13, Ne.symm h23]
  have hs : Function.Surjective e := by
    intro l
    rcases (legendreFibrePolynomial_eval_1728_ne_zero_iff h₂ _).mp l.property with h | h | h
    · exact ⟨0, Subtype.ext h.symm⟩
    · exact ⟨1, Subtype.ext h.symm⟩
    · exact ⟨2, Subtype.ext h.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective e ⟨hi, hs⟩)).symm.trans (Nat.card_fin 3)

omit [IsAlgClosed K] in
theorem natDegree_legendreFibrePolynomial (h₂ : (2 : K) ≠ 0) (j : K) :
    (legendreFibrePolynomial j).natDegree = 6 := by
  simp only [legendreFibrePolynomial, legendreB]
  have h256 := two_pow_eight_ne_zero h₂
  compute_degree!

/-- Over an algebraically closed field of characteristic different from two,
every elliptic curve admits a nonsingular Legendre model. -/
theorem exists_legendre_model_of_isElliptic (h₂ : (2 : K) ≠ 0)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ (l : K) (U : VariableChange K), l ≠ 0 ∧ l ≠ 1 ∧ U • legendre l = W := by
  have hd : (legendreFibrePolynomial W.j).degree ≠ 0 := by
    intro h
    have hz := natDegree_eq_of_degree_eq_some (n := 0) h
    rw [natDegree_legendreFibrePolynomial h₂] at hz
    omega
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root (legendreFibrePolynomial W.j) hd
  let a : LegendreFibre W.j := ⟨l, hl⟩
  have hne := legendreFibre_ne_zero_one h₂ a
  have he : (legendre l).IsElliptic := (isElliptic_legendre_iff_ne_zero l h₂).mpr hne
  have hJ : (legendre l).j = W.j := (legendre_j_eq_iff_eval_zero l W.j h₂).mpr hl
  obtain ⟨U, hU⟩ := (legendre l).exists_variableChange_of_j_eq W hJ
  exact ⟨l, U, hne.1, hne.2, hU⟩

theorem card_legendreFibre_other (h₂ : (2 : K) ≠ 0) {j : K} (hj₀ : j ≠ 0) (hj₁ : j ≠ 1728) :
    Nat.card (LegendreFibre j) = 6 := by
  let f := legendreFibrePolynomial j
  have hs : f.Separable := separable_of_eval_derivative_ne_zero f fun l hl hd ↦ by
    let a : LegendreFibre j := ⟨l, hl⟩
    obtain ⟨hl₀, hl₁⟩ := legendreFibre_ne_zero_one h₂ a
    let b := l * (l - 1)
    have hb : b ≠ 0 := mul_ne_zero hl₀ (sub_ne_zero.mpr hl₁)
    have hroot : 256 * (b + 1) ^ 3 - j * b ^ 2 = 0 :=
      (legendreFibrePolynomial_eval j l).symm.trans hl
    have hdr : f.derivative.eval l = (2 * l - 1) *
        (256 * 3 * (b + 1) ^ 2 - 2 * j * b) := by
      simp [f, legendreFibrePolynomial, legendreB, derivative_mul, derivative_pow, b]
      ring
    change f.derivative.eval l = 0 at hd
    have hcrit : (2 * l - 1) * (256 * (b + 1) ^ 2 * (b - 2)) = 0 := by
      have hh := hdr.symm.trans hd
      linear_combination b * hh - 2 * (2 * l - 1) * hroot
    have hSame : (legendreFibrePolynomial (1728 : K)).eval l = 0 → False := by
      intro h
      have h' : (1728 : K) * b ^ 2 = 256 * (b + 1) ^ 3 :=
        (sub_eq_zero.mp ((legendreFibrePolynomial_eval 1728 l).symm.trans h)).symm
      have h'' : j * b ^ 2 = 256 * (b + 1) ^ 3 := (sub_eq_zero.mp hroot).symm
      exact hj₁ (mul_right_cancel₀ (pow_ne_zero _ hb) (h''.trans h'.symm))
    rcases mul_eq_zero.mp hcrit with h | h
    · apply hSame
      simp only [legendreFibrePolynomial_1728, eval_mul, eval_C, eval_pow, eval_add,
        eval_X, eval_one, eval_sub, eval_ofNat, h, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    · rcases mul_eq_zero.mp h with h | h
      · have hb' : b + 1 = 0 := by
          exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
            ((mul_eq_zero.mp h).resolve_left (two_pow_eight_ne_zero h₂))
        have hjb : j * b ^ 2 = 0 := by
          simpa [hb'] using ((sub_eq_zero.mp hroot).symm)
        exact hj₀ ((mul_eq_zero.mp hjb).resolve_right (pow_ne_zero _ hb))
      · apply hSame
        have hlc : (l + 1) * (l - 2) = 0 := by
          change l * (l - 1) - 2 = 0 at h
          linear_combination h
        simp only [legendreFibrePolynomial_1728, eval_mul, eval_C, eval_pow, eval_add,
          eval_X, eval_one, eval_sub, eval_ofNat, hlc, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0),
          mul_zero]

  rw [card_evalRoots_of_separable f hs]
  exact natDegree_legendreFibrePolynomial h₂ j

#print axioms card_legendreFibre_zero
#print axioms card_legendreFibre_1728
#print axioms card_legendreFibre_other

end

end IgusaPrincipalMass
