import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Derivative

/-! # A specialized simple root is a nonzero partial derivative -/

namespace GonalityDensity

open MvPolynomial

/-- Under the usual equivalence with a univariate polynomial in the selected
coordinate, its partial derivative is the ordinary derivative. -/
theorem optionEquivLeft_pderiv_none {k σ : Type*} [CommRing k]
    (Q : MvPolynomial (Option σ) k) :
    MvPolynomial.optionEquivLeft k σ (pderiv none Q) =
      (MvPolynomial.optionEquivLeft k σ Q).derivative := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add P Q hP hQ =>
    simp [map_add, hP, hQ]
  | mul_X P i hP =>
    cases i <;>
      simp [hP, optionEquivLeft_X_none, optionEquivLeft_X_some,
        Polynomial.derivative_mul] <;> ring

/-- The nonzero derivative of a specialized univariate equation gives
exactly the nonzero partial derivative needed by the multivariate jet bound. -/
theorem implicit_eq_of_univariate_simple_root {k σ : Type*} [Field k]
    (Q : MvPolynomial (Option σ) k) (t : σ → k) (z : k)
    (hzero : ((MvPolynomial.optionEquivLeft k σ Q).map (MvPolynomial.eval t)).eval z = 0)
    (hroot : ((MvPolynomial.optionEquivLeft k σ Q).map (MvPolynomial.eval t)).derivative.eval z ≠ 0) :
    MvPolynomial.eval (fun v : Option σ => v.elim z t) Q = 0 ∧
      MvPolynomial.eval (fun v : Option σ => v.elim z t) (pderiv none Q) ≠ 0 := by
  constructor
  · rw [MvPolynomial.optionEquivLeft_elim_eval]
    exact hzero
  · rw [MvPolynomial.optionEquivLeft_elim_eval, optionEquivLeft_pderiv_none,
      ← Polynomial.derivative_map]
    exact hroot

/-- The selected variable can be evaluated after mapping the projection
parameters to any coefficient algebra, including the actual étale jet ring. -/
theorem optionEquivLeft_aeval {k A σ : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (Q : MvPolynomial (Option σ) k) (t : σ → A) (z : A) :
    MvPolynomial.aeval (fun v : Option σ => v.elim z t) Q =
      (MvPolynomial.optionEquivLeft k σ Q).eval₂ (MvPolynomial.aeval t).toRingHom z := by
  let e := MvPolynomial.optionEquivLeft k σ
  let f : MvPolynomial (Option σ) k →ₐ[k] A :=
    { __ := (Polynomial.eval₂RingHom (MvPolynomial.aeval t).toRingHom z).comp e.toRingHom
      commutes' := fun a => by
        change ((e (MvPolynomial.C a)).eval₂ (MvPolynomial.aeval t).toRingHom z) = _
        simp [e, optionEquivLeft_C] }
  have hf : MvPolynomial.aeval (fun v : Option σ => v.elim z t) = f := by
    apply MvPolynomial.algHom_ext
    intro i
    change MvPolynomial.aeval (fun v : Option σ => v.elim z t) (X i) =
      (e (X i)).eval₂ (MvPolynomial.aeval t).toRingHom z
    cases i <;> simp [e, optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact AlgHom.congr_fun hf Q

#print axioms implicit_eq_of_univariate_simple_root
#print axioms optionEquivLeft_aeval

end GonalityDensity
