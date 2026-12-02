import DensityMordellLangWeightedDerivativeIdeal
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # Separable equations for the vanishing coordinates of a transverse slice -/

open MvPolynomial

namespace GonalityDensity

private theorem exists_simplePolynomialRoot_of_algebraic {R F : Type*}
    [CommRing R] [IsDomain R] [CharZero R] [Field F] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F)) (x : F) (hx : IsAlgebraic R x) :
    ∃ P : Polynomial R, Polynomial.aeval x P = 0 ∧ Polynomial.aeval x P.derivative ≠ 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ P : Polynomial R,
      P.natDegree = n ∧ P ≠ 0 ∧ Polynomial.aeval x P = 0 := by
    obtain ⟨P, hP, hxP⟩ := hx
    exact ⟨P.natDegree, P, rfl, hP, hxP⟩
  obtain ⟨P, hdeg, hP, hxP⟩ := Nat.find_spec hex
  refine ⟨P, hxP, fun hP' ↦ ?_⟩
  have hd : P.natDegree ≠ 0 := by
    intro h
    have he := Polynomial.eq_C_of_natDegree_eq_zero h
    have hval : algebraMap R F (P.coeff 0) = 0 :=
      (Polynomial.aeval_C (x := x) _).symm.trans
        ((congrArg (fun q : Polynomial R ↦ Polynomial.aeval x q) he.symm).trans hxP)
    exact hP (he.trans (by rw [hinj (hval.trans (map_zero _).symm), map_zero]))
  exact (not_lt_of_ge (Nat.find_min' hex
    ⟨P.derivative, rfl, Polynomial.derivative_ne_zero.mpr hd, hP'⟩))
      (hdeg ▸ Polynomial.natDegree_derivative_lt hd)

variable {k F τ η : Type*} [Field k] [Field F] [Algebra k F]

private theorem partialFormalTaylor_sum_C (a : τ ⊕ η → F) (c : k) :
    partialFormalTaylor a (j := Sum.inl) Sum.inl_injective (C c) =
      MvPowerSeries.C (algebraMap k F c) := by
  simp [partialFormalTaylor]

private theorem partialFormalTaylor_sum_X_inl (a : τ ⊕ η → F) (i : τ) :
    partialFormalTaylor (k := k) a (j := Sum.inl) Sum.inl_injective (X (Sum.inl i)) =
      MvPowerSeries.C (a (Sum.inl i)) + MvPowerSeries.X i := by
  simp [partialFormalTaylor, MvPolynomial.taylor_X, MvPolynomial.killCompl, add_comm]

private theorem partialFormalTaylor_sum_X_inr (a : τ ⊕ η → F) (j : η) :
    partialFormalTaylor (k := k) a (j := Sum.inl) Sum.inl_injective (X (Sum.inr j)) =
      MvPowerSeries.C (a (Sum.inr j)) := by
  simp [partialFormalTaylor, MvPolynomial.taylor_X, MvPolynomial.killCompl]

theorem constantCoeff_partialFormalTaylor {σ : Type*}
    (a : σ → F) {j : τ → σ} (hj : Function.Injective j) (p : MvPolynomial σ k) :
    MvPowerSeries.constantCoeff (partialFormalTaylor a hj p) = MvPolynomial.aeval a p := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_partialFormalTaylor]
  simp

/-- An algebraic coordinate over the constant coordinates contributes its formal
variable to the extension of the evaluation prime. -/
theorem exists_partialFormalTaylor_eq_X_mul_unit [CharZero F] (a : τ ⊕ η → F) (i : τ)
    (hi : IsAlgebraic (Algebra.adjoin k (Set.range (a ∘ (Sum.inr : η → τ ⊕ η)))) (a (Sum.inl i))) :
    ∃ p : MvPolynomial (τ ⊕ η) k, MvPolynomial.aeval a p = 0 ∧
      ∃ u : MvPowerSeries τ F, IsUnit u ∧
        partialFormalTaylor a (j := Sum.inl) Sum.inl_injective p = MvPowerSeries.X i * u := by
  let f : MvPolynomial η k →ₐ[k] F := MvPolynomial.aeval (a ∘ Sum.inr)
  let R := f.range
  let x := a (Sum.inl i)
  have hx : IsAlgebraic R x := by
    change IsAlgebraic f.range x
    rw [show f.range = _ from MvPolynomial.aeval_range (a ∘ Sum.inr)]
    exact hi
  obtain ⟨Q, hQ, hQ'⟩ := exists_simplePolynomialRoot_of_algebraic
    (R := R) (F := F) Subtype.val_injective x hx
  obtain ⟨P, hP⟩ := Polynomial.map_surjective f.rangeRestrict.toRingHom f.rangeRestrict_surjective Q
  let g : MvPolynomial η k →+* MvPolynomial (τ ⊕ η) k :=
    (MvPolynomial.rename Sum.inr).toRingHom
  let p := P.eval₂ g (MvPolynomial.X (Sum.inl i))
  let φ := partialFormalTaylor (k := k) a (j := Sum.inl) Sum.inl_injective
  let C' : F →+* MvPowerSeries τ F := MvPowerSeries.C
  have hcomp : φ.comp g = C'.comp f.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change φ (MvPolynomial.rename Sum.inr (MvPolynomial.C c)) = C' (f (MvPolynomial.C c))
      rw [MvPolynomial.rename_C, partialFormalTaylor_sum_C]
      simp [f, C']
    · intro j
      change φ (MvPolynomial.rename Sum.inr (MvPolynomial.X j)) = C' (f (MvPolynomial.X j))
      rw [MvPolynomial.rename_X, partialFormalTaylor_sum_X_inr]
      simp [f, C']
  let QF := Q.map (algebraMap R F)
  have hQF : QF.eval x = 0 := by
    rw [Polynomial.eval_map]
    exact hQ
  have hQF' : QF.derivative.eval x ≠ 0 := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    exact hQ'
  obtain ⟨U, hFac⟩ := Polynomial.dvd_iff_isRoot.mpr hQF
  have hU : U.eval x ≠ 0 := by
    simpa only [hFac, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, one_mul, add_zero] using hQF'
  let z := C' x + MvPowerSeries.X i
  let u := U.eval₂ C' z
  have hu : IsUnit u := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    rw [show MvPowerSeries.constantCoeff u = U.eval x by
      rw [show u = _ from rfl, Polynomial.hom_eval₂, MvPowerSeries.constantCoeff_comp_C,
        show MvPowerSeries.constantCoeff z = x by simp [z, C']]
      rfl]
    exact hU
  have hφ : φ p = MvPowerSeries.X i * u := by
    rw [show p = _ from rfl, Polynomial.hom_eval₂, hcomp,
      partialFormalTaylor_sum_X_inl]
    change P.eval₂ (C'.comp f.toRingHom) z = _
    have hq : Polynomial.map f.toRingHom P = QF := by
      change Polynomial.map f.toRingHom P = Polynomial.map (algebraMap R F) Q
      rw [← hP, Polynomial.map_map]
      rfl
    rw [← Polynomial.eval₂_map f.toRingHom C' z, hq, hFac, Polynomial.eval₂_mul,
      Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    simp only [z, add_sub_cancel_left, u]
  refine ⟨p, ?_, u, hu, hφ⟩
  rw [← constantCoeff_partialFormalTaylor a (j := Sum.inl) Sum.inl_injective p, hφ]
  simp

end GonalityDensity

#print axioms GonalityDensity.exists_partialFormalTaylor_eq_X_mul_unit
