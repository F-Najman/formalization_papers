import DensityMordellLangPrimitiveSimpleRootProjection
import DensityMordellLangImplicitSpecialization
import DensityMordellLangEtaleJetArithmetic

/-! # Implicit equations on the selected integral component -/

namespace GonalityDensity

open MvPolynomial

/-- A generic simple-root equation in the selected component extends to an
actual annihilating relation, and its derivative is nonzero as an element of
the component's affine coordinate ring. -/
theorem selectedChart_relation_of_generic_simple_root
    {k A L : Type*} [Field k] {n : ℕ}
    [CommRing A] [Algebra k A] [Algebra (MvPolynomial (Fin n) k) A]
    [IsScalarTower k (MvPolynomial (Fin n) k) A]
    [Field L] [Algebra k L] [Algebra (MvPolynomial (Fin n) k) L]
    [Algebra (FractionRing (MvPolynomial (Fin n) k)) L]
    [IsScalarTower k (MvPolynomial (Fin n) k) L]
    [IsScalarTower (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) L]
    (e : A →ₐ[MvPolynomial (Fin n) k] L) (he : Function.Injective e)
    (y : A) (F : MvPolynomial (Fin (n+1)) k)
    (hF : Polynomial.aeval (e y)
      (normVariableMap (K := FractionRing (MvPolynomial (Fin n) k)) F) = 0)
    (hR : Polynomial.aeval (e y)
      (normVariableMap (K := FractionRing (MvPolynomial (Fin n) k)) F).derivative ≠ 0) :
    let Q := MvPolynomial.rename (_root_.finSuccEquiv n) F
    let x := fun v : Option (Fin n) => v.elim y (etaleCoordinate (k := k))
    MvPolynomial.aeval x Q = 0 ∧ MvPolynomial.aeval x (pderiv none Q) ≠ 0 := by
  intro Q x
  let R := MvPolynomial (Fin n) k
  let K := FractionRing R
  let t (j : Fin n) : L := algebraMap R L (X j)
  have ht : MvPolynomial.aeval (R := k) t = IsScalarTower.toAlgHom k R L := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [MvPolynomial.aeval_X]
    rfl
  have heval (P : MvPolynomial (Option (Fin n)) k) :
      e (MvPolynomial.aeval x P) =
        (MvPolynomial.optionEquivLeft k (Fin n) P).eval₂ (algebraMap R L) (e y) := by
    have hex : (e.restrictScalars k).comp (MvPolynomial.aeval x) =
        MvPolynomial.aeval (fun v : Option (Fin n) => v.elim (e y) t) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      cases i with
      | none => rfl
      | some j => exact e.commutes (X j)
    calc
      _ = MvPolynomial.aeval (fun v : Option (Fin n) => v.elim (e y) t) P :=
        AlgHom.congr_fun hex P
      _ = _ := by rw [optionEquivLeft_aeval, ht]; rfl
  have hQ : MvPolynomial.optionEquivLeft k (Fin n) Q = MvPolynomial.finSuccEquiv k n F := rfl
  have hEval (P : Polynomial R) :
      Polynomial.aeval (e y) (P.map (algebraMap R K)) =
        P.eval₂ (algebraMap R L) (e y) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq]
  constructor
  · apply he
    rw [map_zero, heval, hQ, ← hEval]
    exact hF
  · intro hn
    rw [normVariableMap, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.derivative_map, hEval] at hR
    apply hR
    change Polynomial.eval₂ (algebraMap R L) (e y) (MvPolynomial.finSuccEquiv k n F).derivative = 0
    rw [← hQ, ← optionEquivLeft_pderiv_none, ← heval, hn, map_zero]

theorem logHeight₁_coeff_div_le_projective {k σ : Type*}
    [Field k] [NumberField k] (Q : MvPolynomial σ k) (p : σ →₀ ℕ)
    (hp : Q.coeff p ≠ 0) (t : σ →₀ ℕ) :
    Height.logHeight₁ (Q.coeff t / Q.coeff p) ≤ Q.logHeight := by
  by_cases ht : Q.coeff t = 0
  · rw [ht, zero_div, Height.logHeight₁_zero]
    exact MvPolynomial.logHeight_nonneg _
  rw [Height.logHeight₁_div_eq_logHeight _ _, MvPolynomial.logHeight_eq_log_mulHeight,
    MvPolynomial.mulHeight_eq_support, ← Height.logHeight_eq_log_mulHeight]
  let f : Fin 2 → Q.support :=
    ![⟨t,MvPolynomial.mem_support_iff.mpr ht⟩,⟨p,MvPolynomial.mem_support_iff.mpr hp⟩]
  have hf : (fun u : Q.support ↦ Q.coeff u.val) ∘ f = ![Q.coeff t, Q.coeff p] := by
    funext j
    fin_cases j <;> rfl
  rw [← hf]
  exact Height.logHeight_comp_le _ _

/-- Bounded whole-scheme generic annihilators become bounded normalized
implicit equations on the selected integral component. The component is
specified by its embedding into its selected generic residue field. -/
theorem exists_selectedChart_normalized_implicit_equation
    {k A L : Type*} [Field k] [NumberField k] {n : ℕ}
    [CommRing A] [Algebra k A] [Algebra (MvPolynomial (Fin n) k) A]
    [IsScalarTower k (MvPolynomial (Fin n) k) A]
    [Field L] [Algebra k L] [Algebra (MvPolynomial (Fin n) k) L]
    [Algebra (FractionRing (MvPolynomial (Fin n) k)) L]
    [IsScalarTower k (MvPolynomial (Fin n) k) L]
    [IsScalarTower (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) L]
    (e : A →ₐ[MvPolynomial (Fin n) k] L) (he : Function.Injective e)
    (y : A)
    (hy : IsIntegral (FractionRing (MvPolynomial (Fin n) k)) (e y))
    (W : MvPolynomial (Fin (n+1)) k) (hW : W ≠ 0)
    (hVan : Polynomial.aeval (e y)
      (normVariableMap (K := FractionRing (MvPolynomial (Fin n) k)) W) = 0) :
    ∃ P : MvPolynomial (Option (Fin n)) k,
      P.totalDegree ≤ W.totalDegree ∧
      (∀ m, Height.logHeight₁ (P.coeff m) ≤ W.logHeight +
        Module.finrank ℚ k * (2 * ∑ j, W.degreeOf j : ℕ) * Real.log 2) ∧
      let x := fun v : Option (Fin n) => v.elim y (etaleCoordinate (k := k))
      MvPolynomial.aeval x P = 0 ∧ MvPolynomial.aeval x (pderiv none P) ≠ 0 := by
  classical
  obtain ⟨F, _, hdiv, hF, hR, _, hHeight⟩ :=
    exists_primitive_simple_root_factor_of_annihilating W hW L (e y) hy hVan
  let Q := MvPolynomial.rename (_root_.finSuccEquiv n) F
  have hQ : Q ≠ 0 := by
    intro hz
    have hzF : F = 0 := (MvPolynomial.rename_injective _ (_root_.finSuccEquiv n).injective)
      (by simpa using hz)
    exact hR (by simp [hzF])
  obtain ⟨p, hp⟩ := MvPolynomial.support_nonempty.mpr hQ
  have hp₀ := MvPolynomial.mem_support_iff.mp hp
  let P := MvPolynomial.C (Q.coeff p)⁻¹ * Q
  obtain ⟨hQ0, hQR⟩ := selectedChart_relation_of_generic_simple_root e he y F hF hR
  let x := fun v : Option (Fin n) => v.elim y (etaleCoordinate (k := k))
  change MvPolynomial.aeval x Q = 0 at hQ0
  change MvPolynomial.aeval x (pderiv none Q) ≠ 0 at hQR
  refine ⟨P, ?_, ?_, ?_⟩
  · exact (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (totalDegree_le_of_dvd_of_isDomain hdiv hW))
  · intro m
    change Height.logHeight₁ ((C (Q.coeff p)⁻¹ * Q).coeff m) ≤ _
    rw [coeff_C_mul, mul_comm, ← div_eq_mul_inv]
    exact (logHeight₁_coeff_div_le_projective Q p hp₀ m).trans
      ((MvPolynomial.logHeight_rename F (_root_.finSuccEquiv n).injective).le.trans hHeight)
  · change MvPolynomial.aeval x P = 0 ∧ MvPolynomial.aeval x (pderiv none P) ≠ 0
    constructor
    · simp [P, hQ0]
    · change MvPolynomial.aeval x (pderiv none (C (Q.coeff p)⁻¹ * Q)) ≠ 0
      rw [pderiv_C_mul, map_mul, MvPolynomial.aeval_C]
      exact fun h => hQR (((isUnit_iff_ne_zero.mpr (inv_ne_zero hp₀)).map
        (algebraMap k A)).mul_right_eq_zero.mp h)

#print axioms selectedChart_relation_of_generic_simple_root
#print axioms exists_selectedChart_normalized_implicit_equation

end GonalityDensity
