import DensityMordellLangUniformHomogeneousSelectedTrace
import TauCeti.NumberTheory.Height.Affine

namespace GonalityDensity

open MvPolynomial Height

/-- A coefficient equal to one makes the joint affine height of the
coefficient tuple exactly the projective polynomial height. -/
theorem logHeightAff_polynomial_support_eq_of_coeff_one
    {k σ : Type*} [Field k] [NumberField k] (F : MvPolynomial σ k)
    (a : σ →₀ ℕ) (ha : F.coeff a = 1) :
    Height.logHeightAff (fun u : F.support ↦ F.coeff u.val) = F.logHeight := by
  let f (u : F.support) := F.coeff u.val
  let p : F.support := ⟨a, mem_support_iff.mpr (ha ▸ one_ne_zero)⟩
  have hF : F.logHeight = Height.logHeight f := by
    rw [MvPolynomial.logHeight_eq_log_mulHeight, MvPolynomial.mulHeight_eq_support,
      ← Height.logHeight_eq_log_mulHeight]
  rw [hF]
  refine le_antisymm ?_ (Height.logHeight_le_logHeightAff f)
  let g (u : Option F.support) : F.support := u.elim p id
  have hg : (fun o : Option F.support ↦ o.elim 1 f) = f ∘ g := by
    funext u
    cases u <;> simp [f,g,p,ha]
  rw [Height.logHeightAff_eq_log_mulHeightAff, Height.mulHeightAff_def,
    ← Height.logHeight_eq_log_mulHeight, hg]
  exact Height.logHeight_comp_le _ _

/-- Every nonzero polynomial has a scalar model whose coefficient tuple
has affine height equal to the original projective height. -/
theorem exists_scalar_normalized_polynomial_coefficients
    {k σ : Type*} [Field k] [NumberField k] (F : MvPolynomial σ k) (hF : F ≠ 0) :
    ∃ c : k, c ≠ 0 ∧
      let G := C c * F
      (∀ j, G.degreeOf j ≤ F.degreeOf j) ∧
      Height.logHeightAff (fun u : G.support ↦ G.coeff u.val) = F.logHeight := by
  obtain ⟨a,ha⟩ := MvPolynomial.support_nonempty.mpr hF
  have ha₀ : F.coeff a ≠ 0 := mem_support_iff.mp ha
  let c := (F.coeff a)⁻¹
  have hc : c ≠ 0 := inv_ne_zero ha₀
  refine ⟨c,hc,fun j ↦ degreeOf_C_mul_le _ _ _,?_⟩
  have hG : (C c * F).coeff a = 1 := by rw [coeff_C_mul, inv_mul_cancel₀ ha₀]
  rw [logHeightAff_polynomial_support_eq_of_coeff_one _ a hG, logHeight_C_mul F hc]

/-- Normalizing the multiplier at a nonzero coefficient preserves exactly
the trace rows that vanish. -/
theorem trace_test_scale_polynomial_iff
    {k A : Type*} [Field k] {r : ℕ}
    [CommRing A] [Algebra (FractionRing (MvPolynomial (Fin r) k)) A]
    (F : MvPolynomial (Fin (r+1)) k) (c : k) (hc : c ≠ 0) (t z u : A) :
    let K := FractionRing (MvPolynomial (Fin r) k)
    Algebra.trace K A (Polynomial.aeval t (normVariableMap (K := K) (C c * F)) * z * u) = 0 ↔
      Algebra.trace K A (Polynomial.aeval t (normVariableMap (K := K) F) * z * u) = 0 := by
  intro K
  let R := MvPolynomial (Fin r) k
  let q := algebraMap R K (C c)
  have hq : q ≠ 0 := by
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 (C_ne_zero.mpr hc)
  have hC : normVariableMap (K := K) (C c : MvPolynomial (Fin (r+1)) k) = Polynomial.C q := by
    unfold normVariableMap
    change Polynomial.map (algebraMap R K) (finSuccEquiv k r (C c)) = _
    rw [show finSuccEquiv k r (C c) = Polynomial.C (C c : R) by
      exact (finSuccEquiv k r).commutes c, Polynomial.map_C]
  rw [map_mul (normVariableMap (K := K)), hC, map_mul (Polynomial.aeval t), Polynomial.aeval_C, ← Algebra.smul_def,
    Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hq, fun h ↦ by rw [h,mul_zero]⟩

end GonalityDensity

#print axioms GonalityDensity.exists_scalar_normalized_polynomial_coefficients

#print axioms GonalityDensity.trace_test_scale_polynomial_iff
