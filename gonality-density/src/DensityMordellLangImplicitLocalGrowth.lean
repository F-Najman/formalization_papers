import DensityMordellLangCoordinateGrowth
import DensityMordellLangImplicitArchimedean
import DensityMordellLangImplicitTaylorBound

/-!
# Implicit derivative estimates without a unit-coordinate assumption

One power of the coordinate radius enters for each degree of the
defining polynomial in the local derivative estimate.
-/

open MvPolynomial

namespace GonalityDensity

noncomputable section

variable {k σ A F : Type*} [Field k] [CommRing A] [Algebra k A] [Field F] [Algebra k F] [DecidableEq σ]

/-- Absolute-value growth of specialized implicit derivatives at an
arbitrary coordinate radius M. -/
theorem abv_implicitDerivative_specialization_le_of_coordinateBound
    (v : AbsoluteValue F ℝ) (φ : A →ₐ[k] F)
    (D : σ → Derivation k A A) (x : σ → A) (y : A)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (M : ℝ) (hM : 1 ≤ M) (hx : ∀ i, v (φ (x i)) ≤ M) (hy : v (φ y) ≤ M)
    (P : MvPolynomial (Option σ) k) (hP : aeval (fun j => j.elim y x) P = 0)
    (hR : φ (aeval (fun j => j.elim y x) (pderiv none P)) ≠ 0)
    (i₀ : σ) (w : List σ) :
    let r := v (φ (aeval (fun j => j.elim y x) (pderiv none P)))
    let L := polynomialLength (pullbackAbsoluteValue v (algebraMap k F)) P
    let d : ℝ := P.totalDegree
    v (φ (w.foldr (fun i z => D i z) (D i₀ y))) ≤
      d * (8 * d ^ 3) ^ w.length * (w.length.factorial : ℝ) *
        (L * M ^ P.totalDegree / r) ^ (2 * w.length + 1) := by
  let e := 2 * w.length + 1
  let z := w.foldr (fun i t => D i t) (D i₀ y)
  let ev : MvPolynomial (Option σ) k →ₐ[k] A := aeval (fun j => j.elim y x)
  let r := v (φ (ev (pderiv none P)))
  let d : ℝ := P.totalDegree
  let L := polynomialLength (pullbackAbsoluteValue v (algebraMap k F)) P
  let Q := implicitDerivativeNumerator P i₀ w
  let B := d * (8 * d ^ 3) ^ w.length * (w.length.factorial : ℝ)
  have hPos : 0 < r := v.pos hR
  have hEq : (ev (pderiv none P)) ^ e * z = ev Q :=
    implicitDerivativeNumerator_evaluation D x y hD P hP i₀ w
  have hMap := congrArg φ hEq
  have hSpec : φ (ev Q) = eval₂ (algebraMap k F) (fun j : Option σ => j.elim (φ y) (φ ∘ x)) Q := by
    have hp : φ.comp ev = aeval (fun j : Option σ => j.elim (φ y) (φ ∘ x)) := by
      ext j
      cases j <;> simp [ev, Function.comp_def]
    exact DFunLike.congr_fun hp Q
  let l := polynomialLength (pullbackAbsoluteValue v (algebraMap k F)) Q
  have hE : v (φ (ev Q)) ≤ l * M ^ Q.totalDegree := by
    rw [hSpec]
    exact abv_eval₂_le_polynomialLength_mul_coordinate_pow v (algebraMap k F) Q _ M hM
      (fun j => j.casesOn hy hx)
  have hQ : Q.totalDegree ≤ e * P.totalDegree := totalDegree_implicitDerivativeNumerator_le P i₀ w
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hGrowth : v (φ (ev Q)) ≤ B * (L * M ^ P.totalDegree) ^ e := by
    refine hE.trans ?_
    calc
      _ ≤ (B * L ^ e) * M ^ (e * P.totalDegree) :=
        mul_le_mul (polynomialLength_implicitDerivativeNumerator_le _ P i₀ w)
          (pow_le_pow_right₀ hM hQ) (pow_nonneg hM₀ _) (by
            dsimp [B, d, L]
            have := polynomialLength_nonneg (pullbackAbsoluteValue v (algebraMap k F)) P
            positivity)
      _ = _ := by rw [mul_pow, mul_comm e P.totalDegree, pow_mul]; ring
  rw [← hMap, map_mul, map_pow, map_mul, map_pow] at hGrowth
  change r ^ e * v (φ z) ≤ B * (L * M ^ P.totalDegree) ^ e at hGrowth
  change v (φ z) ≤ B * (L * M ^ P.totalDegree / r) ^ e
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hPos _), mul_comm]
  exact hGrowth

omit [Field k] [CommRing A] [Algebra k A] [Algebra k F] [DecidableEq σ] in
/-- The finite-place Taylor estimate with an arbitrary common bound
on the coordinate absolute values. -/
theorem abv_coeff_implicitTaylor_of_coordinateBound_le
    (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v)
    (P : MvPolynomial (Option σ) F) (x : Option σ → F) (M : ℝ) (hM : 1 ≤ M)
    (hx : ∀ i, v (x i) ≤ M) (B : ℝ) (hB : ∀ m, v (P.coeff m) ≤ B)
    (hr : eval x (pderiv none P) ≠ 0) (f : MvPowerSeries σ F)
    (hZero : MvPowerSeries.coeff 0 f = 0)
    (hEq : aeval (fun j : Option σ => MvPowerSeries.C (x j) + j.elim f MvPowerSeries.X) P = 0)
    (d : σ →₀ ℕ) (hd : d ≠ 0) :
    v (MvPowerSeries.coeff d f) ≤ (B * M ^ P.totalDegree / v (eval x (pderiv none P))) ^
      (2 * d.degree - 1) := by
  classical
  let e : MvPolynomial (Option σ) F →ₐ[F] MvPowerSeries σ F :=
    aeval (fun j : Option σ => j.elim f MvPowerSeries.X)
  have hShift : e.comp (taylor x) =
      aeval (fun j : Option σ => MvPowerSeries.C (x j) + j.elim f MvPowerSeries.X) := by
    ext j
    simp [e, taylor_X, MvPowerSeries.algebraMap_apply, add_comm]
  have hQ : (taylor x P).coeff (Finsupp.single none 1) = eval x (pderiv none P) := by
    rw [coeff_taylor, show hasseDeriv (Finsupp.single none 1) P = pderiv none P from by
      simpa using factorial_smul_hasseDeriv_single (R := F) none 1 P]
  rw [← hQ]
  refine abv_coeff_implicitTaylor_le v hv (taylor x P) (B * M ^ P.totalDegree)
    (abv_coeff_taylor_le_coeffBound_mul_coordinate_pow v hv P x M B hM hx hB)
    (by rwa [hQ]) f hZero ?_ d hd
  change (e.comp (taylor x)) P = 0
  rw [hShift]
  exact hEq

end
end GonalityDensity

#print axioms GonalityDensity.abv_implicitDerivative_specialization_le_of_coordinateBound
#print axioms GonalityDensity.abv_coeff_implicitTaylor_of_coordinateBound_le
