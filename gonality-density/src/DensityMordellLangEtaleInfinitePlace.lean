import DensityMordellLangEtaleTaylorDerivative
import DensityMordellLangFormalJetFactorial
import DensityMordellLangImplicitLocalGrowth

/-!
# Infinite-place bound for actual multivariate Taylor coefficients

Formal differentiation identifies a coefficient with a mixed
derivative divided by the coordinate factorials. The multinomial
bound controls the resulting change of constants.
-/

open MvPolynomial Finsupp

namespace GonalityDensity

noncomputable section

variable {k σ A F : Type*} [Field k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
variable [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A]
variable [Algebra.FormallyEtale (MvPolynomial σ k) A] [Fintype σ]

set_option backward.isDefEq.respectTransparency false in
/-- The estimate for every nonconstant Taylor coefficient on the
actual étale expansion at a residue point. -/
theorem abv_etaleFormalExpansion_coefficient_le_of_radius
    (φ : A →ₐ[k] F) (τ : A →ₐ[k] MvPowerSeries σ F)
    (hτ₀ : ∀ a, MvPowerSeries.constantCoeff (τ a) = φ a)
    (hτX : ∀ i : σ, τ (etaleCoordinate (k := k) i) =
      MvPowerSeries.C (φ (etaleCoordinate (k := k) i)) + MvPowerSeries.X i)
    (v : AbsoluteValue F ℝ) (hv : ∀ m : ℕ, v (m : F) = (m : ℝ))
    (M : ℝ) (hM : 1 ≤ M)
    (y : A) (P : MvPolynomial (Option σ) k)
    (hx : ∀ i : σ, v (φ (etaleCoordinate (k := k) i)) ≤ M) (hy : v (φ y) ≤ M)
    (hr : φ (aeval (fun j => j.elim y (etaleCoordinate (k := k))) (pderiv none P)) ≠ 0)
    (hP : aeval (fun j => j.elim y (etaleCoordinate (k := k))) P = 0)
    (d : σ →₀ ℕ) (hd : d ≠ 0) :
    let r := v (φ (aeval (fun j => j.elim y (etaleCoordinate (k := k))) (pderiv none P)))
    let L := polynomialLength (pullbackAbsoluteValue v (algebraMap k F)) P
    let D : ℝ := P.totalDegree
    v (MvPowerSeries.coeff d (τ y)) ≤ D * (8 * D ^ 3) ^ (d.degree - 1) *
      (L * M ^ P.totalDegree / r) ^ (2 * d.degree - 1) * (Fintype.card σ : ℝ) ^ d.degree := by
  classical
  obtain ⟨word, hWord⟩ := exists_derivativeMultiIndex_eq d
  have hWord₀ : word ≠ [] := by intro E; subst word; exact hd hWord.symm
  let w := word.dropLast
  let i := word.getLast hWord₀
  have hWord' : w ++ [i] = word := List.dropLast_append_getLast hWord₀
  have hDeg : d.degree = w.length + 1 := by
    rw [← hWord, degree_derivativeMultiIndex, ← hWord', List.length_append]
    rfl
  let δ : σ → Derivation k A A := etaleCoordinateDerivation (k := k) (A := A)
  let e (j : σ) := MvPowerSeries.pderiv (R := F) j
  have hComp (l : List σ) (a : A) :
      l.foldr (fun j z => e j z) (τ a) = τ (l.foldr (fun j z => δ j z) a) := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.foldr_cons, ih]
      exact etaleFormalExpansion_pderiv φ τ hτX j _
  let m := ∏ j : σ, (d j).factorial
  have hm : 0 < m := Finset.prod_pos fun j _ => Nat.factorial_pos (d j)
  have hFact : (w.length.factorial : ℝ) ≤ (m : ℝ) * (Fintype.card σ : ℝ) ^ d.degree := by
    exact_mod_cast (Nat.factorial_le (show w.length ≤ d.degree by omega)).trans
      (factorial_degree_le_prod_factorial_card_pow d)
  have hCoeff := constantCoeff_formalDerivativeWord (τ y) word
  change MvPowerSeries.constantCoeff (word.foldr (fun j z => e j z) (τ y)) = _ at hCoeff
  rw [hComp word y, hτ₀, hWord, ← hWord', List.foldr_append] at hCoeff
  simp only [List.foldr_cons, List.foldr_nil] at hCoeff
  have hAbs := congrArg v hCoeff
  rw [map_mul, hv m] at hAbs
  let r := v (φ (aeval (fun j => j.elim y (etaleCoordinate (k := k))) (pderiv none P)))
  let L := polynomialLength (pullbackAbsoluteValue v (algebraMap k F)) P
  let D : ℝ := P.totalDegree
  let C := D * (8 * D ^ 3) ^ w.length * (L * M ^ P.totalDegree / r) ^ (2 * w.length + 1)
  have hC : 0 ≤ C := by
    have hR := v.nonneg (φ (aeval (fun j => j.elim y (etaleCoordinate (k := k))) (pderiv none P)))
    have hL := polynomialLength_nonneg (pullbackAbsoluteValue v (algebraMap k F)) P
    dsimp only [C, D, L, r]
    positivity
  have hBound := abv_implicitDerivative_specialization_le_of_coordinateBound v φ δ
    (etaleCoordinate (k := k)) y (fun i j => etaleCoordinateDerivation_coordinate i j)
    M hM hx hy P hP hr i w
  have hBound' : v (MvPowerSeries.coeff d (τ y)) * (m : ℝ) ≤ C * (w.length.factorial : ℝ) := by
    rw [← hAbs]
    exact hBound.trans_eq (by unfold C; ring)
  have hAll := hBound'.trans (mul_le_mul_of_nonneg_left hFact hC)
  have hFinal : v (MvPowerSeries.coeff d (τ y)) ≤ C * (Fintype.card σ : ℝ) ^ d.degree := by
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    refine le_of_mul_le_mul_right ?_ hmR
    exact hAll.trans_eq (by ring)
  change v (MvPowerSeries.coeff d (τ y)) ≤ D * (8 * D ^ 3) ^ (d.degree - 1) *
    (L * M ^ P.totalDegree / r) ^ (2 * d.degree - 1) * (Fintype.card σ : ℝ) ^ d.degree
  rw [show d.degree - 1 = w.length by omega,
    show 2 * d.degree - 1 = 2 * w.length + 1 by omega]
  exact hFinal

set_option backward.isDefEq.respectTransparency false in
/-- The estimate for every nonconstant Taylor coefficient on the
actual étale expansion at a residue point. -/
theorem abv_etaleFormalExpansion_coefficient_le
    (φ : A →ₐ[k] F) (τ : A →ₐ[k] MvPowerSeries σ F)
    (hτ₀ : ∀ a, MvPowerSeries.constantCoeff (τ a) = φ a)
    (hτX : ∀ i : σ, τ (etaleCoordinate (k := k) i) =
      MvPowerSeries.C (φ (etaleCoordinate (k := k) i)) + MvPowerSeries.X i)
    (v : AbsoluteValue F ℝ) (hv : ∀ m : ℕ, v (m : F) = (m : ℝ))
    (y : A) (P : MvPolynomial (Option σ) k)
    (hx : ∀ i : σ, v (φ (etaleCoordinate (k := k) i)) ≤ 1) (hy : v (φ y) ≤ 1)
    (hr : φ (aeval (fun j => j.elim y (etaleCoordinate (k := k))) (pderiv none P)) ≠ 0)
    (hP : aeval (fun j => j.elim y (etaleCoordinate (k := k))) P = 0)
    (d : σ →₀ ℕ) (hd : d ≠ 0) :
    let r := v (φ (aeval (fun j => j.elim y (etaleCoordinate (k := k))) (pderiv none P)))
    let L := polynomialLength (pullbackAbsoluteValue v (algebraMap k F)) P
    let D : ℝ := P.totalDegree
    v (MvPowerSeries.coeff d (τ y)) ≤ D * (8 * D ^ 3) ^ (d.degree - 1) *
      (L / r) ^ (2 * d.degree - 1) * (Fintype.card σ : ℝ) ^ d.degree := by
  simpa only [one_pow, mul_one] using abv_etaleFormalExpansion_coefficient_le_of_radius
    φ τ hτ₀ hτX v hv 1 le_rfl y P hx hy hr hP d hd

end
end GonalityDensity

#print axioms GonalityDensity.abv_etaleFormalExpansion_coefficient_le
