import TauCeti.NumberTheory.Height.Arakelov.RelativeSiegel
import TauCeti.NumberTheory.Height.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.MultiHomogeneous

/-!
# Small multihomogeneous auxiliary polynomials

The relative Siegel estimate applied to a finite family of linear
coefficient relations, with a prescribed multihomogeneous support.
-/

open Matrix Module NumberField NumberField.InfinitePlace Height TauCeti

namespace GonalityDensity

noncomputable section

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

/-- The number-field term in the logarithmic relative Siegel bound. -/
def siegelNumberFieldTerm (K : Type*) [Field K] [NumberField K] : ℝ :=
  (nrComplexPlaces K : ℝ) * Real.log (2 / Real.pi) +
    Real.log |(discr K : ℝ)| / 2

/-- A nonzero integral kernel vector for a relative linear system, with
the bound on its unnormalized logarithmic projective height. -/
theorem exists_small_integral_kernelVector {m I : Type*} [Fintype m] [Fintype I]
    (A : Matrix m I F) (hRows : finrank K F * Fintype.card m < Fintype.card I) :
    ∃ x : I → 𝓞 K, x ≠ 0 ∧ A *ᵥ (fun i => algebraMap K F (x i)) = 0 ∧
      Height.logHeight (fun i => (x i : K)) ≤ siegelNumberFieldTerm K +
        (∑ i, arakelovLogHeight (A i)) /
          (Fintype.card I - finrank K F * Fintype.card m : ℕ) := by
  obtain ⟨x, hx, hAz, hBound⟩ :=
    Matrix.exists_ne_zero_mulVec_algebraMap_eq_zero_absHeight_le (K := K) A hRows
  let D : ℝ := finrank ℚ K
  let d : ℝ := (Fintype.card I - finrank K F * Fintype.card m : ℕ)
  have hD : 0 < D := by
    change 0 < (finrank ℚ K : ℝ)
    exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have hd : 0 < d := by
    change 0 < ((Fintype.card I - finrank K F * Fintype.card m : ℕ) : ℝ)
    exact_mod_cast Nat.sub_pos_of_lt hRows
  let a : ℝ := 2 / Real.pi
  let b : ℝ := |(discr K : ℝ)|
  let c : ℝ := ∏ i, arakelovMulHeight (A i)
  have ha : 0 < a := div_pos two_pos Real.pi_pos
  have hb : 0 < b := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hc : 0 < c := Finset.prod_pos fun i _ => arakelovMulHeight_pos (A i)
  have hLog := Real.log_le_log (absoluteProjectiveTupleHeight_pos _) hBound
  change Real.log (absoluteProjectiveTupleHeight (fun i => (x i : K))) ≤
    Real.log (a ^ ((nrComplexPlaces K : ℝ) / D) *
      b ^ (2 * D)⁻¹ * c ^ (D * d)⁻¹) at hLog
  rw [absoluteProjectiveTupleHeight_eq, Real.log_rpow (mulHeight_pos _),
    ← Height.logHeight_eq_log_mulHeight, Real.log_mul (mul_pos (Real.rpow_pos_of_pos ha _)
      (Real.rpow_pos_of_pos hb _)).ne' (Real.rpow_pos_of_pos hc _).ne',
    Real.log_mul (Real.rpow_pos_of_pos ha _).ne' (Real.rpow_pos_of_pos hb _).ne',
    Real.log_rpow ha, Real.log_rpow hb, Real.log_rpow hc] at hLog
  have h := mul_le_mul_of_nonneg_left hLog hD.le
  refine ⟨x, hx, hAz, ?_⟩
  have hcLog : Real.log c = ∑ i, arakelovLogHeight (A i) := by
    rw [show c = ∏ i, arakelovMulHeight (A i) from rfl,
      Real.log_prod fun i _ => (arakelovMulHeight_pos (A i)).ne']
    exact Finset.sum_congr rfl fun i _ => (arakelovLogHeight_eq_log_arakelovMulHeight (A i)).symm
  rw [hcLog] at h
  change D * (D⁻¹ * Height.logHeight (fun i => (x i : K))) ≤ _ at h
  rw [← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul] at h
  rw [siegelNumberFieldTerm]
  convert h using 1
  change (nrComplexPlaces K : ℝ) * Real.log a + Real.log b / 2 +
    (∑ i, arakelovLogHeight (A i)) / d =
      D * (((nrComplexPlaces K : ℝ) / D) * Real.log a +
      (2 * D)⁻¹ * Real.log b + (D * d)⁻¹ * (∑ i, arakelovLogHeight (A i)))
  field_simp [hD.ne', hd.ne']

open MvPolynomial in
/-- The logarithmic Siegel bound for a coefficient system on a prescribed monomial support. -/
theorem exists_small_polynomial_of_relative_system
    {σ m : Type*} [Fintype m]
    (S : Finset (σ →₀ ℕ))
    (A : Matrix m S F) (hRows : finrank K F * Fintype.card m < Fintype.card S) :
    ∃ P : MvPolynomial σ K, P ≠ 0 ∧ P.support ⊆ S ∧
      (∀ s : S, IsIntegral ℤ (P.coeff s.val)) ∧
      A *ᵥ (fun i : S => algebraMap K F (P.coeff i.val)) = 0 ∧
      P.logHeight ≤ siegelNumberFieldTerm K + (∑ i, arakelovLogHeight (A i)) /
        (Fintype.card S - finrank K F * Fintype.card m : ℕ) := by
  classical
  obtain ⟨x, hx, hAx, hHeight⟩ := exists_small_integral_kernelVector (K := K) A hRows
  let P : MvPolynomial σ K := ∑ s : S, monomial s.val (x s : K)
  have hCoeff (s : S) : P.coeff s.val = (x s : K) := by
    rw [show P = ∑ i : S, monomial i.val (x i : K) from rfl, coeff_sum]
    rw [Finset.sum_eq_single s]
    · simp
    · intro z _ hne
      have hne' : s.val ≠ z.val := fun h => hne (Subtype.ext h.symm)
      simp [coeff_monomial, Ne.symm hne']
    · simp
  have hSupport : P.support ⊆ S := by
    intro s hs
    by_contra h
    apply (mem_support_iff.mp hs)
    rw [show P = ∑ i : S, monomial i.val (x i : K) from rfl, coeff_sum]
    exact Finset.sum_eq_zero fun i _ => by
      have hne : i.val ≠ s := fun he => h (he ▸ i.property)
      simp [coeff_monomial, hne]
  have hNonzero : P ≠ 0 := by
    intro h
    apply hx
    funext i
    apply Subtype.ext
    change (x i : K) = 0
    exact (hCoeff i).symm.trans (by simp [h])
  refine ⟨P, hNonzero, hSupport, fun s => ?_, ?_, ?_⟩
  · rw [hCoeff]
    exact (x s).property
  · simpa only [hCoeff] using hAx
  · simpa only [logHeight_eq_coeff P S hSupport, hCoeff] using hHeight

open MvPolynomial in
/-- The logarithmic Siegel bound for a polynomial with prescribed
multihomogeneous monomials, satisfying a relative coefficient system. -/
theorem exists_small_multihomogeneous_of_relative_system
    {κ ν m : Type*} [DecidableEq κ] [Fintype ν] [Fintype m]
    (d : κ → ℕ) (S : Finset (κ × ν →₀ ℕ))
    (hS : ∀ p ∈ S, ∀ j, ∑ i, p (j, i) = d j)
    (A : Matrix m S F) (hRows : finrank K F * Fintype.card m < Fintype.card S) :
    ∃ P : MvPolynomial (κ × ν) K, P ≠ 0 ∧ P.support ⊆ S ∧ P.IsMultiHomogeneous d ∧
      (∀ s : S, IsIntegral ℤ (P.coeff s.val)) ∧
      A *ᵥ (fun i : S => algebraMap K F (P.coeff i.val)) = 0 ∧
      P.logHeight ≤ siegelNumberFieldTerm K + (∑ i, arakelovLogHeight (A i)) /
        (Fintype.card S - finrank K F * Fintype.card m : ℕ) := by
  obtain ⟨P, hP, hSupport, hInt, hZero, hHeight⟩ :=
    exists_small_polynomial_of_relative_system (K := K) S A hRows
  refine ⟨P, hP, hSupport, ?_, hInt, hZero, hHeight⟩
  rw [P.as_sum]
  exact IsMultiHomogeneous.sum _ _ (fun i hi => isMultiHomogeneous_monomial (hS i (hSupport hi)) _)

section Jets

open MvPolynomial

variable {κ ν m : Type*} [DecidableEq κ] [Fintype ν] [Fintype m]

/-- The coefficient matrix of a finite family of Hasse-jet equations. -/
def polynomialJetMatrix {σ : Type*}
    (S : Finset (σ →₀ ℕ)) (p : m → (σ → F))
    (j : m → (σ →₀ ℕ)) : Matrix m S F :=
  fun i s => eval (p i) (hasseDeriv (j i) (monomial s.val 1))

set_option backward.isDefEq.respectTransparency false in
omit [NumberField K] [NumberField F] [Fintype m] in
theorem eval_hasseDeriv_eq_mulVec_polynomialJetMatrix {σ : Type*}
    (S : Finset (σ →₀ ℕ)) (p : m → (σ → F))
    (j : m → (σ →₀ ℕ)) (P : MvPolynomial σ K)
    (hP : P.support ⊆ S) (i : m) :
    eval (p i) (hasseDeriv (j i) (P.map (algebraMap K F))) =
      (polynomialJetMatrix S p j *ᵥ
        (fun s : S => algebraMap K F (P.coeff s.val))) i := by
  classical
  have hSum : P = ∑ t : S, monomial t.val (P.coeff t.val) := by
    calc
      P = ∑ t ∈ P.support, monomial t (P.coeff t) := P.as_sum
      _ = ∑ t ∈ S, monomial t (P.coeff t) := by
        refine Finset.sum_subset hP fun t _ ht => ?_
        simp [(notMem_support_iff.mp ht)]
      _ = ∑ t : S, monomial t.val (P.coeff t.val) := by
        rw [← Finset.sum_attach]
        rfl
  conv_lhs => rw [hSum]
  simp only [map_sum, map_monomial, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro t _
  simp only [polynomialJetMatrix, hasseDeriv_monomial, eval_monomial, mul_one]
  ring

/-- The coefficient matrix for multihomogeneous Hasse-jet equations. -/
abbrev multihomogeneousJetMatrix
    (S : Finset (κ × ν →₀ ℕ)) (p : m → (κ × ν → F))
    (j : m → (κ × ν →₀ ℕ)) : Matrix m S F :=
  polynomialJetMatrix S p j

/-- A multihomogeneous auxiliary polynomial with actual prescribed
vanishing jets and the relative Siegel height bound. -/
theorem exists_small_multihomogeneous_with_vanishing_jets
    (d : κ → ℕ) (S : Finset (κ × ν →₀ ℕ))
    (hS : ∀ v ∈ S, ∀ l, ∑ i, v (l, i) = d l)
    (p : m → (κ × ν → F)) (j : m → (κ × ν →₀ ℕ))
    (hRows : finrank K F * Fintype.card m < Fintype.card S) :
    ∃ P : MvPolynomial (κ × ν) K, P ≠ 0 ∧ P.support ⊆ S ∧ P.IsMultiHomogeneous d ∧
      (∀ s : S, IsIntegral ℤ (P.coeff s.val)) ∧
      (∀ i, eval (p i) (hasseDeriv (j i) (P.map (algebraMap K F))) = 0) ∧
      P.logHeight ≤ siegelNumberFieldTerm K +
        (∑ i, arakelovLogHeight (multihomogeneousJetMatrix S p j i)) /
          (Fintype.card S - finrank K F * Fintype.card m : ℕ) := by
  obtain ⟨P, hP, hSupport, hHom, hInt, hZero, hBound⟩ :=
    exists_small_multihomogeneous_of_relative_system (K := K) d S hS
      (multihomogeneousJetMatrix S p j) hRows
  refine ⟨P, hP, hSupport, hHom, hInt, fun i => ?_, hBound⟩
  rw [eval_hasseDeriv_eq_mulVec_polynomialJetMatrix S p j P hSupport,
    ← show multihomogeneousJetMatrix S p j = polynomialJetMatrix S p j from rfl, hZero]
  rfl

end Jets

end
end GonalityDensity

#print axioms GonalityDensity.exists_small_integral_kernelVector
#print axioms GonalityDensity.exists_small_multihomogeneous_of_relative_system
#print axioms GonalityDensity.exists_small_multihomogeneous_with_vanishing_jets
