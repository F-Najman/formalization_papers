import DensityMordellLangCanonicalHeight

/-! # Canonical heights from addition formulas on higher projective powers -/

open Height TauCeti

namespace GonalityDensity

noncomputable section

variable {K L G ι : Type*} [Field K] [AdmissibleAbsValues K]
variable [Field L] [Algebra K L] [IsAlgClosed L] [AddCommGroup G] [Fintype ι]

/-- The coordinate tuple of the (m)-fold tensor of a projective vector. The repeated
coordinates let us use one uniform index set and preserve the projective height formula. -/
def projectivePowerCoordinates (m : ℕ) (v : ι → K) (I : Fin m → ι) : K :=
  ∏ j, v (I j)

omit [Field L] [Algebra K L] [IsAlgClosed L] [AddCommGroup G] in
theorem logHeight_projectivePowerCoordinates (m : ℕ) {v : ι → K} (hv : v ≠ 0) :
    logHeight (projectivePowerCoordinates m v) = m * logHeight v := by
  unfold projectivePowerCoordinates
  rw [logHeight_fun_prod_eq (x := fun _ : Fin m ↦ v) (fun _ ↦ hv)]
  simp

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Homogeneous formulae for a positive projective power of ((x+y,x-y)) give a
canonical quadratic Northcott height. Higher degree allows the geometric construction
to use a power for which restrictions of homogeneous sections are surjective. -/
theorem exists_quadraticHeight_of_projectivePowerPairFormula
    [Northcott (mulHeight₁ (K := K))] (m : ℕ) (hm : 0 < m)
    (v : G → ι → K) (hv : ∀ x, v x ≠ 0)
    (hInjective : Function.Injective (fun x ↦ Projectivization.mk K (v x) (hv x)))
    (I : Ideal (MvPolynomial (ι × ι) K))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (ι × ι) K))
    (p : (Fin m → ι × ι) → MvPolynomial (ι × ι) K)
    (hp : ∀ j, (p j).IsHomogeneous (2 * m))
    (hNoBasepoint : ∀ a : ι × ι → L, a ∈ MvPolynomial.zeroLocus L I →
      (∀ j, MvPolynomial.aeval a (p j) = 0) → a = 0)
    (hInput : ∀ x y, segreCoordinates (v x) (v y) ∈ MvPolynomial.zeroLocus K I)
    (hFormula : ∀ x y, ∃ c : K, c ≠ 0 ∧
      (fun j ↦ MvPolynomial.eval (segreCoordinates (v x) (v y)) (p j)) =
        c • projectivePowerCoordinates m (segreCoordinates (v (x + y)) (v (x - y)))) :
    ∃ (Q : QuadraticMap ℤ G ℝ) (B : ℝ), Northcott Q ∧ (∀ x, 0 ≤ Q x) ∧
      ∀ x, |Q x - logHeight (v x)| ≤ B := by
  let f := fun x ↦ logHeight (v x)
  have hNorthcott : Northcott f := by
    constructor
    intro b
    have h := (Northcott.finite_le (h := Projectivization.logHeight (K := K) (ι := ι)) b).preimage
      hInjective.injOn
    simpa only [Set.preimage_ofPred_eq, Projectivization.logHeight_mk] using h
  obtain ⟨C, _, hBound⟩ := exists_abs_logHeight_eval_sub_le_on_zeroLocus I hI (2 * m) p hp hNoBasepoint
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hApprox : ∀ x y, |f (x + y) + f (x - y) - 2 * f x - 2 * f y| ≤ C / m := by
    intro x y
    obtain ⟨c, hc, hEq⟩ := hFormula x y
    have h := hBound _ (hInput x y)
    have hNonzero : segreCoordinates (v (x + y)) (v (x - y)) ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (hv (x + y))
      obtain ⟨j, hj⟩ := Function.ne_iff.mp (hv (x - y))
      exact Function.ne_iff.mpr ⟨(i, j), mul_ne_zero hi hj⟩
    rw [hEq, logHeight_smul_eq_logHeight _ hc, logHeight_projectivePowerCoordinates m hNonzero] at h
    have hSegre (a b : G) : logHeight (segreCoordinates (v a) (v b)) = f a + f b :=
      logHeight_fun_mul_eq (hv a) (hv b)
    rw [hSegre, hSegre, Nat.cast_mul, Nat.cast_ofNat] at h
    have he : (m : ℝ) * (f (x + y) + f (x - y)) -
        2 * (m : ℝ) * (f x + f y) =
        (m : ℝ) * (f (x + y) + f (x - y) - 2 * f x - 2 * f y) := by ring
    rw [he, abs_mul, abs_of_pos hmR, mul_comm] at h
    exact (le_div_iff₀ hmR).mpr h
  exact exists_quadraticHeight_of_approx_parallelogram f (fun _ ↦ by positivity) hApprox

#print axioms exists_quadraticHeight_of_projectivePowerPairFormula

end
end GonalityDensity
