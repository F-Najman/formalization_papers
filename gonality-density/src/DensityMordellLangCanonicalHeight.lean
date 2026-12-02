import DensityMordellLangProjectiveHeightCertificates
import TauCeti.NumberTheory.Height.Northcott
import TauCeti.NumberTheory.Height.TateLimit
import TauCeti.NumberTheory.Height.Class
import TauCeti.LinearAlgebra.QuadraticForm.OfParallelogram

/-!
# Canonical quadratic heights from projective addition formulas

The degree-two addition-subtraction formula on Segre coordinates gives a
bounded parallelogram defect. Tate's limit removes this defect exactly and
preserves Northcott finiteness.
-/

open Filter Topology
open Height TauCeti

namespace GonalityDensity

noncomputable section

private def doubling {G : Type*} [AddCommGroup G] (x : G) := 2 • x

private def parallelogramDefect {G : Type*} [AddCommGroup G]
    (h : G → ℝ) (x y : G) : ℝ := h (x + y) + h (x - y) - 2 * h x - 2 * h y

private theorem abs_doubling_sub_le_of_parallelogram {G : Type*} [AddCommGroup G]
    (h : G → ℝ) {C : ℝ} (hApprox : ∀ x y, |parallelogramDefect h x y| ≤ C)
    (x : G) : |h (doubling x) - 4 * h x| ≤ C + |h 0| := by
  have hEq : h (doubling x) - 4 * h x = parallelogramDefect h x x - h 0 := by
    rw [doubling, two_nsmul, parallelogramDefect, sub_self]
    ring
  rw [hEq]
  exact (abs_sub _ _).trans (add_le_add (hApprox x x) le_rfl)

private theorem parallelogramDefect_eq_zero_of_bounded_scaling {G : Type*} [AddCommGroup G]
    (f g : G → ℝ) {C M : ℝ} (hApprox : ∀ x y, |parallelogramDefect f x y| ≤ C)
    (hClose : ∀ x, |g x - f x| ≤ M) (hScale : ∀ x, g (doubling x) = 4 * g x)
    (x y : G) : parallelogramDefect g x y = 0 := by
  let d : G × G → ℝ := fun p => parallelogramDefect g p.1 p.2
  let φ : G × G → G × G := fun p => (doubling p.1, doubling p.2)
  have hdBound : ∀ p, |d p| ≤ C + 6 * M := by
    rintro ⟨x, y⟩
    have h₀ := abs_le.mp (hApprox x y)
    have h₁ := abs_le.mp (hClose (x + y))
    have h₂ := abs_le.mp (hClose (x - y))
    have h₃ := abs_le.mp (hClose x)
    have h₄ := abs_le.mp (hClose y)
    change |parallelogramDefect g x y| ≤ C + 6 * M
    unfold parallelogramDefect at h₀ ⊢
    exact abs_le.mpr ⟨by linarith only [h₀.1, h₁.1, h₂.1, h₃.2, h₄.2],
      by linarith only [h₀.2, h₁.2, h₂.2, h₃.1, h₄.1]⟩
  have hdScale : ∀ p, d (φ p) = 4 * d p := by
    rintro ⟨x, y⟩
    change parallelogramDefect g (doubling x) (doubling y) = 4 * parallelogramDefect g x y
    have hp : doubling x + doubling y = doubling (x + y) := (nsmul_add _ _ _).symm
    have hm : doubling x - doubling y = doubling (x - y) := (nsmul_sub _ _ _).symm
    rw [parallelogramDefect, hp, hm, hScale, hScale, hScale, hScale, parallelogramDefect]
    ring
  exact eq_zero_of_comp_eq_mul_of_abs_le (by norm_num : (1 : ℝ) < 4) hdScale hdBound (x, y)

/-- On any abelian group, a nonnegative Northcott height with bounded
parallelogram defect has a nonnegative canonical quadratic height at a
bounded distance, with the same Northcott property. -/
theorem exists_quadraticHeight_of_approx_parallelogram
    {G : Type*} [AddCommGroup G] (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) [Northcott f]
    {C : ℝ} (hApprox : ∀ x y, |f (x + y) + f (x - y) - 2 * f x - 2 * f y| ≤ C) :
    ∃ (Q : QuadraticMap ℤ G ℝ) (B : ℝ), Northcott Q ∧ (∀ x, 0 ≤ Q x) ∧
      ∀ x, |Q x - f x| ≤ B := by
  let g := tateLimit (doubling (G := G)) 4 f
  have hApprox' : ∀ x y, |parallelogramDefect f x y| ≤ C := hApprox
  have hFour : (1 : ℝ) < 4 := by norm_num
  have hDouble := abs_doubling_sub_le_of_parallelogram f hApprox'
  have hScale : ∀ x, g (doubling x) = 4 * g x := tateLimit_comp hFour hDouble
  let B := (C + |f 0|) / 3
  have hClose : ∀ x, |g x - f x| ≤ B := by
    intro x
    simpa only [g, B, (by norm_num : (4 : ℝ) - 1 = 3)]
      using abs_tateLimit_sub_le hFour hDouble x
  have hDefect := parallelogramDefect_eq_zero_of_bounded_scaling f g hApprox' hClose hScale
  have hPara (x y : G) : g (x + y) + g (x - y) = 2 • g x + 2 • g y := by
    have h := hDefect x y
    unfold parallelogramDefect at h
    rw [two_nsmul, two_nsmul]
    linarith only [h]
  let Q : QuadraticMap ℤ G ℝ :=
    TauCeti.QuadraticMap.ofParallelogram (smul_right_injective ℝ two_ne_zero) hPara
  have hQ (x : G) : Q x = g x := TauCeti.QuadraticMap.ofParallelogram_apply _ _ x
  have hClass : HeightClass.mk (Q : G → ℝ) = HeightClass.mk f :=
    HeightClass.mk_eq_mk_iff.mpr ⟨B, fun x => by rw [hQ]; exact hClose x⟩
  refine ⟨Q, B, (HeightClass.northcott_congr hClass).2 inferInstance, ?_,
    fun x => by rw [hQ]; exact hClose x⟩
  intro x
  rw [hQ]
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_tateLimit hFour hDouble x)
    (fun n => div_nonneg (hf _) (by positivity))

variable {K L G ι : Type*} [Field K] [Height.AdmissibleAbsValues K]
variable [Field L] [Algebra K L] [IsAlgClosed L] [AddCommGroup G] [Fintype ι]

/-- The Segre coordinate tuple of two projective vectors. -/
def segreCoordinates (a b : ι → K) (ij : ι × ι) : K := a ij.1 * b ij.2

private theorem segreCoordinates_logHeight {a b : ι → K} (ha : a ≠ 0) (hb : b ≠ 0) :
    logHeight (segreCoordinates a b) = logHeight a + logHeight b :=
  logHeight_fun_mul_eq ha hb

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Actual homogeneous projective formulas for the pair `(x + y, x - y)`
produce a canonical Northcott quadratic height. The polynomials are evaluated
on the Segre coordinates of the input pair. -/
theorem exists_quadraticHeight_of_projectivePairFormula
    [Northcott (mulHeight₁ (K := K))]
    (v : G → ι → K) (hv : ∀ x, v x ≠ 0)
    (hInjective : Function.Injective (fun x => Projectivization.mk K (v x) (hv x)))
    (I : Ideal (MvPolynomial (ι × ι) K))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (ι × ι) K))
    (p : ι × ι → MvPolynomial (ι × ι) K) (hp : ∀ j, (p j).IsHomogeneous 2)
    (hNoBasepoint : ∀ a : ι × ι → L, a ∈ MvPolynomial.zeroLocus L I →
      (∀ j, MvPolynomial.aeval a (p j) = 0) → a = 0)
    (hInput : ∀ x y, segreCoordinates (v x) (v y) ∈ MvPolynomial.zeroLocus K I)
    (hFormula : ∀ x y, ∃ c : K, c ≠ 0 ∧
      (fun j => MvPolynomial.eval (segreCoordinates (v x) (v y)) (p j)) =
        c • segreCoordinates (v (x + y)) (v (x - y))) :
    ∃ (Q : QuadraticMap ℤ G ℝ) (B : ℝ), Northcott Q ∧ (∀ x, 0 ≤ Q x) ∧
      ∀ x, |Q x - logHeight (v x)| ≤ B := by
  let f := fun x => logHeight (v x)
  have hNorthcott : Northcott f := by
    constructor
    intro b
    have h := (Northcott.finite_le (h := Projectivization.logHeight (K := K) (ι := ι)) b).preimage
      hInjective.injOn
    simpa only [Set.preimage_ofPred_eq, Projectivization.logHeight_mk] using h
  obtain ⟨C, _, hBound⟩ := exists_abs_logHeight_eval_sub_le_on_zeroLocus I hI 2 p hp hNoBasepoint
  have hApprox : ∀ x y, |f (x + y) + f (x - y) - 2 * f x - 2 * f y| ≤ C := by
    intro x y
    obtain ⟨c, hc, hEq⟩ := hFormula x y
    have h := hBound _ (hInput x y)
    rw [hEq, logHeight_smul_eq_logHeight _ hc, segreCoordinates_logHeight (hv _) (hv _),
      segreCoordinates_logHeight (hv _) (hv _)] at h
    have he : f (x + y) + f (x - y) - 2 * f x - 2 * f y =
        f (x + y) + f (x - y) - (2 : ℝ) * (f x + f y) := by ring
    rw [he]
    simpa [f] using h
  exact exists_quadraticHeight_of_approx_parallelogram f (fun _ => by positivity) hApprox

end
end GonalityDensity

#print axioms GonalityDensity.exists_quadraticHeight_of_approx_parallelogram
#print axioms GonalityDensity.exists_quadraticHeight_of_projectivePairFormula
