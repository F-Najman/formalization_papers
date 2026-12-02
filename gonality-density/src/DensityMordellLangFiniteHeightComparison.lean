import TauCeti.NumberTheory.Height.Polynomial.RootMultiplicity
import TauCeti.NumberTheory.Height.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Height comparison for finite morphisms on affine charts

An integral coordinate satisfies a monic polynomial with coefficients in
the target coordinate algebra. The root-height estimate then bounds the
height of the source coordinate by the target generator heights.
-/

open Height

namespace GonalityDensity

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

private theorem logHeight₁_sum_nonneg {ι : Type*} [Fintype ι] (x : ι → K) :
    0 ≤ ∑ i, logHeight₁ (x i) := Finset.sum_nonneg fun _ _ => by positivity

/-- Evaluation of a fixed multivariate polynomial has logarithmic height
bounded linearly in the sum of the scalar coordinate heights. -/
theorem exists_logHeight₁_eval_le_affine {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι K) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ x : ι → K, logHeight₁ (MvPolynomial.eval x p) ≤
        C + D * (∑ i, logHeight₁ (x i)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨logHeight₁ a, 0, by positivity, le_rfl, fun x => by simp⟩
  | add p q hp hq =>
    obtain ⟨C, D, hC, hD, hp⟩ := hp
    obtain ⟨C', D', hC', hD', hq⟩ := hq
    refine ⟨totalWeight K * Real.log 2 + C + C', D + D', by positivity,
      add_nonneg hD hD', fun x => ?_⟩
    rw [map_add]
    have h := logHeight₁_add_le (MvPolynomial.eval x p) (MvPolynomial.eval x q)
    linarith only [h, hp x, hq x]
  | mul_X p i hp =>
    obtain ⟨C, D, hC, hD, hp⟩ := hp
    refine ⟨C, D + 1, hC, by positivity, fun x => ?_⟩
    rw [map_mul, MvPolynomial.eval_X]
    have h := logHeight₁_mul_le (MvPolynomial.eval x p) (x i)
    have hi : logHeight₁ (x i) ≤ ∑ j, logHeight₁ (x j) :=
      Finset.single_le_sum (f := fun j => logHeight₁ (x j)) (fun j _ => by positivity) (Finset.mem_univ i)
    linarith only [h, hp x, hi]

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- Sum of the scalar logarithmic heights of the values of a tuple of
affine coordinate functions at an algebra point. -/
def affineGeneratorHeight {ι : Type*} [Fintype ι]
    (a : ι → A) (x : A →ₐ[K] K) : ℝ :=
  ∑ i, logHeight₁ (x (a i))

theorem affineGeneratorHeight_nonneg {ι : Type*} [Fintype ι]
    (a : ι → A) (x : A →ₐ[K] K) : 0 ≤ affineGeneratorHeight a x :=
  logHeight₁_sum_nonneg _

/-- A fixed regular function on a finite-type affine coordinate algebra
has a linear upper bound in the heights of any set of algebra generators. -/
theorem exists_logHeight₁_algebraPoint_le_affine {ι : Type*} [Fintype ι]
    (b : ι → B) (hb : Algebra.adjoin K (Set.range b) = ⊤) (f : B) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ x : B →ₐ[K] K, logHeight₁ (x f) ≤ C + D * affineGeneratorHeight b x := by
  have hf : f ∈ (MvPolynomial.aeval (R := K) b).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, hb]
    exact Algebra.mem_top
  obtain ⟨p, hp⟩ := hf
  rw [← hp]
  obtain ⟨C, D, hC, hD, h⟩ := exists_logHeight₁_eval_le_affine p
  refine ⟨C, D, hC, hD, fun x => ?_⟩
  have hEval : x (MvPolynomial.aeval b p) = MvPolynomial.eval (x ∘ b) p := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, MvPolynomial.aeval_eq_eval]
    rfl
  change logHeight₁ (x (MvPolynomial.aeval (R := K) b p)) ≤ _
  rw [hEval]
  exact h (x ∘ b)

omit [NumberField K] in
private theorem eval_isRoot_of_aeval_eq_zero
    [Algebra B A] [IsScalarTower K B A] (x : A →ₐ[K] K) (a : A)
    (P : Polynomial B) (hP : Polynomial.aeval a P = 0) :
    (P.map (x.comp (IsScalarTower.toAlgHom K B A)).toRingHom).IsRoot (x a) := by
  have h := congrArg x hP
  change x (Polynomial.aeval a P) = x 0 at h
  rw [map_zero, Polynomial.aeval_def] at h
  change (P.map (x.comp (IsScalarTower.toAlgHom K B A)).toRingHom).eval (x a) = 0
  rw [Polynomial.eval_map]
  have hc := Polynomial.hom_eval₂ P (algebraMap B A) x.toRingHom a
  exact hc.symm.trans h

private theorem logHeight₁_le_of_root {a : K} {P : Polynomial K}
    (hP0 : P ≠ 0) (hroot : P.IsRoot a) :
    logHeight₁ a ≤ P.logHeight + Module.finrank ℚ K * P.natDegree * Real.log 2 := by
  have hm : 0 < P.rootMultiplicity a := (Polynomial.rootMultiplicity_pos hP0).mpr hroot
  have hm₁ : (1 : ℝ) ≤ P.rootMultiplicity a := by exact_mod_cast hm
  calc
    logHeight₁ a = 1 * logHeight₁ a := (one_mul _).symm
    _ ≤ (P.rootMultiplicity a : ℝ) * logHeight₁ a :=
      mul_le_mul_of_nonneg_right hm₁ (by positivity)
    _ ≤ _ := P.rootMultiplicity_mul_logHeight₁_le a

private theorem logHeight_le_sum_logHeight₁_coeff_of_monic {P : Polynomial K}
    (hP : P.Monic) {n : ℕ} (hn : P.natDegree = n) :
    P.logHeight ≤ ∑ i : Fin (n + 1), logHeight₁ (P.coeff i) := by
  rw [P.logHeight_eq_coeff_of_natDegree_lt (n := n + 1) (by omega)]
  have hOne : (fun i : Fin (n + 1) => P.coeff i) (Fin.last n) = 1 := by
    change P.coeff n = 1
    rw [← hn, hP.coeff_natDegree]
  have hBound := logHeight_le_sum_logHeight₁_div (x := fun i : Fin (n + 1) => P.coeff i)
    (i₀ := Fin.last n) (hOne.trans_ne one_ne_zero)
  have hOne' : P.coeff (Fin.last n : ℕ) = 1 := hOne
  simp only [hOne', div_one] at hBound
  exact hBound.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    (fun _ _ _ => by positivity))

/-- An integral affine coordinate on the source of a finite morphism has
height bounded linearly by the generator height of the image. -/
theorem exists_logHeight₁_integralCoordinate_le_affine
    [Algebra B A] [IsScalarTower K B A] {ι : Type*} [Fintype ι]
    (b : ι → B) (hb : Algebra.adjoin K (Set.range b) = ⊤)
    (a : A) (ha : IsIntegral B a) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ x : A →ₐ[K] K, logHeight₁ (x a) ≤
        C + D * affineGeneratorHeight b (x.comp (IsScalarTower.toAlgHom K B A)) := by
  classical
  obtain ⟨P, hP, hPa⟩ := ha
  let n := P.natDegree
  choose C D hC hD hHeight using fun j : Fin (n + 1) =>
    exists_logHeight₁_algebraPoint_le_affine b hb (P.coeff j)
  let H : ℝ := Module.finrank ℚ K * n * Real.log 2
  refine ⟨(∑ j, C j) + H, ∑ j, D j, add_nonneg
    (Finset.sum_nonneg fun j _ => hC j) (by dsimp only [H]; positivity),
    Finset.sum_nonneg fun j _ => hD j, fun x => ?_⟩
  let y := x.comp (IsScalarTower.toAlgHom K B A)
  let Q := P.map y.toRingHom
  have hQ : Q.Monic := hP.map _
  have hQn : Q.natDegree = n := hP.natDegree_map _
  have hRoot : Q.IsRoot (x a) := eval_isRoot_of_aeval_eq_zero x a P hPa
  have hCoeff : Q.logHeight ≤ (∑ j, C j) + (∑ j, D j) * affineGeneratorHeight b y := by
    refine (logHeight_le_sum_logHeight₁_coeff_of_monic hQ hQn).trans ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    change logHeight₁ ((P.map y.toRingHom).coeff j) ≤ _
    rw [Polynomial.coeff_map]
    exact hHeight j y
  have h := logHeight₁_le_of_root hQ.ne_zero hRoot
  rw [hQn] at h
  change logHeight₁ (x a) ≤ (∑ j, C j) + H +
    (∑ j, D j) * affineGeneratorHeight b y
  change logHeight₁ (x a) ≤ Q.logHeight + H at h
  linarith only [h, hCoeff]

/-- Finite affine morphisms give a uniform linear height bound on source
points in terms of their images. -/
theorem exists_affineGeneratorHeight_le_of_finite
    [Algebra B A] [IsScalarTower K B A] [Module.Finite B A]
    {ι μ : Type*} [Fintype ι] [Fintype μ]
    (b : ι → B) (hb : Algebra.adjoin K (Set.range b) = ⊤) (a : μ → A) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ x : A →ₐ[K] K, affineGeneratorHeight a x ≤ C +
        D * affineGeneratorHeight b (x.comp (IsScalarTower.toAlgHom K B A)) := by
  classical
  choose C D hC hD hHeight using fun j : μ =>
    exists_logHeight₁_integralCoordinate_le_affine b hb (a j) (Algebra.IsIntegral.isIntegral _)
  refine ⟨∑ j, C j, ∑ j, D j, Finset.sum_nonneg (fun j _ => hC j),
    Finset.sum_nonneg (fun j _ => hD j), fun x => ?_⟩
  rw [affineGeneratorHeight, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => hHeight j x

end
end GonalityDensity

#print axioms GonalityDensity.exists_logHeight₁_eval_le_affine
#print axioms GonalityDensity.exists_logHeight₁_integralCoordinate_le_affine
#print axioms GonalityDensity.exists_affineGeneratorHeight_le_of_finite
