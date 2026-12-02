import DensityMordellLangNormSpecialization
import DensityMordellLangEtaleFormalExpansion
import TauCeti.RingTheory.MvPolynomial.WeightedIndex
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-! # Preservation of weighted vanishing by a formal norm -/

open MvPolynomial Finsupp
open scoped ENNReal

namespace GonalityDensity

noncomputable section

/-- Formal series whose coefficients strictly below a given weighted order vanish. -/
def weightedJetIdeal {σ K : Type*} [CommRing K] (w : σ → ℝ≥0∞) (t : ℝ≥0∞) :
    Ideal (MvPowerSeries σ K) where
  carrier := {f | ∀ d : σ →₀ ℕ, d.weight w < t → MvPowerSeries.coeff d f = 0}
  zero_mem' d _ := map_zero _
  add_mem' hf hg d hd := by rw [map_add, hf d hd, hg d hd, add_zero]
  smul_mem' g f hf d hd := by
    classical
    change MvPowerSeries.coeff d (g * f) = 0
    rw [MvPowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij
    have hij' : i + j = d := Finset.mem_antidiagonal.mp hij
    have hj : j.weight w ≤ d.weight w := by
      rw [← hij', map_add]
      exact le_add_of_nonneg_left zero_le
    rw [hf j (hj.trans_lt hd), mul_zero]

theorem mem_weightedJetIdeal_iff {σ K : Type*} [CommRing K] {w : σ → ℝ≥0∞} {t : ℝ≥0∞}
    {f : MvPowerSeries σ K} :
    f ∈ weightedJetIdeal w t ↔ ∀ d : σ →₀ ℕ, d.weight w < t → MvPowerSeries.coeff d f = 0 :=
  Iff.rfl

/-- Regard a polynomial over the ground field as its formal Taylor series at the given
extension-field point. -/
def formalTaylor {K F σ : Type*} [Field K] [Field F] [Algebra K F] (x : σ → F) :
    MvPolynomial σ K →ₐ[K] MvPowerSeries σ F :=
  MvPolynomial.aeval (fun i ↦ MvPowerSeries.C (x i) + MvPowerSeries.X i)

/-- The formal expansion agrees with the ordinary polynomial Taylor substitution. -/
theorem formalTaylor_apply {K F σ : Type*} [Field K] [Field F] [Algebra K F]
    (x : σ → F) (P : MvPolynomial σ K) :
    formalTaylor x P = (MvPolynomial.taylor x (MvPolynomial.map (algebraMap K F) P) :
      MvPowerSeries σ F) := by
  let f : MvPolynomial σ K →+* MvPowerSeries σ F :=
    MvPolynomial.coeToMvPowerSeries.ringHom.comp
      ((MvPolynomial.taylor x).toRingHom.comp (MvPolynomial.map (algebraMap K F)))
  have h : (formalTaylor x).toRingHom = f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [formalTaylor, f]
      rw [IsScalarTower.algebraMap_apply K F (MvPowerSeries σ F), MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply]
    · intro i
      simp [formalTaylor, f, MvPolynomial.taylor_X, add_comm]
  exact DFunLike.congr_fun h P

theorem formalTaylor_eq_comp_of_coordinates {K F σ A : Type*}
    [Field K] [Field F] [Algebra K F] [CommRing A] [Algebra K A]
    [Algebra (MvPolynomial σ K) A] [IsScalarTower K (MvPolynomial σ K) A]
    (x : σ → F) (φ : A →ₐ[K] MvPowerSeries σ F)
    (hφ : ∀ i, φ (algebraMap (MvPolynomial σ K) A (MvPolynomial.X i)) =
      MvPowerSeries.C (x i) + MvPowerSeries.X i) :
    φ.toRingHom.comp (algebraMap (MvPolynomial σ K) A) = (formalTaylor x).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change φ (algebraMap (MvPolynomial σ K) A (MvPolynomial.C a)) =
      formalTaylor x (MvPolynomial.C a)
    rw [show algebraMap (MvPolynomial σ K) A (MvPolynomial.C a) = algebraMap K A a from
      (IsScalarTower.algebraMap_apply K (MvPolynomial σ K) A a).symm,
      φ.commutes, formalTaylor, MvPolynomial.aeval_C]
  · intro i
    change φ (algebraMap (MvPolynomial σ K) A (MvPolynomial.X i)) =
      formalTaylor x (MvPolynomial.X i)
    rw [formalTaylor, MvPolynomial.aeval_X]
    exact hφ i

theorem le_weightedIndex_of_formalTaylor_mem_weightedJetIdeal {K F σ : Type*}
    [Field K] [Field F] [Algebra K F] (x : σ → F) (r : σ → ℕ) {t : ℝ≥0∞}
    {P : MvPolynomial σ K} (h : formalTaylor x P ∈ weightedJetIdeal
      (fun i ↦ (r i : ℝ≥0∞)⁻¹) t) :
    t ≤ MvPolynomial.weightedIndex r x (MvPolynomial.map (algebraMap K F) P) := by
  rw [formalTaylor_apply, mem_weightedJetIdeal_iff] at h
  refine (MvPolynomial.le_weightedIndex_iff _ _ _ _).mpr fun d hd ↦ ?_
  simpa only [MvPolynomial.coeff_coe, MvPolynomial.coeff_taylor] using h d
    (by simpa only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, div_eq_mul_inv] using hd)

set_option backward.isDefEq.respectTransparency false in
/-- The norm of an element of a finite projective algebra preserves each vanishing
threshold seen on any single formal branch. -/
theorem weightedJetIdeal_formalTaylor_projectiveNorm {K F σ A : Type*}
    [Field K] [Field F] [Algebra K F] [CommRing A] [Algebra K A]
    [Algebra (MvPolynomial σ K) A] [IsScalarTower K (MvPolynomial σ K) A]
    [Module.Projective (MvPolynomial σ K) A] [Module.Finite (MvPolynomial σ K) A]
    (x : σ → F) (φ : A →ₐ[K] MvPowerSeries σ F)
    (hφ : ∀ i, φ (algebraMap (MvPolynomial σ K) A (MvPolynomial.X i)) =
      MvPowerSeries.C (x i) + MvPowerSeries.X i)
    {w : σ → ℝ≥0∞} {t : ℝ≥0∞} {b : A}
    (hb : φ b ∈ weightedJetIdeal w t) :
    formalTaylor x (Algebra.projectiveNorm (MvPolynomial σ K) b) ∈ weightedJetIdeal w t := by
  let R := MvPolynomial σ K
  let S := MvPowerSeries σ F
  let g := formalTaylor (K := K) x
  let : Algebra R S := g.toRingHom.toAlgebra
  have hComm : φ.toRingHom.comp (algebraMap R A) = g.toRingHom :=
    formalTaylor_eq_comp_of_coordinates x φ hφ
  let τ : A →ₐ[R] S :=
    { toRingHom := φ.toRingHom
      commutes' p := DFunLike.congr_fun hComm p }
  obtain ⟨z, hz⟩ := map_dvd_algebraMap_projectiveNorm τ b
  change g (Algebra.projectiveNorm R b) = φ b * z at hz
  change g (Algebra.projectiveNorm R b) ∈ weightedJetIdeal w t
  exact hz.symm ▸ Ideal.mul_mem_right z _ hb

/-- Read the vanishing of the formal norm as the original weighted polynomial index,
with the normalized reciprocal weights. -/
theorem le_weightedIndex_projectiveNorm_of_formalBranch {K F σ A : Type*}
    [Field K] [Field F] [Algebra K F] [CommRing A] [Algebra K A]
    [Algebra (MvPolynomial σ K) A] [IsScalarTower K (MvPolynomial σ K) A]
    [Module.Projective (MvPolynomial σ K) A] [Module.Finite (MvPolynomial σ K) A]
    (x : σ → F) (φ : A →ₐ[K] MvPowerSeries σ F)
    (hφ : ∀ i, φ (algebraMap (MvPolynomial σ K) A (MvPolynomial.X i)) =
      MvPowerSeries.C (x i) + MvPowerSeries.X i)
    (r : σ → ℕ) (t : ℝ≥0∞) (b : A)
    (hb : φ b ∈ weightedJetIdeal (fun i ↦ (r i : ℝ≥0∞)⁻¹) t) :
    t ≤ MvPolynomial.weightedIndex r x
      (MvPolynomial.map (algebraMap K F) (Algebra.projectiveNorm (MvPolynomial σ K) b)) := by
  exact le_weightedIndex_of_formalTaylor_mem_weightedJetIdeal x r
    (weightedJetIdeal_formalTaylor_projectiveNorm x φ hφ hb)

/-- In the finite projective étale case the formal branch is supplied by the actual residue
specialization, so it is enough to bound the order of the resulting section on that branch. -/
theorem exists_etaleFormalExpansion_le_weightedIndex_projectiveNorm {K F σ A : Type*}
    [Field K] [Field F] [Algebra K F] [Finite σ] [CommRing A] [Algebra K A]
    [Algebra (MvPolynomial σ K) A] [IsScalarTower K (MvPolynomial σ K) A]
    [Module.Projective (MvPolynomial σ K) A] [Module.Finite (MvPolynomial σ K) A]
    [Algebra.FormallyEtale (MvPolynomial σ K) A] (φ : A →ₐ[K] F) :
    ∃ τ : A →ₐ[K] MvPowerSeries σ F,
      (∀ a, MvPowerSeries.constantCoeff (τ a) = φ a) ∧
      ∀ (r : σ → ℕ) (t : ℝ≥0∞) (b : A),
        τ b ∈ weightedJetIdeal (fun i ↦ (r i : ℝ≥0∞)⁻¹) t →
        t ≤ MvPolynomial.weightedIndex r
          (fun i ↦ φ (algebraMap (MvPolynomial σ K) A (MvPolynomial.X i)))
          (MvPolynomial.map (algebraMap K F) (Algebra.projectiveNorm (MvPolynomial σ K) b)) := by
  obtain ⟨τ, hτ, hcoord⟩ := exists_etaleFormalExpansion (σ := σ) φ
  exact ⟨τ, hτ, fun r t b hb ↦ le_weightedIndex_projectiveNorm_of_formalBranch _ τ hcoord r t b hb⟩

end
end GonalityDensity

#print axioms GonalityDensity.weightedJetIdeal_formalTaylor_projectiveNorm
#print axioms GonalityDensity.exists_etaleFormalExpansion_le_weightedIndex_projectiveNorm
