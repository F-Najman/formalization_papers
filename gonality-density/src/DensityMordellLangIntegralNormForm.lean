import DensityMordellLangCoefficientDescent
import DensityMordellLangIntegralNorm
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # A polynomial norm form over the original integral ring -/

namespace GonalityDensity

open Finset MvPolynomial

private theorem eval_determinant_norm_form
    {K L ι n : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι]
    [Fintype n] [DecidableEq n]
    (B : Module.Basis n K L) (b : ι → L) (x : ι → K) :
    MvPolynomial.eval x
      (Matrix.of (fun i j ↦ ∑ l, C (Algebra.leftMulMatrix B (b l) i j) * X l)).det =
        Algebra.norm K (∑ l, x l • b l) := by
  rw [RingHom.map_det, Algebra.norm_eq_matrix_det B]
  congr 1
  ext i j
  simp [Matrix.map_apply, mul_comm, map_smul]

private theorem determinant_norm_form_isHomogeneous
    {K L ι n : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι]
    [Fintype n] [DecidableEq n] (B : Module.Basis n K L) (b : ι → L) :
    (Matrix.of (fun i j ↦ ∑ l, C (Algebra.leftMulMatrix B (b l) i j) * X l)).det.IsHomogeneous
      (Fintype.card n) := by
  let M : Matrix n n (MvPolynomial ι K) :=
    Matrix.of fun i j ↦ ∑ l, C (Algebra.leftMulMatrix B (b l) i j) * X l
  have hm (i j : n) : (M i j).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun l _ ↦
      (isHomogeneous_C ι (Algebra.leftMulMatrix B (b l) i j)).mul (isHomogeneous_X K l)
  change M.det.IsHomogeneous _
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun π _ ↦ ?_
  have hp : (∏ j, M (π j) j).IsHomogeneous (Fintype.card n) := by
    simpa using IsHomogeneous.prod univ (fun j ↦ M (π j) j) (fun _ ↦ 1) (fun j _ ↦ hm (π j) j)
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hπ | hπ
  · rwa [hπ, one_smul]
  · rw [hπ, Units.neg_smul, one_smul]
    exact hp.neg

/-- A finite family of integral elements admits a norm form with coefficients
in the original normal domain. The same form represents the field norm for
every linear combination with coefficients in that domain. -/
theorem exists_integral_normForm {k R K L ι : Type*}
    [Field k] [CharZero k] [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra k R] [Algebra k K] [IsScalarTower k R K]
    [Field L] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Fintype ι]
    (b : ι → L) (hb : ∀ i, IsIntegral R (b i)) :
    ∃ Q : MvPolynomial ι R, Q.IsHomogeneous (Module.finrank K L) ∧ ∀ p : ι → R,
      algebraMap R K (MvPolynomial.eval p Q) =
        Algebra.norm K (∑ i, (algebraMap R K (p i)) • b i) := by
  classical
  let B := Module.finBasis K L
  let N : MvPolynomial ι K :=
    (Matrix.of (fun i j ↦ ∑ l, C (Algebra.leftMulMatrix B (b l) i j) * X l)).det
  have hN (x : ι → K) :
      MvPolynomial.eval x N = Algebra.norm K (∑ i, x i • b i) :=
    eval_determinant_norm_form B b x
  have hrange (x : ι → k) :
      MvPolynomial.eval (fun i ↦ algebraMap k K (x i)) N ∈ Set.range (algebraMap R K) := by
    let z := ∑ i, algebraMap k K (x i) • b i
    have hz : IsIntegral R z := by
      refine IsIntegral.sum _ fun i _ ↦ ?_
      rw [IsScalarTower.algebraMap_apply k R K, Algebra.smul_def,
        ← IsScalarTower.algebraMap_apply R K L]
      exact (isIntegral_algebraMap : IsIntegral R (algebraMap R L (algebraMap k R (x i)))).mul
        (hb i)
    obtain ⟨r, hr, _⟩ := exists_fieldNormRepresentative_with_specialization.{_, _, _, _, 0}
      (R := R) (A := L) (K := K) (L := L) z hz
    exact ⟨r, hr.trans (hN _).symm⟩
  obtain ⟨Q, hQ⟩ := mvPolynomial_mem_range_map_of_eval_mem_range N hrange
  have hNhom : N.IsHomogeneous (Module.finrank K L) := by
    simpa using determinant_norm_form_isHomogeneous B b
  have hQhom : Q.IsHomogeneous (Module.finrank K L) := by
    intro μ hμ
    apply hNhom
    rw [← hQ, MvPolynomial.coeff_map]
    exact fun h ↦ hμ ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
  refine ⟨Q, hQhom, fun p ↦ ?_⟩
  calc
    algebraMap R K (MvPolynomial.eval p Q) =
        MvPolynomial.eval (fun i ↦ algebraMap R K (p i)) (MvPolynomial.map (algebraMap R K) Q) := by
      exact MvPolynomial.map_aeval_eq_aeval_map (algebraMap R K)
        (algebraMap R K) (by simp) Q p
    _ = _ := by rw [hQ, hN]

end GonalityDensity

#print axioms GonalityDensity.exists_integral_normForm
