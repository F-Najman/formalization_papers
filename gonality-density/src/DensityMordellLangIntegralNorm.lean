import DensityMordellLangNormSpecialization
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Norm.Transitivity

/-! # Integral representatives of field norms and their specializations -/

open IntermediateField Polynomial Module

namespace GonalityDensity

/-- Over an integrally closed domain, the fraction-field norm of an integral element
is represented by an element of the base ring with controlled specialization. In
every target algebra, the value at any branch divides the image of this representative. -/
theorem exists_fieldNormRepresentative_with_specialization
    {R A K L : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing A] [IsDomain A] [Algebra R A]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L]
    [Algebra R L] [Algebra A L] [Algebra K L]
    [IsScalarTower R A L] [IsScalarTower R K L] [FiniteDimensional K L]
    (b : A) (hb : IsIntegral R b) :
    ∃ n : R, algebraMap R K n = Algebra.norm K (algebraMap A L b) ∧
      ∀ (S : Type*) [CommRing S] [Algebra R S] (φ : A →ₐ[R] S),
        φ b ∣ algebraMap R S n := by
  let x := algebraMap A L b
  let E := K⟮x⟯
  have hx : IsIntegral K x := IsIntegral.of_finite K x
  let B := IntermediateField.adjoin.powerBasis hx
  let d := finrank K E
  let e := finrank E L
  let c := (minpoly R b).coeff 0
  have he : e ≠ 0 := Module.finrank_pos.ne'
  refine ⟨(((-1 : R) ^ d) * c) ^ e, ?_, ?_⟩
  · have hmin : minpoly K x = (minpoly R b).map (algebraMap R K) :=
      minpoly.isIntegrallyClosed_eq_field_fractions K L hb
    rw [map_pow, map_mul, map_pow, map_neg, map_one, Algebra.norm_eq_norm_adjoin K,
      ← IntermediateField.adjoin.powerBasis_gen hx, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
    have hgen : minpoly K B.gen = minpoly K x := by
      rw [← minpoly.algebraMap_eq (algebraMap E L).injective]
      simp [B, E]
    rw [show B.dim = d from B.finrank.symm, hgen, hmin, Polynomial.coeff_map]
  · intro S _ _ φ
    let J := Ideal.span {φ b}
    let q := Ideal.Quotient.mkₐ R J
    have hq : (q.comp φ) b = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have h := congrArg (q.comp φ) (minpoly.aeval R b)
    rw [map_zero, ← Polynomial.aeval_algHom_apply, hq, Polynomial.aeval_def,
      Polynomial.eval₂_at_zero] at h
    have hc : φ b ∣ algebraMap R S c := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change algebraMap S (S ⧸ J) (algebraMap R S c) = 0
      rw [← IsScalarTower.algebraMap_apply]
      exact h
    rw [map_pow, map_mul]
    exact (dvd_pow_self (φ b) he).trans (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right hc _) e)

#print axioms exists_fieldNormRepresentative_with_specialization

end GonalityDensity
