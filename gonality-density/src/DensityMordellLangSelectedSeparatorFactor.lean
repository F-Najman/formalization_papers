import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Artinian.Module

open Polynomial

namespace GonalityDensity

/-- Remove the full multiplicity of a chosen irreducible divisor from
a nonzero polynomial. -/
theorem exists_strip_irreducible_pow {K : Type*} [Field K]
    (m H : K[X]) (hm : Irreducible m) (hH : H ≠ 0) :
    ∃ n : ℕ, ∃ C : K[X], H = m ^ n * C ∧ ¬ m ∣ C := by
  by_cases hd : m ∣ H
  · obtain ⟨G, rfl⟩ := hd
    have hG : G ≠ 0 := by
      intro h
      simp [h] at hH
    obtain ⟨n,C,hC,hnd⟩ := exists_strip_irreducible_pow m G hm hG
    refine ⟨n+1,C,?_,hnd⟩
    rw [hC, pow_succ', mul_assoc]
  · exact ⟨0,H,by simp,hd⟩
termination_by H.natDegree
decreasing_by
  rw [show H = m * G by assumption, Polynomial.natDegree_mul hm.ne_zero hG]
  exact Nat.lt_add_of_pos_left hm.natDegree_pos

/-- In an actual finite quotient, the complementary factor of an annihilating
polynomial for a separator vanishes exactly on the other residue fields.
Its polynomial coefficients can be bounded by a factor estimate. -/
theorem exists_complementary_separator_factor {K A : Type*} [Field K]
    [CommRing A] [Algebra K A] [Module.Finite K A]
    (p : MaximalSpectrum A) (t : A) (H : K[X]) (hH : H ≠ 0) (hHvan : aeval t H = 0)
    (hdistinct : ∀ q : MaximalSpectrum A, q ≠ p →
      minpoly K (Ideal.Quotient.mk q.asIdeal t) ≠ minpoly K (Ideal.Quotient.mk p.asIdeal t)) :
    ∃ C : K[X], C ∣ H ∧ Ideal.Quotient.mk p.asIdeal (aeval t C) ≠ 0 ∧
      ∀ q : MaximalSpectrum A, q ≠ p → Ideal.Quotient.mk q.asIdeal (aeval t C) = 0 := by
  classical
  let m := minpoly K (Ideal.Quotient.mk p.asIdeal t)
  letI : Field (A ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  have hm : Irreducible m :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := K) _)
  obtain ⟨n,C,hC,hn⟩ := exists_strip_irreducible_pow m H hm hH
  have hmap (q : MaximalSpectrum A) (F : K[X]) :
      Ideal.Quotient.mk q.asIdeal (aeval t F) =
        aeval (Ideal.Quotient.mk q.asIdeal t) F :=
    (aeval_algHom_apply (Ideal.Quotient.mkₐ K q.asIdeal) t F).symm
  refine ⟨C,⟨m^n,by simpa [mul_comm] using hC⟩,?_,?_⟩
  · rw [hmap]
    exact fun h ↦ hn (minpoly.dvd K _ h)
  · intro q hq
    letI : Field (A ⧸ q.asIdeal) := Ideal.Quotient.field q.asIdeal
    rw [hmap]
    have hn' : aeval (Ideal.Quotient.mk q.asIdeal t) m ≠ 0 := by
      intro h
      let g := minpoly K (Ideal.Quotient.mk q.asIdeal t)
      have hd : g ∣ m := minpoly.dvd K _ h
      have hgm : g = m :=
        Polynomial.eq_of_monic_of_associated (minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) _))
          (minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) _))
          (Irreducible.associated_of_dvd (minpoly.irreducible
            (Algebra.IsIntegral.isIntegral (R := K) (Ideal.Quotient.mk q.asIdeal t))) hm hd)
      exact hdistinct q hq hgm
    have hz := congrArg (Ideal.Quotient.mk q.asIdeal) hHvan
    rw [hmap, hC, map_mul, map_pow, map_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hn')

end GonalityDensity

#print axioms GonalityDensity.exists_complementary_separator_factor
