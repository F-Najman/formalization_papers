import DensityMordellLangTrailingAnnihilatorIndex
import Mathlib.Algebra.Polynomial.Eval.Coeff

namespace GonalityDensity

open Matrix Polynomial

/-- A polynomial multiplication lift on a spanning family yields a
denominator-free annihilator in the original coordinate domain.
Taking its first nonzero coefficient preserves any chart ideal
membership of the original section, even at zeros of the scale. -/
theorem trailingCoeff_charpoly_mem_ideal_of_scaled_lift
    {R K L A S I : Type*} [CommRing R] [Field K] [Field L]
    [CommRing A] [IsDomain A] [CommRing S] [Algebra R A]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    [Module.Finite K L] [Fintype I] [DecidableEq I]
    (ψ : A →ₐ[R] L) (hψ : Function.Injective ψ)
    (J : Ideal S) (φ : A →+* S) (u : I → L)
    (hu : Submodule.span K (Set.range u) = ⊤)
    (z : A) (hz : z ≠ 0) (hJ : φ z ∈ J)
    (δ : R) (hδ : algebraMap R K δ ≠ 0) (T : Matrix I I R)
    (hT : ∀ j, (algebraMap R K δ) • (ψ z * u j) =
      ∑ i, algebraMap R K (T i j) • u i) :
    T.charpoly.trailingCoeff ≠ 0 ∧ φ (algebraMap R A T.charpoly.trailingCoeff) ∈ J := by
  let f := algebraMap R K
  letI : Nontrivial R := ⟨⟨0,1,fun h ↦ (zero_ne_one : (0 : K) ≠ 1) (by simpa using congrArg f h)⟩⟩
  let z' := algebraMap R A δ * z
  have hz' : z' ≠ 0 := by
    refine mul_ne_zero (fun h ↦ hδ ?_) hz
    have hh := congrArg ψ h
    rw [AlgHom.commutes,map_zero,IsScalarTower.algebraMap_apply R K L] at hh
    exact (map_eq_zero_iff (algebraMap K L) (algebraMap K L).injective).mp hh
  have hψz : ψ z' = f δ • ψ z := by
    rw [show z' = _ from rfl, map_mul, AlgHom.commutes, Algebra.smul_def,
      IsScalarTower.algebraMap_apply R K L]
  have hχ := charpoly_dvd_matrix_charpoly_of_spanning (Algebra.lmul K L (ψ z')) u (T.map f) hu (by
    intro j
    rw [hψz]
    change (f δ • ψ z) * u j = _
    rw [smul_mul_assoc]
    exact hT j)
  have hanK : aeval (ψ z') (T.charpoly.map f) = 0 := by
    rw [← Matrix.charpoly_map]
    obtain ⟨P,hP⟩ := hχ
    rw [hP,map_mul,Algebra.aeval_self_charpoly_lmul,zero_mul]
  have han : aeval z' T.charpoly = 0 := by
    apply hψ
    rw [map_zero, ← aeval_algHom_apply]
    have he : aeval (ψ z') T.charpoly = aeval (ψ z') (T.charpoly.map f) := by
      rw [Polynomial.aeval_def,Polynomial.aeval_def,Polynomial.eval₂_map,
        IsScalarTower.algebraMap_eq R K L]
    rw [he]
    exact hanK
  exact ⟨trailingCoeff_ne_zero.mpr (Matrix.charpoly_monic _).ne_zero,
    trailingCoeff_aeval_mem_ideal J φ T.charpoly z' hz' han
      (by rw [show z' = _ from rfl,map_mul]; exact J.mul_mem_left _ hJ)⟩

end GonalityDensity

#print axioms GonalityDensity.trailingCoeff_charpoly_mem_ideal_of_scaled_lift
