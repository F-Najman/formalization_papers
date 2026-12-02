import DensityMordellLangMacaulayBounds
import TauCeti.LinearAlgebra.Charpoly.Quotient
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-! # Characteristic polynomials from spanning border reductions -/

namespace GonalityDensity

/-- A matrix that computes an endomorphism on a spanning family has characteristic polynomial
divisible by the characteristic polynomial of the endomorphism. -/
theorem charpoly_dvd_matrix_charpoly_of_spanning
    {K V d : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Fintype d] [DecidableEq d] (f : V →ₗ[K] V) (u : d → V) (M : Matrix d d K)
    (hu : Submodule.span K (Set.range u) = ⊤)
    (hM : ∀ j, f (u j) = ∑ i, M i j • u i) :
    f.charpoly ∣ M.charpoly := by
  let π := Fintype.linearCombination K u
  let T := M.toLin'
  have hπ : Function.Surjective π :=
    LinearMap.range_eq_top.mp ((Fintype.range_linearCombination K u).trans hu)
  have hcomm : π.comp T = f.comp π := by
    apply (Pi.basisFun K d).ext
    intro j
    rw [Pi.basisFun_apply]
    change PiToModule.fromMatrix K u M (Pi.single j 1) =
      PiToModule.fromEnd K u f (Pi.single j 1)
    rw [PiToModule.fromMatrix_apply_single_one, PiToModule.fromEnd_apply_single_one, hM]
  have hker : π.ker ≤ π.ker.comap T := by
    intro x hx
    change π (T x) = 0
    rw [show π (T x) = f (π x) from LinearMap.congr_fun hcomm x,
      LinearMap.mem_ker.mp hx, map_zero]
  let e := π.quotKerEquivOfSurjective hπ
  have he : e.conj (π.ker.mapQ π.ker T hker) = f := by
    ext y
    obtain ⟨x, rfl⟩ := hπ y
    rw [LinearEquiv.conj_apply_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
      Submodule.mapQ_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]
    exact LinearMap.congr_fun hcomm x
  rw [← Matrix.charpoly_toLin', LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ _ T hker,
    ← he, LinearEquiv.charpoly_conj]
  exact dvd_mul_left _ _

open scoped Polynomial in
/-- The border pencil is nonzero and contains the characteristic polynomial of the actual
quotient endomorphism as a factor, even if the chosen representatives are linearly dependent
in that quotient. -/
theorem macaulay_pencil_det_ne_zero_and_charpoly_dvd_of_spanning
    {K V r d : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Fintype r] [Fintype d] [DecidableEq r] [DecidableEq d]
    (Rel : Matrix (r ⊕ d) r K) (U Vborder : Matrix (r ⊕ d) d K)
    (Q : Matrix r d K) (M : Matrix d d K)
    (hV : Vborder = Rel * Q + U * M) (hdet : (Matrix.fromCols Rel U).det ≠ 0)
    (f : V →ₗ[K] V) (u : d → V)
    (hu : Submodule.span K (Set.range u) = ⊤)
    (hM : ∀ j, f (u j) = ∑ i, M i j • u i) :
    let D := (Matrix.fromCols (Rel.map Polynomial.C)
      ((Polynomial.X : K[X]) • U.map Polynomial.C - Vborder.map Polynomial.C)).det
    D ≠ 0 ∧ f.charpoly ∣ D := by
  dsimp only
  rw [macaulay_pencil_det Rel U Vborder Q M hV]
  exact ⟨mul_ne_zero (Polynomial.C_ne_zero.mpr hdet) (Matrix.charpoly_monic M).ne_zero,
    (charpoly_dvd_matrix_charpoly_of_spanning f u M hu hM).trans (dvd_mul_left _ _)⟩

end GonalityDensity

#print axioms GonalityDensity.charpoly_dvd_matrix_charpoly_of_spanning

#print axioms GonalityDensity.macaulay_pencil_det_ne_zero_and_charpoly_dvd_of_spanning
