import DensityMordellLangScaledFibrePivot
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace GonalityDensity

variable {R K A ι κ σ : Type*} [CommRing R] [Field K] [CommRing A] [Algebra K A]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A complete nonzero relation pivot turns common-denominator lifts on
a redundant spanning space into actual scaled multiplication matrices
in a basis of the whole finite algebra. -/
theorem exists_basis_of_scaled_pivot_multiplication
    (f : R →+* K) (Z : Matrix (ι ⊕ κ) ι R)
    (q : (ι ⊕ κ → K) →ₗ[K] A) (hs : Function.Surjective q)
    (hker : q.ker = (Z.map f).mulVecLin.range)
    (hδ : f ((Z.submatrix Sum.inl id).det) ≠ 0)
    (x : σ → A) (a : R) (M : σ → Matrix (ι ⊕ κ) (ι ⊕ κ) R)
    (hM : ∀ l, (Algebra.lmul K A (f a • x l)).comp q = q.comp ((M l).map f).mulVecLin) :
    ∃ b : Module.Basis κ K A, ∀ l,
      (f.mapMatrix (pivotMultiplicationMatrix Z (M l))) =
      LinearMap.toMatrix b b (Algebra.lmul K A (f ((Z.submatrix Sum.inl id).det * a) • x l)) := by
  classical
  let Z' := Z.map f
  let P' := (Z'.submatrix Sum.inl id).det
  have hP : P' = f ((Z.submatrix Sum.inl id).det) := by
    exact (f.map_det _).symm
  have hP₀ : P' ≠ 0 := hP.symm ▸ hδ
  let qr := q.comp (pivotRetain (R := K) (ι := ι) (κ := κ))
  let e : (κ → K) ≃ₗ[K] A :=
    LinearEquiv.ofBijective qr (pivotRetain_bijective_of_ker_eq_range Z' q hs hker hP₀)
  let b := (Pi.basisFun K κ).map e
  refine ⟨b,fun l ↦ ?_⟩
  let T := ((M l).map f).mulVecLin
  have hq : q.comp Z'.mulVecLin = 0 := LinearMap.range_le_ker_iff.mp hker.ge
  have h := pivotMultiplication_intertwines Z' q hq (f a • x l) T (hM l)
  have he (v : κ → K) : e v = qr v := rfl
  change (pivotMultiplicationMatrix Z (M l)).map f = _
  rw [pivotMultiplicationMatrix_map]
  apply Matrix.ext
  intro i j
  have hj := LinearMap.congr_fun h (Pi.single j 1)
  change P' • (f a • x l) * qr (Pi.single j 1) = qr (pivotMultiplication Z' T (Pi.single j 1)) at hj
  rw [smul_smul, hP, ← map_mul, ← pivotMultiplicationMatrix_mulVecLin] at hj
  have hb (j : κ) : b j = qr (Pi.single j 1) := by simp [b, he]
  have hcol : ((pivotMultiplicationMatrix Z' ((M l).map f)).mulVecLin (Pi.single j 1) : κ → K) =
      fun i ↦ pivotMultiplicationMatrix Z' ((M l).map f) i j := by
    simp [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    rfl
  rw [LinearMap.toMatrix_apply, hb]
  change _ = (b.repr ((f ((Z.submatrix Sum.inl id).det * a) • x l) * qr (Pi.single j 1))) i
  rw [hj,hcol]
  change _ = (b.repr (e _)) i
  simp [b]
  rfl

end GonalityDensity

#print axioms GonalityDensity.exists_basis_of_scaled_pivot_multiplication
