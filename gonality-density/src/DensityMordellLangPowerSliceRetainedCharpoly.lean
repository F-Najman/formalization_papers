import DensityMordellLangPowerSliceRank
import DensityMordellLangPowerSliceCharpoly

/-! # The retained-coordinate polynomial of the actual power-cover quotient -/

namespace GonalityDensity

open MvPolynomial Finset Module
open scoped Polynomial TensorProduct

variable {k σ τ : Type*} [Field k] [Fintype σ] [DecidableEq σ] [Infinite k]

set_option maxHeartbeats 650000 in
/-- The retained-coordinate polynomial from the power-cover monomial basis. This form applies
to both a cut quotient and a tensor product over the original coordinate ring. -/
theorem charpoly_lmul_of_powerSliceBasis (e : σ ≃ τ) {a : σ → ℕ} (ha : ∀ i, 0 < a i)
    {A B : Type*} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Module.Finite k A] [Module.Finite k B] (φ : MvPolynomial τ k →+* B)
    (b₀ : Module.Basis (∀ i, Fin (a i)) A B)
    (hb₀ : ∀ u, b₀ u = φ (monomial (Finsupp.domCongr e (powerSliceResidue u)) 1))
    (v : σ) (x : A) (hz : φ (X (e v)) ^ a v = algebraMap A B x) :
    (Algebra.lmul k B (φ (X (e v)))).charpoly =
      ((Algebra.lmul k A x).charpoly.comp ((Polynomial.X : k[X]) ^ a v)) ^
        (∏ i : {i // i ≠ v}, a i) := by
  classical
  let z : B := φ (X (e v))
  let ρ := ∀ i : {i // i ≠ v}, Fin (a i)
  let E : (∀ i, Fin (a i)) ≃ (ρ × Fin (a v)) :=
    (Equiv.piSplitAt v (fun i ↦ Fin (a i))).trans (Equiv.prodComm _ _)
  let b := b₀.reindex E
  let : Module.Free A B := Module.Free.of_basis b
  let : Module.Finite A B := Module.Finite.of_basis b
  let zeroV : Fin (a v) := ⟨0,ha v⟩
  have hEval (j : ρ) (i : Fin (a v)) : E.symm (j,i) v = i :=
    congrArg Prod.snd (E.apply_symm_apply (j,i))
  have hExp (j : ρ) (i : Fin (a v)) :
      Finsupp.domCongr e (powerSliceResidue (E.symm (j,i))) =
        Finsupp.domCongr e (powerSliceResidue (E.symm (j,zeroV))) +
          Finsupp.single (e v) i.val := by
    ext t
    obtain ⟨t,rfl⟩ := e.surjective t
    change Finsupp.equivMapDomain e (powerSliceResidue _) (e t) =
      Finsupp.equivMapDomain e (powerSliceResidue _) (e t) + Finsupp.single (e v) i.val (e t)
    simp only [Finsupp.equivMapDomain_apply, powerSliceResidue_apply]
    by_cases h : t = v
    · subst t
      rw [e.symm_apply_apply, hEval, hEval]
      simp [zeroV]
    · simp [E, Equiv.piSplitAt, h]
  have hb (j : ρ) (i : Fin (a v)) : b (j,i) = b (j,zeroV) * z ^ i.val := by
    simp only [b, Module.Basis.reindex_apply, hb₀]
    change φ (monomial (Finsupp.domCongr e (powerSliceResidue (E.symm (j,i)))) 1) =
      φ (monomial (Finsupp.domCongr e (powerSliceResidue (E.symm (j,zeroV)))) 1) *
        (φ (X (e v))) ^ i.val
    rw [← map_pow, ← map_mul, X_pow_eq_monomial, monomial_mul_monomial, mul_one, hExp]
  have hRel := relative_charpoly_lmul_of_root_blocks (ha v) z x hz b hb
  have hCard : Fintype.card ρ = ∏ i : {i // i ≠ v}, a i := by
    simp [ρ,Fintype.card_pi]
  simpa only [hCard] using
    charpoly_lmul_of_relative_root_polynomial (K := k) z x (a v) (Fintype.card ρ) hRel

set_option maxHeartbeats 600000 in
/-- In the actual coordinatewise power cover the retained coordinate has the original
characteristic polynomial evaluated at its power, repeated for each choice of the other
coordinate remainders. -/
theorem charpoly_lmul_powerSliceQuotient_X (e : σ ≃ τ) {a : σ → ℕ} (ha : ∀ i, 0 < a i)
    (I : Ideal (MvPolynomial σ k)) [Module.Finite k (MvPolynomial σ k ⧸ I)] (v : σ) :
    letI := powerSliceAlgebra (k := k) e a
    let J := I.map (algebraMap (MvPolynomial σ k) (MvPolynomial τ k))
    let A := MvPolynomial σ k ⧸ I
    let B := MvPolynomial τ k ⧸ J
    letI := (powerSlice_quotient_finite_finrank e ha I).1
    (Algebra.lmul k B (Ideal.Quotient.mk J (X (e v)))).charpoly =
      ((Algebra.lmul k A (Ideal.Quotient.mk I (X v))).charpoly.comp
        ((Polynomial.X : k[X]) ^ a v)) ^ (∏ i : {i // i ≠ v}, a i) := by
  classical
  let := powerSliceAlgebra (k := k) e a
  intro J A B
  let : Module.Finite k B := (powerSlice_quotient_finite_finrank e ha I).1
  let : IsScalarTower k A B := powerSlice_quotient_scalarTower e a I
  exact charpoly_lmul_of_powerSliceBasis (k := k) e ha (Ideal.Quotient.mk J)
    (powerSliceQuotientBasis e ha I) (powerSliceQuotientBasis_apply e ha I)
    v (Ideal.Quotient.mk I (X v)) (powerSlice_quotient_algebraMap_X e a I v).symm

set_option maxHeartbeats 650000 in
/-- The retained-coordinate polynomial after pulling back any finite algebra over the
original coordinate ring. The finite algebra can in particular be a local fibre factor. -/
theorem charpoly_lmul_powerSliceTensor_X (e : σ ≃ τ) {a : σ → ℕ} (ha : ∀ i, 0 < a i)
    (A : Type*) [CommRing A] [Algebra k A] [Module.Finite k A]
    [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A] (v : σ) :
    letI := powerSliceAlgebra (k := k) e a
    let B := A ⊗[MvPolynomial σ k] MvPolynomial τ k
    letI : Module.Finite k B :=
      Module.Finite.of_basis ((Module.finBasis k A).smulTower ((powerSliceBasis e ha).baseChange A))
    (Algebra.lmul k B (1 ⊗ₜ[MvPolynomial σ k] (X (e v) : MvPolynomial τ k))).charpoly =
      ((Algebra.lmul k A (algebraMap (MvPolynomial σ k) A (X v))).charpoly.comp
        ((Polynomial.X : k[X]) ^ a v)) ^ (∏ i : {i // i ≠ v}, a i) := by
  classical
  let := powerSliceAlgebra (k := k) e a
  intro B
  let b := (powerSliceBasis (k := k) e ha).baseChange A
  let : Module.Finite k B := Module.Finite.of_basis ((Module.finBasis k A).smulTower b)
  let R := MvPolynomial σ k
  let T := MvPolynomial τ k
  let φ : T →ₐ[R] B := Algebra.TensorProduct.includeRight
  apply charpoly_lmul_of_powerSliceBasis (k := k) e ha φ.toRingHom b
  · intro u
    change (powerSliceBasis (k := k) e ha).baseChange A u = 1 ⊗ₜ[R] _
    rw [Module.Basis.baseChange_apply, powerSliceBasis_apply]
  · rw [← map_pow]
    have hX : (X (e v) : T) ^ a v = algebraMap R T (X v) :=
      (powerSliceHom_X e a v).symm
    rw [hX]
    exact (DFunLike.congr_fun
      (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
        (R := R) (A := A) (B := T)) (X v)).symm

end GonalityDensity

#print axioms GonalityDensity.charpoly_lmul_of_powerSliceBasis
#print axioms GonalityDensity.charpoly_lmul_powerSliceQuotient_X
#print axioms GonalityDensity.charpoly_lmul_powerSliceTensor_X
