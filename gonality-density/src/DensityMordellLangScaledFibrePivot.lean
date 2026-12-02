import DensityMordellLangSeparatedFibreRoot
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Denominator-free multiplication after eliminating relation pivots -/

namespace GonalityDensity

open Matrix Polynomial

section Pivot

variable {R A ι κ : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Insert a vector of retained coefficients into the full coordinate list. -/
def pivotRetain : (κ → R) →ₗ[R] (ι ⊕ κ → R) where
  toFun := Sum.elim (fun _ => 0)
  map_add' x y := by funext j; cases j <;> simp
  map_smul' a x := by funext j; cases j <;> simp

/-- Eliminate the pivot rows and clear denominators by the determinant of their columns. -/
noncomputable def pivotReduction (Z : Matrix (ι ⊕ κ) ι R) :
    (ι ⊕ κ → R) →ₗ[R] (κ → R) :=
  (Z.submatrix Sum.inl id).det • LinearMap.funLeft R R Sum.inr -
    (Z.submatrix Sum.inr id).mulVecLin.comp
      ((Z.submatrix Sum.inl id).adjugate.mulVecLin.comp (LinearMap.funLeft R R Sum.inl))

/-- The denominator-free multiplication lift on the retained generators. -/
noncomputable def pivotMultiplication (Z : Matrix (ι ⊕ κ) ι R)
    (T : Module.End R (ι ⊕ κ → R)) : Module.End R (κ → R) :=
  (pivotReduction Z).comp (T.comp pivotRetain)

omit [Fintype κ] [DecidableEq κ] in
/-- The pivot reduction represents multiplication by the pivot determinant on any
quotient on which the selected columns are relations. -/
theorem pivotRetain_comp_reduction (Z : Matrix (ι ⊕ κ) ι R)
    (q : (ι ⊕ κ → R) →ₗ[R] A) (hq : q.comp Z.mulVecLin = 0) :
    (q.comp pivotRetain).comp (pivotReduction Z) = (Z.submatrix Sum.inl id).det • q := by
  apply LinearMap.ext
  intro v
  let P := Z.submatrix Sum.inl id
  let a := P.adjugate *ᵥ (v ∘ Sum.inl)
  have he : pivotRetain (pivotReduction Z v) = P.det • v - Z *ᵥ a := by
    funext j
    cases j with
    | inl i =>
      have hi : P *ᵥ a = P.det • (v ∘ Sum.inl) := by
        dsimp only [a]
        rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
      have h := congrFun hi i
      change 0 = P.det * v (.inl i) - (Z *ᵥ a) (.inl i)
      exact (sub_eq_zero.mpr h.symm).symm
    | inr j => rfl
  change q (pivotRetain (pivotReduction Z v)) = P.det • q v
  rw [he, map_sub, map_smul]
  have haz : q (Z *ᵥ a) = 0 := LinearMap.congr_fun hq a
  rw [haz, sub_zero]

omit [Fintype κ] [DecidableEq κ] in
/-- The reduced lift represents multiplication by the original element
times the pivot determinant. -/
theorem pivotMultiplication_intertwines (Z : Matrix (ι ⊕ κ) ι R)
    (q : (ι ⊕ κ → R) →ₗ[R] A) (hq : q.comp Z.mulVecLin = 0)
    (z : A) (T : Module.End R (ι ⊕ κ → R))
    (hT : (Algebra.lmul R A z).comp q = q.comp T) :
    (Algebra.lmul R A ((Z.submatrix Sum.inl id).det • z)).comp (q.comp pivotRetain) =
      (q.comp pivotRetain).comp (pivotMultiplication Z T) := by
  apply LinearMap.ext
  intro w
  have hu := LinearMap.congr_fun (pivotRetain_comp_reduction Z q hq) (T (pivotRetain w))
  have ht := LinearMap.congr_fun hT (pivotRetain w)
  let δ := (Z.submatrix Sum.inl id).det
  change z * q (pivotRetain w) = q (T (pivotRetain w)) at ht
  change q (pivotRetain (pivotReduction Z (T (pivotRetain w)))) =
    δ • q (T (pivotRetain w)) at hu
  change (δ • z) * q (pivotRetain w) = q (pivotRetain (pivotReduction Z (T (pivotRetain w))))
  rw [hu, ← ht, smul_mul_assoc]

omit [DecidableEq κ] in
/-- A scaled multiplication lift satisfies the scaled characteristic equation
after cancelling one factor of the pivot determinant. Neither the quotient
nor the image of the retained generators needs to be free. -/
theorem pivot_charpoly_annihilates (Z : Matrix (ι ⊕ κ) ι R)
    (q : (ι ⊕ κ → R) →ₗ[R] A) (hq : q.comp Z.mulVecLin = 0)
    (hs : Function.Surjective q) (z : A) (T : Module.End R (ι ⊕ κ → R))
    (hT : (Algebra.lmul R A z).comp q = q.comp T)
    (hreg : Function.Injective fun a : A => (Z.submatrix Sum.inl id).det • a) :
    aeval z ((pivotMultiplication Z T).charpoly.comp (C (Z.submatrix Sum.inl id).det * X)) = 0 := by
  let δ := (Z.submatrix Sum.inl id).det
  let B := pivotMultiplication Z T
  let qr := q.comp (pivotRetain (R := R) (ι := ι) (κ := κ))
  have hre : qr.comp (pivotReduction Z) = δ • q := pivotRetain_comp_reduction Z q hq
  have hB : (Algebra.lmul R A (δ • z)).comp qr = qr.comp B :=
    pivotMultiplication_intertwines Z q hq z T hT
  have hann := Module.End.aeval_comp_of_comp_eq hB B.charpoly
  rw [LinearMap.aeval_self_charpoly, LinearMap.comp_zero] at hann
  obtain ⟨v, hv⟩ := hs 1
  have hδv : qr (pivotReduction Z v) = δ • (1 : A) := by
    have h := LinearMap.congr_fun hre v
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, hv] using h
  have hz := LinearMap.congr_fun hann (pivotReduction Z v)
  rw [LinearMap.comp_apply, hδv, LinearMap.zero_apply, aeval_algHom_apply] at hz
  change aeval (δ • z) B.charpoly * (δ • (1 : A)) = 0 at hz
  rw [mul_smul_comm, mul_one] at hz
  have hzero : aeval (δ • z) B.charpoly = 0 := hreg (by simpa using hz)
  rw [Polynomial.aeval_comp]
  simpa [Algebra.smul_def, δ, B] using hzero

/-- The arithmetic matrix of the reduced lift, written as polynomials in the
original relation and multiplication matrix entries. -/
noncomputable def pivotMultiplicationMatrix (Z : Matrix (ι ⊕ κ) ι R)
    (T : Matrix (ι ⊕ κ) (ι ⊕ κ) R) : Matrix κ κ R :=
  (Z.submatrix Sum.inl id).det • T.submatrix Sum.inr Sum.inr -
    (Z.submatrix Sum.inr id) * (Z.submatrix Sum.inl id).adjugate *
      (T.submatrix Sum.inl Sum.inr)

omit [DecidableEq κ] in
theorem pivotMultiplicationMatrix_mulVecLin (Z : Matrix (ι ⊕ κ) ι R)
    (T : Matrix (ι ⊕ κ) (ι ⊕ κ) R) :
    (pivotMultiplicationMatrix Z T).mulVecLin = pivotMultiplication Z T.mulVecLin := by
  apply LinearMap.ext
  intro w
  have hblock (j : ι ⊕ κ) : (T *ᵥ pivotRetain w) j =
      ∑ i : κ, T j (Sum.inr i) * w i := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, pivotRetain]
  have hleft : (T *ᵥ pivotRetain w) ∘ Sum.inl = (T.submatrix Sum.inl Sum.inr) *ᵥ w :=
    funext (fun j => hblock (Sum.inl j)) 
  have hright : (T *ᵥ pivotRetain w) ∘ Sum.inr = (T.submatrix Sum.inr Sum.inr) *ᵥ w :=
    funext (fun j => hblock (Sum.inr j))
  change pivotMultiplicationMatrix Z T *ᵥ w = pivotReduction Z (T *ᵥ pivotRetain w)
  rw [pivotMultiplicationMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change _ = (Z.submatrix Sum.inl id).det • ((T *ᵥ pivotRetain w) ∘ Sum.inr) -
    (Z.submatrix Sum.inr id) *ᵥ ((Z.submatrix Sum.inl id).adjugate *ᵥ
      ((T *ᵥ pivotRetain w) ∘ Sum.inl))
  rw [hleft, hright]

/-- The denominator-free eliminant of a lifted coordinate for a selected pivot. -/
noncomputable def pivotEliminant (Z : Matrix (ι ⊕ κ) ι R)
    (T : Matrix (ι ⊕ κ) (ι ⊕ κ) R) : Polynomial R :=
  (pivotMultiplicationMatrix Z T).charpoly.comp (C (Z.submatrix Sum.inl id).det * X)

theorem pivotEliminant_eq_linear (Z : Matrix (ι ⊕ κ) ι R)
    (T : Matrix (ι ⊕ κ) (ι ⊕ κ) R) :
    pivotEliminant Z T =
      (pivotMultiplication Z T.mulVecLin).charpoly.comp (C (Z.submatrix Sum.inl id).det * X) := by
  rw [pivotEliminant, ← Matrix.charpoly_mulVecLin, pivotMultiplicationMatrix_mulVecLin]

theorem pivotEliminant_natDegree_le [Nontrivial R] (Z : Matrix (ι ⊕ κ) ι R)
    (T : Matrix (ι ⊕ κ) (ι ⊕ κ) R) :
    (pivotEliminant Z T).natDegree ≤ Fintype.card κ := by
  unfold pivotEliminant
  refine Polynomial.natDegree_comp_le.trans (mul_le_of_le_one_right (Nat.zero_le _) ?_) |>.trans ?_
  · simpa using (Polynomial.natDegree_mul_le (p := C (Z.submatrix Sum.inl id).det) (q := X))
  · exact (Matrix.charpoly_natDegree_eq_dim _).le

omit [Fintype κ] [DecidableEq κ] in
theorem pivotMultiplicationMatrix_map {S : Type*} [CommRing S] (f : R →+* S)
    (Z : Matrix (ι ⊕ κ) ι R) (T : Matrix (ι ⊕ κ) (ι ⊕ κ) R) :
    (pivotMultiplicationMatrix Z T).map f =
      pivotMultiplicationMatrix (Z.map f) (T.map f) := by
  have hdet : f (Z.submatrix Sum.inl id).det = ((Z.map f).submatrix Sum.inl id).det :=
    f.map_det _
  have hadj : ((Z.submatrix Sum.inl id).adjugate.map f) =
      ((Z.map f).submatrix Sum.inl id).adjugate :=
    f.map_adjugate _
  rw [pivotMultiplicationMatrix, Matrix.map_sub f (map_sub f), Matrix.map_mul, Matrix.map_mul,
    pivotMultiplicationMatrix]
  congr 1
  · ext i j
    simp [Matrix.smul_apply, smul_eq_mul, hdet]
  · change ((Z.map f).submatrix Sum.inr id) * ((Z.submatrix Sum.inl id).adjugate.map f) *
      ((T.map f).submatrix Sum.inl Sum.inr) = _
    rw [hadj]

theorem pivotEliminant_map {S : Type*} [CommRing S] (f : R →+* S)
    (Z : Matrix (ι ⊕ κ) ι R) (T : Matrix (ι ⊕ κ) (ι ⊕ κ) R) :
    (pivotEliminant Z T).map f = pivotEliminant (Z.map f) (T.map f) := by
  have hdet : f (Z.submatrix Sum.inl id).det = ((Z.map f).submatrix Sum.inl id).det :=
    f.map_det _
  rw [pivotEliminant, Polynomial.map_comp, ← Matrix.charpoly_map, pivotMultiplicationMatrix_map,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, hdet, pivotEliminant]

/-- The extra scalar is the common denominator of the original lift. -/
noncomputable def pivotScaledEliminant (Z : Matrix (ι ⊕ κ) ι R)
    (T : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (d₀ : R) : Polynomial R :=
  (pivotEliminant Z T).comp (C d₀ * X)

theorem pivotScaledEliminant_map {S : Type*} [CommRing S] (f : R →+* S)
    (Z : Matrix (ι ⊕ κ) ι R) (T : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (d₀ : R) :
    (pivotScaledEliminant Z T d₀).map f =
      pivotScaledEliminant (Z.map f) (T.map f) (f d₀) := by
  simp only [pivotScaledEliminant, Polynomial.map_comp, pivotEliminant_map,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]

theorem pivotScaledEliminant_natDegree_le [Nontrivial R]
    (Z : Matrix (ι ⊕ κ) ι R) (T : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (d₀ : R) :
    (pivotScaledEliminant Z T d₀).natDegree ≤ Fintype.card κ := by
  refine Polynomial.natDegree_comp_le.trans (mul_le_of_le_one_right (Nat.zero_le _) ?_) |>.trans
    (pivotEliminant_natDegree_le Z T)
  simpa using (Polynomial.natDegree_mul_le (p := C d₀) (q := X))

/-- The denominator-free equation applies directly to a lift of scaled
multiplication, as produced by a common Cramer denominator. -/
theorem pivotScaledEliminant_annihilates (Z : Matrix (ι ⊕ κ) ι R)
    (q : (ι ⊕ κ → R) →ₗ[R] A) (hq : q.comp Z.mulVecLin = 0)
    (hs : Function.Surjective q) (z : A) (T : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (d₀ : R)
    (hT : (Algebra.lmul R A (d₀ • z)).comp q = q.comp T.mulVecLin)
    (hreg : Function.Injective fun a : A => (Z.submatrix Sum.inl id).det • a) :
    aeval z (pivotScaledEliminant Z T d₀) = 0 := by
  have h := pivot_charpoly_annihilates Z q hq hs (d₀ • z) T.mulVecLin hT hreg
  rw [← pivotEliminant_eq_linear] at h
  rw [pivotScaledEliminant, Polynomial.aeval_comp]
  simpa [Algebra.smul_def] using h

end Pivot

section Fibre

variable {k A ι κ : Type*} [Field k] [CommRing A] [Algebra k A]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- At the selected fibre, an invertible pivot from a basis of the whole
relation space identifies the retained coefficient space with the fibre. -/
theorem pivotRetain_bijective_of_ker_eq_range
    (Z : Matrix (ι ⊕ κ) ι k) (q : (ι ⊕ κ → k) →ₗ[k] A)
    (hs : Function.Surjective q) (hker : q.ker = Z.mulVecLin.range)
    (hδ : (Z.submatrix Sum.inl id).det ≠ 0) :
    Function.Bijective (q.comp (pivotRetain (R := k) (ι := ι) (κ := κ))) := by
  let P := Z.submatrix Sum.inl id
  let qr := q.comp (pivotRetain (R := k) (ι := ι) (κ := κ))
  have hq : q.comp Z.mulVecLin = 0 := LinearMap.range_le_ker_iff.mp hker.ge
  have hre := pivotRetain_comp_reduction Z q hq
  constructor
  · apply LinearMap.ker_eq_bot.1
    apply LinearMap.ker_eq_bot'.2
    intro w hw
    have hw' : pivotRetain w ∈ q.ker := hw
    rw [hker] at hw'
    obtain ⟨v, hv⟩ := hw'
    have hPv : P *ᵥ v = 0 := by
      funext i
      exact congrFun hv (Sum.inl i)
    have hz : P.det • v = 0 := by
      rw [← Matrix.one_mulVec v, ← Matrix.smul_mulVec, ← Matrix.adjugate_mul,
        ← Matrix.mulVec_mulVec, hPv, Matrix.mulVec_zero]
    have hv0 : v = 0 := (smul_eq_zero.mp hz).resolve_left hδ
    funext j
    have h := congrFun hv (Sum.inr j)
    simpa [hv0, pivotRetain] using h.symm
  · intro a
    obtain ⟨v, hv⟩ := hs (P.det⁻¹ • a)
    refine ⟨pivotReduction Z v, ?_⟩
    change qr (pivotReduction Z v) = a
    have h := LinearMap.congr_fun hre v
    change qr (pivotReduction Z v) = P.det • q v at h
    rw [h, hv, smul_smul, mul_inv_cancel₀ hδ, one_smul]

omit [DecidableEq κ] in
/-- Scaling by the nonzero pivot and substituting its scale into the
characteristic variable preserves the simple root of a separated branch. -/
theorem pivot_charpoly_simple_root
    [Module.Finite k A]
    (χ : A →ₐ[k] k) (p : Ideal A) [p.IsPrime]
    (hp : p = RingHom.ker χ.toRingHom)
    [Algebra.FormallyUnramified k (Localization.AtPrime p)]
    (Z : Matrix (ι ⊕ κ) ι k) (q : (ι ⊕ κ → k) →ₗ[k] A)
    (hs : Function.Surjective q) (hker : q.ker = Z.mulVecLin.range)
    (hδ : (Z.submatrix Sum.inl id).det ≠ 0)
    (z : A) (T : Module.End k (ι ⊕ κ → k))
    (hT : (Algebra.lmul k A z).comp q = q.comp T)
    (hsep : ∀ q : Ideal A, q.IsMaximal → q ≠ p →
      z - algebraMap k A (χ z) ∉ q) :
    let H := (pivotMultiplication Z T).charpoly.comp (C (Z.submatrix Sum.inl id).det * X)
    H.eval (χ z) = 0 ∧ H.derivative.eval (χ z) ≠ 0 := by
  let δ := (Z.submatrix Sum.inl id).det
  let B := pivotMultiplication Z T
  have hq : q.comp Z.mulVecLin = 0 := LinearMap.range_le_ker_iff.mp hker.ge
  let e := LinearEquiv.ofBijective _ (pivotRetain_bijective_of_ker_eq_range Z q hs hker hδ)
  have he : e.conj B = Algebra.lmul k A (δ • z) := by
    apply LinearMap.ext
    intro a
    have ha := LinearMap.congr_fun (pivotMultiplication_intertwines Z q hq z T hT) (e.symm a)
    change (Algebra.lmul k A (δ • z)) (e (e.symm a)) = e (B (e.symm a)) at ha
    rw [e.apply_symm_apply] at ha
    exact ha.symm
  have hsep' (r : Ideal A) (hr : r.IsMaximal) (hne : r ≠ p) :
      δ • z - algebraMap k A (χ (δ • z)) ∉ r := by
    intro hm
    have hsame : δ • z - algebraMap k A (χ (δ • z)) = δ • (z - algebraMap k A (χ z)) := by
      simp [Algebra.smul_def, mul_sub]
    rw [hsame] at hm
    have hmem := (r.restrictScalars k).smul_mem δ⁻¹ hm
    change δ⁻¹ • δ • (z - algebraMap k A (χ z)) ∈ r at hmem
    rw [smul_smul, inv_mul_cancel₀ hδ, one_smul] at hmem
    exact hsep r hr hne hmem
  obtain ⟨h0, hn⟩ := fibre_charpoly_simple_root_derivative χ p hp (δ • z) hsep'
  have hchar : B.charpoly = (Algebra.lmul k A (δ • z)).charpoly := by
    rw [← he, e.charpoly_conj]
  have hχ : χ (δ • z) = δ * χ z := by simp
  change (B.charpoly.comp (C δ * X)).eval (χ z) = 0 ∧
    (B.charpoly.comp (C δ * X)).derivative.eval (χ z) ≠ 0
  rw [hchar]
  constructor
  · simpa [eval_comp, hχ] using h0
  · have hδ' : δ ≠ 0 := hδ
    simpa [derivative_comp, eval_comp, hχ, hδ'] using hn

/-- Nonzero Cramer and relation pivots preserve the simple root. -/
theorem pivotScaledEliminant_simple_root [Module.Finite k A]
    (χ : A →ₐ[k] k) (p : Ideal A) [p.IsPrime]
    (hp : p = RingHom.ker χ.toRingHom)
    [Algebra.FormallyUnramified k (Localization.AtPrime p)]
    (Z : Matrix (ι ⊕ κ) ι k) (q : (ι ⊕ κ → k) →ₗ[k] A)
    (hs : Function.Surjective q) (hker : q.ker = Z.mulVecLin.range)
    (hδ : (Z.submatrix Sum.inl id).det ≠ 0)
    (z : A) (T : Matrix (ι ⊕ κ) (ι ⊕ κ) k) (d₀ : k) (hd₀ : d₀ ≠ 0)
    (hT : (Algebra.lmul k A (d₀ • z)).comp q = q.comp T.mulVecLin)
    (hsep : ∀ q : Ideal A, q.IsMaximal → q ≠ p →
      z - algebraMap k A (χ z) ∉ q) :
    let H := pivotScaledEliminant Z T d₀
    H.eval (χ z) = 0 ∧ H.derivative.eval (χ z) ≠ 0 := by
  have hsep' (r : Ideal A) (hr : r.IsMaximal) (hne : r ≠ p) :
      d₀ • z - algebraMap k A (χ (d₀ • z)) ∉ r := by
    intro hm
    have hsame : d₀ • z - algebraMap k A (χ (d₀ • z)) =
        d₀ • (z - algebraMap k A (χ z)) := by simp [Algebra.smul_def, mul_sub]
    rw [hsame] at hm
    have hmem := (r.restrictScalars k).smul_mem d₀⁻¹ hm
    change d₀⁻¹ • d₀ • (z - algebraMap k A (χ z)) ∈ r at hmem
    rw [smul_smul, inv_mul_cancel₀ hd₀, one_smul] at hmem
    exact hsep r hr hne hmem
  have h := pivot_charpoly_simple_root χ p hp Z q hs hker hδ (d₀ • z) T.mulVecLin hT hsep'
  dsimp only at h
  rw [← pivotEliminant_eq_linear] at h
  rcases h with ⟨h0, hn⟩
  have hχ : χ (d₀ • z) = d₀ * χ z := by simp
  constructor
  · simpa [pivotScaledEliminant, eval_comp, hχ] using h0
  · simpa [pivotScaledEliminant, derivative_comp, eval_comp, hχ, hd₀] using hn

end Fibre

/-- The arithmetic equation over the base remains an equation with a simple
root in the selected nonflat fibre. The domain assumption cancels the pivot
in the base equation, while exactness is required only on the chosen fibre. -/
theorem pivotScaledEliminant_annihilates_and_specializes
    {R k A F ι κ : Type*} [CommRing R] [Field k] [Algebra R k]
    [CommRing A] [IsDomain A] [Algebra R A]
    [CommRing F] [Algebra k F] [Module.Finite k F]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hinj : Function.Injective (algebraMap R A))
    (Z : Matrix (ι ⊕ κ) ι R) (T : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (d : R)
    (q : (ι ⊕ κ → R) →ₗ[R] A) (hq : q.comp Z.mulVecLin = 0)
    (hs : Function.Surjective q) (z : A)
    (hT : (Algebra.lmul R A (d • z)).comp q = q.comp T.mulVecLin)
    (q₀ : (ι ⊕ κ → k) →ₗ[k] F) (hs₀ : Function.Surjective q₀)
    (hker : q₀.ker = (Z.map (algebraMap R k)).mulVecLin.range)
    (hδ : ((Z.map (algebraMap R k)).submatrix Sum.inl id).det ≠ 0)
    (hd : algebraMap R k d ≠ 0)
    (z₀ : F)
    (hT₀ : (Algebra.lmul k F ((algebraMap R k d) • z₀)).comp q₀ =
      q₀.comp (T.map (algebraMap R k)).mulVecLin)
    (χ : F →ₐ[k] k) (p : Ideal F) [p.IsPrime]
    (hp : p = RingHom.ker χ.toRingHom)
    [Algebra.FormallyUnramified k (Localization.AtPrime p)]
    (hsep : ∀ q : Ideal F, q.IsMaximal → q ≠ p →
      z₀ - algebraMap k F (χ z₀) ∉ q) :
    let H := pivotScaledEliminant Z T d
    let H₀ := H.map (algebraMap R k)
    aeval z H = 0 ∧ H₀.eval (χ z₀) = 0 ∧ H₀.derivative.eval (χ z₀) ≠ 0 := by
  dsimp only
  constructor
  · have hδ₁ : (Z.submatrix Sum.inl id).det ≠ 0 := by
      intro h
      exact hδ (by
        change ((algebraMap R k).mapMatrix (Z.submatrix Sum.inl id)).det = 0
        rw [← RingHom.map_det, h, map_zero])
    have hreg : Function.Injective fun a : A => (Z.submatrix Sum.inl id).det • a := by
      intro a b hab
      simp only [Algebra.smul_def] at hab
      exact mul_left_cancel₀ (fun h => hδ₁ (hinj (h.trans (map_zero _).symm))) hab
    exact pivotScaledEliminant_annihilates Z q hq hs z T d hT hreg
  · rw [pivotScaledEliminant_map]
    exact pivotScaledEliminant_simple_root χ p hp _ q₀ hs₀ hker hδ z₀ _ _ hd hT₀ hsep

#print axioms pivotRetain_comp_reduction
#print axioms pivot_charpoly_annihilates
#print axioms pivot_charpoly_simple_root
#print axioms pivotScaledEliminant_annihilates
#print axioms pivotScaledEliminant_simple_root
#print axioms pivotScaledEliminant_annihilates_and_specializes

end GonalityDensity
