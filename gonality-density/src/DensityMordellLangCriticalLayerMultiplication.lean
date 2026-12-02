import DensityMordellLangCriticalLayerMinor
import DensityMordellLangMacaulayBounds
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Cramer numerators for multiplication on a finite generic fibre -/

namespace GonalityDensity

open MvPolynomial Finset Submodule Matrix

variable {k K σ ι : Type*} [Field k] [Field K] [Fintype σ] [Fintype ι] {r : ℕ}
    [Algebra (MvPolynomial (Fin r) k) K]

private theorem map_cramer_apply {R S J : Type*} [CommRing R] [CommRing S]
    [Fintype J] [DecidableEq J] (f : R →+* S) (B : Matrix J J R) (b : J → R) (i : J) :
    f (B.cramer b i) = (B.map f).cramer (f ∘ b) i := by
  rw [Matrix.cramer_apply, Matrix.cramer_apply, RingHom.map_det]
  congr 1
  ext j t
  by_cases h : t = i <;> simp [h]

private theorem cramer_mulVec {J : Type*} [Fintype J] [DecidableEq J]
    (B : Matrix J J K) (x : J → K) :
    B.cramer (B *ᵥ x) = B.det • x := by
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec]

/-- At the critical homogeneous layer, the original cuts give simultaneous
determinantal multiplication lifts on all low monomials, with one common
nonzero denominator. Each entry is itself a Macaulay determinant with only
one low-monomial column replaced by a single coordinate monomial. -/
theorem exists_criticalLayer_multiplication_lifts [DecidableEq ι] [DecidableEq σ]
    (F : ι → MvPolynomial (σ ⊕ Fin r) k) (d : ι → ℕ) (N : ℕ)
    (hd : ∀ i, (parameterFibreEquation (K := K) (F i)).totalDegree ≤ d i)
    (htop : ∀ p : MvPolynomial σ K, p.IsHomogeneous (N+1) →
      p ∈ Ideal.span (Set.range (fun i ↦ homogeneousComponent (d i)
        (parameterFibreEquation (K := K) (F i))))) :
    let R := MvPolynomial (Fin r) k
    let I := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K) (F i)))
    let B := criticalLowMonomials σ N
    let u (j : B) : MvPolynomial σ K ⧸ I := Ideal.Quotient.mk I (monomial j.val 1)
    ∃ (s : Finset (ι × (σ →₀ ℕ))) (row : (s ⊕ B) ↪ (σ →₀ ℕ)),
      (∀ t ∈ s, t.2.degree + d t.1 = N+1) ∧ s.card = (Fintype.card σ).multichoose (N+1) ∧
      (∀ j, (row j).degree ≤ N+1) ∧
      Submodule.span K (Set.range u) = ⊤ ∧
      let P : s ⊕ B → MvPolynomial (σ ⊕ Fin r) k := Sum.elim (fun t ↦ F t.val.1) (fun _ ↦ 1)
      let shift : s ⊕ B → σ →₀ ℕ := Sum.elim (fun t ↦ t.val.2) (fun j ↦ j.val)
      let δ := (macaulayMatrix P row shift).det
      let M (v : σ) (i j : B) : R :=
        (macaulayMatrix (Function.update P (.inr i) (X (.inl v))) row
          (Function.update shift (.inr i) j.val)).det
      algebraMap R K δ ≠ 0 ∧
        ∀ v j, algebraMap R K δ • (Ideal.Quotient.mk I (X v) * u j) =
          ∑ i : B, algebraMap R K (M v i j) • u i := by
  classical
  intro R I B u
  let f (i) := parameterFibreEquation (K := K) (F i)
  obtain ⟨s,hs,hli,hspan,hcard⟩ := exists_critical_columns f d (N+1) htop
  let c (t : s) := monomial t.val.2 1 * f t.val.1
  let lo (j : B) : MvPolynomial σ K := monomial j.val 1
  have red := criticalLayer_decomposition f d N hd s hs hspan
  have gen := lowMonomials_span_quotient_of_layer f N s red
  have hlo (j : B) : (lo j).totalDegree ≤ N :=
    (totalDegree_monomial_le _ _).trans ((mem_criticalLowMonomials _ _).mp j.property)
  have hc (t : s) : (c t).totalDegree ≤ N+1 := (totalDegree_mul _ _).trans
    ((Nat.add_le_add (totalDegree_monomial_le _ _) (hd _)).trans (hs _ t.property).le)
  have hcols : LinearIndependent K (Sum.elim c lo) := criticalLayer_joint_independent N c hli
  obtain ⟨row,hrow,hdet⟩ := exists_coefficient_minor_of_support (Sum.elim c lo) hcols
    {z | z.degree ≤ N+1} (by
      rintro (t | j) z hz
      · exact (le_totalDegree hz).trans (hc t)
      · exact (le_totalDegree hz).trans ((hlo j).trans (Nat.le_succ N)))
  refine ⟨s,row,hs,hcard,hrow,gen,?_⟩
  intro P shift δ M
  let T := macaulayMatrix P row shift
  let TK := T.map (algebraMap R K)
  have hTK (i j : s ⊕ B) : TK i j = (Sum.elim c lo j).coeff (row i) := by
    cases j with
    | inl t =>
      simp only [TK, T, macaulayMatrix, Matrix.map_apply, Matrix.of_apply, P, shift, Sum.elim_inl,
        c, f, parameterFibreEquation, ← coeff_map, map_mul, map_monomial, map_one]
      rfl
    | inr j =>
      simp [TK, T, macaulayMatrix, P, shift, lo, coeff_monomial, apply_ite]
  have hDelta : algebraMap R K δ ≠ 0 := by
    have hh : TK = Matrix.of (fun i j ↦ (Sum.elim c lo j).coeff (row i)) :=
      Matrix.ext hTK
    rw [show δ = T.det from rfl, RingHom.map_det]
    change TK.det ≠ 0
    rw [hh]
    exact hdet
  refine ⟨hDelta,?_⟩
  intro v j
  let b (i : s ⊕ B) : R := (monomial j.val 1 * (X v : MvPolynomial σ R)).coeff (row i)
  have hb (i : s ⊕ B) : algebraMap R K (b i) = (X v * lo j).coeff (row i) := by
    rw [show b i = (monomial j.val 1 * (X v : MvPolynomial σ R)).coeff (row i) from rfl,
      ← coeff_map, map_mul, map_monomial, map_one, map_X, mul_comm]
  have hM (i : B) : M v i j = T.cramer b (.inr i) := by
    rw [Matrix.cramer_apply]
    change (macaulayMatrix (Function.update P (.inr i) (X (.inl v))) row
      (Function.update shift (.inr i) j.val)).det = (T.updateCol (.inr i) b).det
    apply congrArg Matrix.det
    apply Matrix.ext
    intro a t
    by_cases h : t = .inr i
    · subst t
      simp [T, macaulayMatrix, b, MvPolynomial.sumAlgEquiv_X_inl]
    · simp [T, macaulayMatrix, b, h]
  obtain ⟨a,z,hrep⟩ := red (X v * lo j) ((totalDegree_mul _ _).trans
    (by simpa only [totalDegree_X, add_comm 1] using Nat.add_le_add_left (hlo j) 1))
  let x : s ⊕ B → K := Sum.elim a z
  have hx : TK *ᵥ x = (algebraMap R K) ∘ b := by
    funext g
    simp only [Function.comp_apply, hb, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hTK,
      x, Sum.elim_inl, Sum.elim_inr]
    have he := congrArg (fun q : MvPolynomial σ K ↦ q.coeff (row g)) hrep
    change (X v * lo j).coeff (row g) =
      ((∑ t, a t • c t) + ∑ t, z t • lo t).coeff (row g) at he
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at he
    rw [he]
    congr 1
    · exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
    · exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  have hnum (i : B) : algebraMap R K (M v i j) = algebraMap R K δ * z i := by
    rw [hM, map_cramer_apply, ← hx, cramer_mulVec]
    change TK.det * z i = _
    rw [show TK.det = algebraMap R K δ from (RingHom.map_det _ T).symm]
  let π := Ideal.Quotient.mkₐ K I
  have hc₀ (t : s) : π (c t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self t.val.1)))
  have he := congrArg π hrep
  change π (X v * lo j) = π ((∑ t, a t • c t) + ∑ t, z t • lo t) at he
  have he' : Ideal.Quotient.mk I (X v) * u j = ∑ t : B, z t • u t := by
    change π (X v) * π (lo j) = ∑ t : B, z t • π (lo t)
    simpa only [map_mul, map_add, map_sum, map_smul, hc₀, smul_zero, sum_const_zero, zero_add]
      using he
  simp only [he', smul_sum, hnum, mul_smul]

end GonalityDensity

#print axioms GonalityDensity.exists_criticalLayer_multiplication_lifts
