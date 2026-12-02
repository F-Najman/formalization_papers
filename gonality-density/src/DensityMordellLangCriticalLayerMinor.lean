import DensityMordellLangCriticalLayer
import DensityMordellLangWholeFibreEliminant
import DensityMordellLangSurjectiveBorderPencil
import DensityMordellLangRegularHilbertCutoff

/-! # A bounded Macaulay determinant for the whole affine fibre -/

namespace GonalityDensity

open MvPolynomial Finset Submodule
open scoped Polynomial

variable {k K σ ι : Type*} [Field k] [Field K] [Fintype σ] [Fintype ι] {r : ℕ}
    [Algebra (MvPolynomial (Fin r) k) K]

/-- At a degree where the highest forms generate the whole layer, the Macaulay
pencil has exactly one original-cut column per monomial of that degree.
The remaining columns are the retained-coordinate graph times all lower monomials. -/
theorem exists_criticalLayer_minor [DecidableEq ι] [DecidableEq σ]
    (F : ι → MvPolynomial (σ ⊕ Fin r) k) (v : σ) (d : ι → ℕ) (N : ℕ)
    (hd : ∀ i, (parameterFibreEquation (K := K) (F i)).totalDegree ≤ d i)
    (htop : ∀ p : MvPolynomial σ K, p.IsHomogeneous (N+1) →
      p ∈ Ideal.span (Set.range (fun i ↦ homogeneousComponent (d i)
        (parameterFibreEquation (K := K) (F i))))) :
    let f (i) := parameterFibreEquation (K := K) (F i)
    let I := Ideal.span (Set.range f)
    let A := MvPolynomial σ K ⧸ I
    let B := criticalLowMonomials σ N
    ∃ h : Module.Finite K A, letI := h
      ∃ (s : Finset (ι × (σ →₀ ℕ))) (row : (s ⊕ B) ↪ (σ →₀ ℕ)),
        (∀ t ∈ s, t.2.degree + d t.1 = N+1) ∧ s.card = (Fintype.card σ).multichoose (N+1) ∧
        (∀ j, (row j).degree ≤ N+1) ∧
        let P := projectionColumnEquations F v s B
        let D := (macaulayMatrix P row (Sum.elim (fun t : s ↦ t.val.2) (fun j : B ↦ j.val))).det
        D ≠ 0 ∧ (Algebra.lsmul K K A (Ideal.Quotient.mk I (X v))).charpoly ∣ normVariableMap (K := K) D := by
  classical
  intro f I A B
  obtain ⟨s,hs,hli,hspan,hcard⟩ := exists_critical_columns f d (N+1) htop
  let c (t : s) := monomial t.val.2 1 * f t.val.1
  let u (j : B) : MvPolynomial σ K := monomial j.val 1
  have red := criticalLayer_decomposition f d N hd s hs hspan
  have gen := lowMonomials_span_quotient_of_layer f N s red
  let π := Ideal.Quotient.mkₐ K I
  have hfin : Module.Finite K A := Module.Finite.of_surjective
    (Fintype.linearCombination K (fun j : B ↦ π (u j)))
    (LinearMap.range_eq_top.mp ((Fintype.range_linearCombination _ _).trans gen))
  let : Module.Finite K A := hfin
  have hu (j : B) : (u j).totalDegree ≤ N :=
    (totalDegree_monomial_le _ _).trans ((mem_criticalLowMonomials _ _).mp j.property)
  have hc (t : s) : (c t).totalDegree ≤ N+1 := (totalDegree_mul _ _).trans
    ((Nat.add_le_add (totalDegree_monomial_le _ _) (hd _)).trans (hs _ t.property).le)
  have hcols : LinearIndependent K (Sum.elim c u) := criticalLayer_joint_independent N c hli
  obtain ⟨row,hrow,hdet⟩ := exists_coefficient_minor_of_support (Sum.elim c u) hcols
    {z | z.degree ≤ N+1} (by
      rintro (t | j) z hz
      · exact (le_totalDegree hz).trans (hc t)
      · exact (le_totalDegree hz).trans ((hu j).trans (Nat.le_succ N)))
  refine ⟨hfin,s,row,hs,hcard,hrow,?_⟩
  let L := Matrix.of fun (i : s ⊕ B) (t : s) ↦ (c t).coeff (row i)
  let U := Matrix.of fun (i : s ⊕ B) (j : B) ↦ (u j).coeff (row i)
  let V := Matrix.of fun (i : s ⊕ B) (j : B) ↦ (X v * u j).coeff (row i)
  have hL : (Matrix.fromCols L U).det ≠ 0 := by
    have heq : Matrix.fromCols L U = Matrix.of (fun i j ↦ (Sum.elim c u j).coeff (row i)) := by
      ext i (j | j) <;> rfl
    rwa [heq]
  have hrep (j : B) := red (X v * u j) ((totalDegree_mul _ _).trans
    (by simpa only [totalDegree_X, add_comm 1] using Nat.add_le_add_left (hu j) 1))
  choose a b hab using hrep
  let Q : Matrix s B K := Matrix.of (fun t j ↦ a j t)
  let M : Matrix B B K := Matrix.of (fun i j ↦ b j i)
  have hV : V = L*Q + U*M := by
    ext i j
    have he := congrArg (fun p : MvPolynomial σ K ↦ p.coeff (row i)) (hab j)
    change (X v * u j).coeff (row i) = ((∑ t, a j t • c t) + ∑ t, b j t • u t).coeff (row i) at he
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at he
    change (X v * u j).coeff (row i) =
      ∑ t : s, (c t).coeff (row i) * a j t + ∑ t : B, (u t).coeff (row i) * b j t
    simpa only [mul_comm] using he
  let x := π (X v)
  have hc₀ (t : s) : π (c t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self t.val.1)))
  have hM (j : B) : Algebra.lsmul K K A x (π (u j)) = ∑ t : B, M t j • π (u t) := by
    have he := congrArg π (hab j)
    change π (X v * u j) = π ((∑ t, a j t • c t) + ∑ t, b j t • u t) at he
    change π (X v) * π (u j) = ∑ t : B, b j t • π (u t)
    simpa only [map_mul, map_add, map_sum, map_smul, hc₀, smul_zero, sum_const_zero, zero_add]
      using he
  have h := macaulay_pencil_det_ne_zero_and_charpoly_dvd_of_spanning L U V Q M hV hL
    (Algebra.lsmul K K A x) (fun j : B ↦ π (u j)) gen hM
  intro P D
  let ψ := normVariableMap (k := k) (K := K) (n := r)
  have he : ψ D = (Matrix.fromCols (L.map Polynomial.C)
      ((Polynomial.X : K[X]) • U.map Polynomial.C - V.map Polynomial.C)).det := by
    change ψ (macaulayMatrix P row _).det = _
    rw [ψ.map_det, RingHom.mapMatrix_apply, projectionColumns_map (K := K) F v s B row]
  exact ⟨fun hz ↦ h.1 (he.symm.trans (hz ▸ map_zero ψ)), he ▸ h.2⟩

end GonalityDensity

#print axioms GonalityDensity.exists_criticalLayer_minor
