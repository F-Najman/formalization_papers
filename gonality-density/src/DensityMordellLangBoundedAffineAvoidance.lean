import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Small natural coefficients avoiding finitely many affine spaces -/

namespace GonalityDensity

open Finset MvPolynomial

/-- A nonzero polynomial over a characteristic-zero field is nonzero on a
natural tuple whose coordinate sum is at most its total degree. -/
theorem exists_nat_eval_ne_zero_sum_le_totalDegree {K σ : Type*}
    [Field K] [CharZero K] [Fintype σ] {P : MvPolynomial σ K} (hP : P ≠ 0) :
    ∃ x : σ → ℕ, (∑ i, x i) ≤ P.totalDegree ∧
      P.eval (fun i ↦ (x i : K)) ≠ 0 := by
  classical
  obtain ⟨t, ht, hmax⟩ := P.support.exists_max_image
    (fun d ↦ d.degree) (support_nonempty.mpr hP)
  have htot : P.totalDegree = t.degree :=
    le_antisymm (Finset.sup_le hmax) (le_totalDegree ht)
  let e : ℕ ↪ K := ⟨Nat.cast, Nat.cast_injective⟩
  let S (i : σ) := (Finset.range (t i + 1)).map e
  have hS (i : σ) : t i < (S i).card := by simp [S]
  obtain ⟨a, ha, haP⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero
    P t (mem_support_iff.mp ht) htot S hS
  have hx (i : σ) : ∃ x : ℕ, x ≤ t i ∧ e x = a i := by
    obtain ⟨x, hRange, he⟩ := Finset.mem_map.mp (ha i)
    exact ⟨x, Nat.lt_succ_iff.mp (Finset.mem_range.mp hRange), he⟩
  choose x hx he using hx
  refine ⟨x, ?_, ?_⟩
  · rw [htot, Finsupp.degree_eq_sum]
    exact Finset.sum_le_sum (fun i _ ↦ hx i)
  · have heq : (fun i ↦ (x i : K)) = a := funext he
    rw [heq]
    exact haP

/-- A proper affine subspace lies in the zero set of a nonzero polynomial of
degree at most one. This includes the empty affine subspace. -/
private theorem exists_linear_polynomial_vanishing_on_affineSubspace {K σ : Type*}
    [Field K] [Fintype σ] (V : AffineSubspace K (σ → K)) (hV : V ≠ ⊤) :
    ∃ P : MvPolynomial σ K, P ≠ 0 ∧ P.totalDegree ≤ 1 ∧
      ∀ x ∈ V, P.eval x = 0 := by
  classical
  by_cases hV' : (V : Set (σ → K)).Nonempty
  · obtain ⟨o, ho⟩ := hV'
    have hDir : V.direction < ⊤ :=
      lt_top_iff_ne_top.mpr (fun h ↦ hV ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨o, ho⟩).mp h))
    obtain ⟨f, hf, hKer⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hDir inferInstance
    let e (i : σ) : σ → K := Pi.single i 1
    let L : MvPolynomial σ K :=
      (∑ i, C (f (e i)) * X i) + C (-f o)
    have hEval (x : σ → K) : L.eval x = f x - f o := by
      have hBasis : (∑ i, x i • e i) = x := by
        ext j
        simp [e, Pi.single_apply, smul_eq_mul]
      have hfx : f x = ∑ i, x i * f (e i) := by
        calc
          _ = f (∑ i, x i • e i) := congrArg f hBasis.symm
          _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
      calc
        L.eval x = (∑ i, f (e i) * x i) - f o := by
          simp [L, sub_eq_add_neg]
        _ = f x - f o := by
          rw [hfx]
          congr 1
          exact Finset.sum_congr rfl (fun i _ ↦ mul_comm _ _)
    have hL : L ≠ 0 := by
      intro h
      apply hf
      apply LinearMap.ext
      intro x
      have hz := hEval (x + o)
      rw [h, map_zero, map_add, add_sub_cancel_right] at hz
      exact hz.symm
    refine ⟨L, hL, ?_, ?_⟩
    · apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · apply MvPolynomial.totalDegree_finsetSum_le
        intro i _
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      · simp
    · intro x hx
      have hdir : x - o ∈ V.direction := AffineSubspace.vsub_mem_direction hx ho
      have hzero : f (x - o) ∈ V.direction.map f := ⟨x - o, hdir, rfl⟩
      rw [hKer, Submodule.mem_bot, map_sub] at hzero
      exact (hEval x).trans hzero
  · refine ⟨1, one_ne_zero, by simp, ?_⟩
    intro x hx
    exact (hV' ⟨x, hx⟩).elim

/-- A finite family of proper affine subspaces can be avoided with
nonnegative integer coordinates whose sum is at most the family size. -/
theorem exists_nat_point_avoiding_affineSubspaces {K σ ι : Type*}
    [Field K] [CharZero K] [Fintype σ] [Fintype ι]
    (V : ι → AffineSubspace K (σ → K)) (hV : ∀ i, V i ≠ ⊤) :
    ∃ x : σ → ℕ, (∑ j, x j) ≤ Fintype.card ι ∧
      ∀ i, (fun j ↦ (x j : K)) ∉ V i := by
  classical
  choose F hF hDegree hVanish using
    (fun i ↦ exists_linear_polynomial_vanishing_on_affineSubspace (V i) (hV i))
  let P := ∏ i, F i
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hF i)
  have hDeg : P.totalDegree ≤ Fintype.card ι :=
    (totalDegree_finsetProd _ _).trans (by
      simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦ hDegree i))
  obtain ⟨x, hSum, hx⟩ := exists_nat_eval_ne_zero_sum_le_totalDegree hP
  refine ⟨x, hSum.trans hDeg, fun i hi ↦ hx ?_⟩
  change (MvPolynomial.eval (fun j ↦ (x j : K))) (∏ i, F i) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hVanish i _ hi)

end GonalityDensity

#print axioms GonalityDensity.exists_nat_eval_ne_zero_sum_le_totalDegree
#print axioms GonalityDensity.exists_nat_point_avoiding_affineSubspaces
