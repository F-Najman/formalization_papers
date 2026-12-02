import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularSequence
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.PowerSeries.InvOneSubPow
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum

/-! # The degree cutoff for a homogeneous regular sequence -/

namespace GonalityDensity

open TauCeti.GradedAlgebra
open scoped BigOperators

/-- In a polynomial ring in `n` variables over a field, the ideal of a homogeneous weakly
regular sequence of length `n` contains every form above the sum of its degrees minus one
per generator. -/
theorem mem_span_of_isHomogeneous_of_regularSequence
    {k : Type*} [Field k] {n : ℕ} (top : Fin n → MvPolynomial (Fin n) k)
    (d : Fin n → ℕ) (hhom : ∀ i, (top i).IsHomogeneous (d i))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) k) (List.ofFn top))
    {m : ℕ} {p : MvPolynomial (Fin n) k} (hp : p.IsHomogeneous m)
    (hm : (∑ i, (d i - 1)) < m) :
    p ∈ Ideal.span (Set.range top) := by
  classical
  let A := MvPolynomial.homogeneousSubmodule (Fin n) k
  let : GradedAlgebra A := MvPolynomial.gradedAlgebra (R := k) (σ := Fin n)
  let (j : ℕ) : Module.Finite k (A j) := TauCeti.homogeneousSubmodule_moduleFinite j
  let fs := List.ofFn (fun i ↦ (top i, d i))
  have hfst : fs.map Prod.fst = List.ofFn top := by simp [fs, Function.comp_def]
  have hfs : ∀ q ∈ fs, q.1 ∈ A q.2 := by
    intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact hhom i
  have hideal : Ideal.ofList (List.ofFn top) = Ideal.span (Set.range top) := by
    unfold Ideal.ofList
    congr 1
    ext x
    exact List.mem_ofFn' top x
  have hseries := mk_finrank_quotientPiece_of_isWeaklyRegular
    (S := ℤ) A fs hfs (hfst ▸ hreg)
  rw [hfst, hideal] at hseries
  have hbase :
      PowerSeries.mk (fun j ↦ (Module.finrank k (A j) : ℤ)) =
        (PowerSeries.invOneSubPow ℤ n : PowerSeries ℤ) := by
    simp only [A, TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin]
    exact PowerSeries.mk_multichoose_eq_invOneSubPow ℤ n
  let g (i : Fin n) : Polynomial ℤ := ∑ j ∈ Finset.range (d i), Polynomial.X ^ j
  let e := Polynomial.coeToPowerSeries.ringHom (R := ℤ)
  have hgeom (i : Fin n) :
      1 - (PowerSeries.X : PowerSeries ℤ) ^ d i = e (g i) * (1 - PowerSeries.X) := by
    simp only [g, map_sum, map_pow, e, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    exact (geom_sum_mul_neg PowerSeries.X (d i)).symm
  have hprod :
      (fs.map (fun q ↦ (1 - PowerSeries.X ^ q.2 : PowerSeries ℤ))).prod =
        e (∏ i, g i) * (1 - PowerSeries.X) ^ n := by
    simp only [fs, List.map_ofFn, Function.comp_def, List.prod_ofFn, hgeom,
      Finset.prod_mul_distrib, map_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hbase, hprod] at hseries
  have hcancel :
      (PowerSeries.invOneSubPow ℤ n : PowerSeries ℤ) * (1 - PowerSeries.X) ^ n = 1 := by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    exact (PowerSeries.invOneSubPow ℤ n).val_inv
  rw [mul_left_comm, hcancel, mul_one] at hseries
  have hcoeff := congrArg (PowerSeries.coeff m) hseries
  change PowerSeries.coeff m _ = PowerSeries.coeff m ((∏ i, g i : Polynomial ℤ) :
    PowerSeries ℤ) at hcoeff
  rw [PowerSeries.coeff_mk, Polynomial.coeff_coe] at hcoeff
  have hdeg (i : Fin n) : (g i).natDegree ≤ d i - 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    rw [Polynomial.natDegree_X_pow]
    exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
  have hdegprod : (∏ i, g i).natDegree ≤ ∑ i, (d i - 1) :=
    (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hdeg i)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdegprod.trans_lt hm)] at hcoeff
  have hdim : Module.finrank k (quotientPiece A (Ideal.span (Set.range top)) m) = 0 := by
    exact_mod_cast hcoeff
  exact (quotientPiece_eq_bot_iff A _).mp
    (Submodule.subsingleton_iff_eq_bot.mp (Module.finrank_zero_iff.mp hdim)) p hp

end GonalityDensity

#print axioms GonalityDensity.mem_span_of_isHomogeneous_of_regularSequence
