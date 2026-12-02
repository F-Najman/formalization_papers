import DensityMordellLangArithmeticResultant
import DensityMordellLangPrimitiveProjection
import TauCeti.Data.Finsupp.MapDomain
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Weighted degrees and coefficient heights of Macaulay minors -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues
open scoped Nat

variable {k σ τ N : Type*} [Field k]

/-- Row `i` extracts a fibre monomial. Column `j` is the specified
monomial multiple of the input equation `P j`. The parameter variables
remain indeterminate. Equations may occur in multiple columns. -/
noncomputable def macaulayMatrix (P : N → MvPolynomial (σ ⊕ τ) k)
    (row shift : N → σ →₀ ℕ) : Matrix N N (MvPolynomial τ k) :=
  Matrix.of fun i j ↦
    (monomial (shift j) 1 * sumAlgEquiv k σ τ (P j)).coeff (row i)

private theorem macaulay_entry_coeff (P : N → MvPolynomial (σ ⊕ τ) k)
    (row shift : N → σ →₀ ℕ) (i j : N) (a : τ →₀ ℕ) :
    ((macaulayMatrix P row shift) i j).coeff a =
      if shift j ≤ row i then (P j).coeff (((row i - shift j).sumElim a)) else 0 := by
  classical
  simp only [macaulayMatrix, Matrix.of_apply, coeff_monomial_mul', one_mul]
  split_ifs
  · change ((AddMonoidAlgebra.domCongr k k Finsupp.sumFinsuppAddEquivProdFinsupp (P j)).coeff
        (row i - shift j, a)) = _
    rw [AddMonoidAlgebra.coeff_domCongr]
    rfl
  · simp

private theorem macaulay_entry_degree (P : N → MvPolynomial (σ ⊕ τ) k)
    (row shift : N → σ →₀ ℕ) (u : σ → ℕ) (w : τ → ℕ)
    (i j : N) (hn : macaulayMatrix P row shift i j ≠ 0) :
    (macaulayMatrix P row shift i j).weightedTotalDegree w + Finsupp.weight u (row i) ≤
      (P j).weightedTotalDegree (Sum.elim u w) + Finsupp.weight u (shift j) := by
  classical
  let A := macaulayMatrix P row shift
  obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup _ (MvPolynomial.support_nonempty.mpr hn)
    (Finsupp.weight w)
  have hc := MvPolynomial.mem_support_iff.mp ha
  rw [macaulay_entry_coeff] at hc
  split_ifs at hc with h
  · have hb := le_weightedTotalDegree (Sum.elim u w) (MvPolynomial.mem_support_iff.mpr hc)
    rw [Finsupp.sumElim_eq_add, map_add, Finsupp.weight_mapDomain, Finsupp.weight_mapDomain] at hb
    change Finsupp.weight u (row i - shift j) + Finsupp.weight w a ≤ _ at hb
    have hr := congrArg (Finsupp.weight u) (tsub_add_cancel_of_le h)
    rw [map_add] at hr
    change (A i j).support.sup (Finsupp.weight w) + _ ≤ _
    rw [hmax]
    omega
  · exact (hc rfl).elim

theorem weighted_degree_prod {ι : Type*} (w : τ → ℕ)
    (s : Finset ι) (f : ι → MvPolynomial τ k) :
    (∏ i ∈ s, f i).weightedTotalDegree w ≤ ∑ i ∈ s, (f i).weightedTotalDegree w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedTotalDegree]
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (weightedTotalDegree_mul_le w _ _).trans (Nat.add_le_add_left ih _)

variable [Fintype N] [DecidableEq N]

/-- The row monomial weights cancel once across every nonzero determinant
term. Choosing indicator weights gives separate bounds for every block. -/
theorem macaulay_det_weighted_degree (P : N → MvPolynomial (σ ⊕ τ) k)
    (row shift : N → σ →₀ ℕ) (u : σ → ℕ) (w : τ → ℕ) :
    (macaulayMatrix P row shift).det.weightedTotalDegree w ≤
      (∑ j, ((P j).weightedTotalDegree (Sum.elim u w) + Finsupp.weight u (shift j))) -
        ∑ i, Finsupp.weight u (row i) := by
  classical
  let A := macaulayMatrix P row shift
  rw [Matrix.det_apply, weightedTotalDegree]
  apply Finset.sup_le
  intro a ha
  obtain ⟨π, _, hπ⟩ := mem_biUnion.mp (MvPolynomial.support_sum ha)
  have ha' := MvPolynomial.support_smul hπ
  have hn : ∀ j, A (π j) j ≠ 0 := by
    intro j h
    have hh : (∏ l, A (π l) l) = 0 := Finset.prod_eq_zero (mem_univ j) h
    change a ∈ (∏ l, A (π l) l).support at ha'
    simp [hh] at ha'
  have hd := sum_le_sum (s := (univ : Finset N))
    (fun j _ ↦ macaulay_entry_degree P row shift u w (π j) j (hn j))
  rw [sum_add_distrib, show (∑ j, Finsupp.weight u (row (π j))) = ∑ j, Finsupp.weight u (row j)
    from Equiv.sum_comp π (fun j ↦ Finsupp.weight u (row j))] at hd
  have hprod := (le_weightedTotalDegree w ha').trans (weighted_degree_prod w univ (fun j ↦ A (π j) j))
  dsimp only [A] at hprod
  omega

/-- Partial degrees of the minor directly in terms of the column equations. -/
theorem macaulay_det_degreeOf (P : N → MvPolynomial (σ ⊕ τ) k)
    (row shift : N → σ →₀ ℕ) (j : τ) :
    (macaulayMatrix P row shift).det.degreeOf j ≤ ∑ l, (P l).degreeOf (.inr j) := by
  classical
  have hw : Sum.elim (0 : σ → ℕ) (Pi.single j (1 : ℕ)) = Pi.single (Sum.inr j) 1 := by
    funext x
    cases x <;> simp [Pi.single_apply]
  have h := macaulay_det_weighted_degree P row shift 0 (Pi.single j 1)
  have hz (v : σ →₀ ℕ) : Finsupp.weight (0 : σ → ℕ) v = 0 := by
    simp [Finsupp.weight]
  simpa [hw, weightedTotalDegree_piSingle, hz] using h

/-- Each column costs the height of its original equation once, regardless
of its monomial shift. No height of a multiplication matrix is an input. -/
theorem macaulay_det_logHeight [AdmissibleAbsValues k]
    (P : N → MvPolynomial (σ ⊕ τ) k) (hP : ∀ j, P j ≠ 0)
    (row shift : N → σ →₀ ℕ) :
    (macaulayMatrix P row shift).det.logHeight ≤ ∑ j, (P j).logHeight +
      totalWeight k *
        (Real.log (Fintype.card N)! + ∑ j, Real.log #(P j).support) := by
  classical
  apply logHeight_det_le_column_heights _ P hP (fun j ↦ #(P j).support)
    (fun j ↦ card_pos.mpr (MvPolynomial.support_nonempty.mpr (hP j)))
  · intro i j
    apply Finset.card_le_card_of_injOn (fun a ↦ (row i - shift j).sumElim a)
    · intro a ha
      have hh := MvPolynomial.mem_support_iff.mp ha
      rw [macaulay_entry_coeff] at hh
      split_ifs at hh
      · exact MvPolynomial.mem_support_iff.mpr hh
      · exact (hh rfl).elim
    · intro a _ b _ hab
      exact Finsupp.ext (fun v ↦ DFunLike.congr_fun hab (.inr v))
  · intro i j a
    by_cases h : ((macaulayMatrix P row shift) i j).coeff a = 0
    · exact Or.inl h
    · right
      rw [macaulay_entry_coeff] at h ⊢
      split_ifs at h ⊢
      · exact ⟨_, MvPolynomial.mem_support_iff.mpr h, rfl⟩
      · exact (h rfl).elim

omit [DecidableEq N] in
/-- Distinct fibre rows distribute the monomials of a single input
equation among disjoint entry supports in each column. -/
private theorem macaulay_column_support_sum
    (P : N → MvPolynomial (σ ⊕ τ) k) (row : N ↪ (σ →₀ ℕ)) (shift : N → σ →₀ ℕ) (j : N) :
    ∑ i, ((macaulayMatrix P row shift) i j).support.card ≤ (P j).support.card := by
  classical
  let A := macaulayMatrix P row shift
  let T := Sigma (fun i ↦ (A i j).support)
  let m (z : T) := (row z.1 - shift j).sumElim z.2.val
  have hentry (z : T) : shift j ≤ row z.1 ∧ m z ∈ (P j).support := by
    have hh := MvPolynomial.mem_support_iff.mp z.2.property
    change ((macaulayMatrix P row shift z.1 j).coeff z.2.val) ≠ 0 at hh
    rw [macaulay_entry_coeff] at hh
    split_ifs at hh with h
    · exact ⟨h, MvPolynomial.mem_support_iff.mpr hh⟩
    · exact (hh rfl).elim
  let e (z : T) : (P j).support := ⟨m z, (hentry z).2⟩
  have hinj : Function.Injective e := by
    rintro ⟨i, a⟩ ⟨l, b⟩ he
    have h := congrArg Subtype.val he
    have hleft : row i - shift j = row l - shift j :=
      Finsupp.ext (fun v ↦ DFunLike.congr_fun h (.inl v))
    have hi : i = l := row.injective (by
      rw [← tsub_add_cancel_of_le (hentry ⟨i,a⟩).1, hleft, tsub_add_cancel_of_le (hentry ⟨l,b⟩).1])
    subst l
    have hab : a.val = b.val := Finsupp.ext (fun v ↦ DFunLike.congr_fun h (.inr v))
    rw [Subtype.ext hab]
  simpa [T, A, Fintype.card_sigma] using Fintype.card_le_of_injective e hinj

/-- A determinant whose columns draw coefficients from the specified input equations.
Disjoint monomial occurrences in a column give a height estimate without a factorial. -/
theorem logHeight_det_le_column_support_sums [AdmissibleAbsValues k]
    (A : Matrix N N (MvPolynomial σ k)) (P : N → MvPolynomial τ k) (hP : ∀ j, P j ≠ 0)
    (hcol : ∀ j, ∑ i, #(A i j).support ≤ #(P j).support)
    (hcoeff : ∀ i j a, (A i j).coeff a = 0 ∨ ∃ u ∈ (P j).support, (A i j).coeff a = (P j).coeff u) :
    A.det.logHeight ≤ ∑ j, (P j).logHeight + totalWeight k * ∑ j, Real.log #(P j).support := by
  classical
  let c (j i : N) : ℝ := #(A i j).support
  let C : ℝ := ∏ j, (#(P j).support : ℝ)
  have hc (j : N) : (1 : ℝ) ≤ #(P j).support := by
    exact_mod_cast card_pos.mpr (MvPolynomial.support_nonempty.mpr (hP j))
  have hs (j : N) : ∑ i, c j i ≤ (#(P j).support : ℝ) := by
    dsimp only [c]
    exact_mod_cast hcol j
  let emb : Equiv.Perm N ↪ (N → N) := ⟨(⇑), Equiv.coe_fn_injective⟩
  let term (g : N → N) := ∏ j, c j (g j)
  have hcount : ∑ π : Equiv.Perm N, ∏ j, c j (π j) ≤ C := calc
    _ = ∑ g ∈ univ.map emb, term g := (sum_map univ emb term).symm
    _ ≤ ∑ g, term g := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ ↦ prod_nonneg (fun _ _ ↦ Nat.cast_nonneg _))
    _ = ∏ j, ∑ i, c j i := by simp only [prod_univ_sum, Fintype.piFinset_univ, term]
    _ ≤ C := prod_le_prod₀ (fun _ _ ↦ sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)) (fun j _ ↦ hs j)
  have hh := logHeight_det_le_of_support_permanent A P hP C (one_le_prod₀ (fun j _ ↦ hc j)) hcount
    hcoeff
  simpa only [C, Real.log_prod (fun j (_ : j ∈ univ) ↦ (zero_lt_one.trans_le (hc j)).ne')] using hh

/-- Bounding the sum over permutations by the sum over all functions
gives a product of column support counts. For a Macaulay minor with
distinct rows this removes the factorial from the determinant height. -/
theorem macaulay_det_logHeight_of_injective [AdmissibleAbsValues k]
    (P : N → MvPolynomial (σ ⊕ τ) k) (hP : ∀ j, P j ≠ 0)
    (row : N ↪ (σ →₀ ℕ)) (shift : N → σ →₀ ℕ) :
    (macaulayMatrix P row shift).det.logHeight ≤ ∑ j, (P j).logHeight +
      totalWeight k * ∑ j, Real.log #(P j).support := by
  classical
  apply logHeight_det_le_column_support_sums _ P hP (macaulay_column_support_sum P row shift)
  intro i j a
  rw [macaulay_entry_coeff]
  split_ifs with h
  · exact eq_or_ne _ 0 |>.imp_right (fun hn ↦ ⟨_, MvPolynomial.mem_support_iff.mpr hn, rfl⟩)
  · exact Or.inl rfl


open scoped Polynomial

/-- Elimination by column operations over the parameter function field.
Here `Rel` consists of shifted equations, `U` of basis monomials, and
`V` of their products by the chosen fibre coordinate. The reduction
identity expresses these products modulo the shifted equations. -/
theorem macaulay_pencil_det {K r d : Type*} [Field K] [Fintype r] [Fintype d]
    [DecidableEq r] [DecidableEq d]
    (Rel : Matrix (r ⊕ d) r K) (U V : Matrix (r ⊕ d) d K)
    (Q : Matrix r d K) (M : Matrix d d K) (hV : V = Rel * Q + U * M) :
    (Matrix.fromCols (Rel.map Polynomial.C)
      ((Polynomial.X : K[X]) • U.map Polynomial.C - V.map Polynomial.C)).det =
      Polynomial.C (Matrix.fromCols Rel U).det * M.charpoly := by
  let c := (Polynomial.C : K →+* K[X])
  let D := Matrix.fromCols Rel U
  have heq : Matrix.fromCols (Rel.map c) ((Polynomial.X : K[X]) • U.map c - V.map c) =
      (D.map c) * Matrix.fromBlocks 1 (-(Q.map c)) 0 M.charmatrix := by
    dsimp only [D]
    rw [Matrix.fromCols_map, Matrix.fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero,
      add_zero, Matrix.mul_neg, Matrix.charmatrix, Matrix.mul_sub, Matrix.scalar_apply,
      ← Matrix.smul_eq_mul_diagonal, hV]
    congr 1
    have hmap : (Rel * Q + U * M).map c = Rel.map c * Q.map c + U.map c * M.map c := by
      ext i j
      simp [Matrix.map_apply, Matrix.mul_apply]
    rw [hmap]
    abel
  change (Matrix.fromCols (Rel.map c) ((Polynomial.X : K[X]) • U.map c - V.map c)).det = _
  rw [heq, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  exact congrArg (· * M.charpoly) (c.map_det D).symm

/-- A nonzero Macaulay minor with a basis of the finite fibre controls its
primitive whole-fibre characteristic polynomial. The hypotheses on the
minor concern the equation columns and linear reduction of basis monomials.
No bound on the height of the chosen basis or reduction coefficients enters. -/
theorem primitive_wholeFibre_bound_of_macaulay_minor
    (k K C : Type*) [Field k] [NumberField k] [Field K] [CommRing C] [Algebra K C]
    {n : ℕ} [Algebra (MvPolynomial (Fin n) k) K] [IsFractionRing (MvPolynomial (Fin n) k) K]
    {r d σ : Type*} [Fintype r] [Fintype d] [DecidableEq r] [DecidableEq d]
    (a : C) (b : Module.Basis d K C)
    (P : (r ⊕ d) → MvPolynomial (σ ⊕ Fin (n + 1)) k) (hP : ∀ j, P j ≠ 0)
    (row shift : (r ⊕ d) → σ →₀ ℕ)
    (Rel : Matrix (r ⊕ d) r K) (U V : Matrix (r ⊕ d) d K) (Q : Matrix r d K)
    (hind : (Matrix.fromCols Rel U).det ≠ 0)
    (hred : V = Rel * Q + U * ((Algebra.lsmul K K C a).toMatrix b b))
    (hcols :
      let ψ := (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin n) k) K)).comp
        (finSuccEquiv k n).toRingEquiv.toRingHom
      (macaulayMatrix P row shift).map ψ =
               Matrix.fromCols (Rel.map Polynomial.C) ((Polynomial.X : K[X]) • U.map Polynomial.C - V.map Polynomial.C))
    (H : MvPolynomial (Fin (n + 1)) k) (hprim : ((finSuccEquiv k n) H).IsPrimitive)
    (hH : Associated (((finSuccEquiv k n) H).map (algebraMap (MvPolynomial (Fin n) k) K))
      (((Algebra.lsmul K K C a).toMatrix b b).charpoly)) :
    let D := (macaulayMatrix P row shift).det
    H ∣ D ∧ (∀ (u : σ → ℕ) (w : Fin (n + 1) → ℕ), H.weightedTotalDegree w ≤
      (∑ j, ((P j).weightedTotalDegree (Sum.elim u w) + Finsupp.weight u (shift j))) -
        ∑ i, Finsupp.weight u (row i)) ∧
    H.logHeight ≤ ∑ j, (P j).logHeight + totalWeight k *
      (Real.log (Fintype.card (r ⊕ d))! + ∑ j, Real.log #(P j).support) +
      Module.finrank ℚ k * ((∏ j, ((∑ l, (P l).degreeOf (.inr j)) + 1) : ℕ) - 1 : ℕ) * Real.log 2 := by
  classical
  intro D
  let B := MvPolynomial (Fin n) k
  let E := finSuccEquiv k n
  let ψ := (Polynomial.mapRingHom (algebraMap B K)).comp E.toRingEquiv.toRingHom
  let M := (Algebra.lsmul K K C a).toMatrix b b
  have hid : ψ D = Polynomial.C (Matrix.fromCols Rel U).det * M.charpoly := by
    change ψ (macaulayMatrix P row shift).det = _
    rw [ψ.map_det, RingHom.mapMatrix_apply, hcols]
    exact macaulay_pencil_det Rel U V Q M hred
  have hD : D ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hid
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hind) M.charpoly_monic.ne_zero) hid.symm
  have hG : H ≠ 0 := fun h ↦ hprim.ne_zero (by simp [h])
  have hd : H ∣ D := by
    have hd' : E H ∣ E D := by
      apply hprim.dvd_of_fraction_map_dvd_fraction_map (K := K)
      change ψ H ∣ ψ D
      rw [hid]
      exact hH.dvd.trans (dvd_mul_left _ _)
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd E.symm hd'
  have h1 : H ^ 1 ∣ D := by simpa only [pow_one] using hd
  refine ⟨hd, ?_, ?_⟩
  · intro u w
    have h := weighted_degree_factor_with_multiplicity w H D 1 hG hD h1
    rw [one_mul] at h
    exact h.trans (macaulay_det_weighted_degree P row shift u w)
  · have h := multivariate_factor_height_with_multiplicity H D Nat.one_pos hG hD h1
    rw [Nat.cast_one, one_mul] at h
    apply h.trans
    gcongr
    · exact macaulay_det_logHeight P hP row shift
    · exact macaulay_det_degreeOf P row shift _

end GonalityDensity

#print axioms GonalityDensity.macaulay_det_weighted_degree
#print axioms GonalityDensity.macaulay_det_logHeight

#print axioms GonalityDensity.primitive_wholeFibre_bound_of_macaulay_minor

#print axioms GonalityDensity.macaulay_det_logHeight_of_injective
