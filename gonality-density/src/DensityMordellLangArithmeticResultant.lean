import DensityMordellLangDeterminantHeight
import DensityMordellLangDerivativeParameterCuts
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # A global degree and height bound for elimination of one variable -/

namespace GonalityDensity

open Finset MvPolynomial Height AdmissibleAbsValues
open scoped Nat ENNReal

variable {K σ τ N : Type*} [Field K]

/-- Each permutation of the columns contributes at most one term for
each choice of an entry monomial in its rows. -/
theorem logHeight_det_le_of_support_permanent [AdmissibleAbsValues K] [Fintype N] [DecidableEq N]
    (A : Matrix N N (MvPolynomial σ K)) (P : N → MvPolynomial τ K) (hP : ∀ j, P j ≠ 0)
    (C : ℝ) (hC : 1 ≤ C) (hcount : ∑ π : Equiv.Perm N, ∏ j, (#(A (π j) j).support : ℝ) ≤ C)
    (hc : ∀ i j a, (A i j).coeff a = 0 ∨ ∃ u ∈ (P j).support, (A i j).coeff a = (P j).coeff u) :
    A.det.logHeight ≤ ∑ j, (P j).logHeight + totalWeight K * Real.log C := by
  classical
  let x (j : N) (u : (P j).support) := (P j).coeff u.val
  have hx (j : N) : x j ≠ 0 := by
    obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.mpr (hP j)
    exact Function.ne_iff.mpr ⟨⟨a, ha⟩, MvPolynomial.mem_support_iff.mp ha⟩
  let z (u : ∀ j, (P j).support) := ∏ j, x j (u j)
  let M (v : AbsoluteValue K ℝ) (j : N) := ⨆ u, v (x j u)
  have hM (v : AbsoluteValue K ℝ) (j : N) : 0 ≤ M v j := Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hz (v : AbsoluteValue K ℝ) : (⨆ u, v (z u)) = ∏ j, M v j := by
    simp only [z, map_prod]
    exact Real.iSup_prod_eq_prod_iSup_of_nonnegHomClass v
  have hentry (v : AbsoluteValue K ℝ) (i j : N) (a : σ →₀ ℕ) :
      v ((A i j).coeff a) ≤ M v j := by
    apply coefficient_le_tupleSup v (x j)
    rcases hc i j a with h | ⟨u, hu, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨u, hu⟩, h⟩
  have harch (v : AbsoluteValue K ℝ) (a : σ →₀ ℕ) :
      v (A.det.coeff a) ≤ C * ∏ j, M v j := by
    calc
      _ ≤ ∑ π : Equiv.Perm N, v ((∏ j, A (π j) j).coeff a) := by
        rw [Matrix.det_apply, MvPolynomial.coeff_sum]
        refine (v.sum_le _ _).trans_eq (sum_congr rfl fun π _ ↦ ?_)
        rw [AddMonoidAlgebra.coeff_smul_apply, v.map_units_int_smul]
      _ ≤ ∑ π : Equiv.Perm N, ∏ j, ((#(A (π j) j).support : ℝ) * M v j) :=
        sum_le_sum (fun π _ ↦ MvPolynomial.abv_coeff_prod_le _ (fun j _ ↦ hentry v (π j) j) a)
      _ ≤ C * ∏ j, M v j := by
        simp_rw [prod_mul_distrib]
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hcount (prod_nonneg fun j _ ↦ hM v j)
  have hnon (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (a : σ →₀ ℕ) :
      v (A.det.coeff a) ≤ ∏ j, M v j := by
    rw [Matrix.det_apply, MvPolynomial.coeff_sum]
    refine (hv.apply_sum_le_sup univ_nonempty).trans (sup'_le _ _ fun π _ ↦ ?_)
    rw [AddMonoidAlgebra.coeff_smul_apply, v.map_units_int_smul]
    exact MvPolynomial.abv_coeff_prod_le_of_isNonarchimedean _ hv (fun j _ ↦ hentry v (π j) j) a
  have hm : A.det.mulHeight ≤ C ^ totalWeight K * Height.mulHeight z := by
    rw [MvPolynomial.mulHeight_eq_support, ← pow_one (Height.mulHeight z)]
    apply mulHeight_le_of_forall_iSup_le _ _ hC (p := 1)
    · intro v _
      rw [pow_one, hz]
      exact Real.iSup_le (fun a ↦ harch v a) (mul_nonneg (zero_le_one.trans hC)
        (prod_nonneg fun j _ ↦ hM v j))
    · intro v hv
      rw [pow_one, hz]
      exact Real.iSup_le (fun a ↦ hnon v (isNonarchimedean v hv) a) (prod_nonneg fun j _ ↦ hM v j)
  have hlog := Real.log_le_log (MvPolynomial.mulHeight_pos _) hm
  rw [Real.log_mul (pow_pos (zero_lt_one.trans_le hC) _).ne' (Height.mulHeight_pos _).ne',
    Real.log_pow, ← Height.logHeight_eq_log_mulHeight,
    show Height.logHeight z = ∑ j, Height.logHeight (x j) from Height.logHeight_fun_prod_eq hx] at hlog
  rw [add_comm, ← MvPolynomial.logHeight_eq_log_mulHeight] at hlog
  exact hlog

/-- A determinant whose columns draw coefficients from separate polynomials
has height bounded by the sum of their individual projective heights. -/
theorem logHeight_det_le_column_heights [AdmissibleAbsValues K] [Fintype N] [DecidableEq N]
    (A : Matrix N N (MvPolynomial σ K)) (P : N → MvPolynomial τ K)
    (hP : ∀ j, P j ≠ 0) (B : N → ℕ) (hB : ∀ j, 1 ≤ B j)
    (hs : ∀ i j, #(A i j).support ≤ B j)
    (hc : ∀ i j a, (A i j).coeff a = 0 ∨ ∃ u ∈ (P j).support, (A i j).coeff a = (P j).coeff u) :
    A.det.logHeight ≤ ∑ j, (P j).logHeight + totalWeight K *
      (Real.log (Fintype.card N)! + ∑ j, Real.log (B j)) := by
  classical
  let C : ℝ := (Fintype.card N)! * ∏ j, (B j : ℝ)
  have hB' (j : N) : (1 : ℝ) ≤ B j := by exact_mod_cast hB j
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (Fintype.card N).factorial_pos) (Finset.one_le_prod₀ fun j _ ↦ hB' j)
  have hcount : ∑ π : Equiv.Perm N, ∏ j, (#(A (π j) j).support : ℝ) ≤ C := by
    calc
      _ ≤ ∑ _π : Equiv.Perm N, ∏ j, (B j : ℝ) := sum_le_sum (fun π _ ↦
        prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun j _ ↦ by exact_mod_cast hs (π j) j))
      _ = C := by simp [C, Fintype.card_perm, nsmul_eq_mul]
  have h := logHeight_det_le_of_support_permanent A P hP C hC hcount hc
  have hlogC : Real.log C = Real.log (Fintype.card N)! + ∑ j, Real.log (B j) := by
    rw [show C = _ from rfl, Real.log_mul (by positivity) (prod_pos fun j _ ↦
      zero_lt_one.trans_le (hB' j)).ne', Real.log_prod fun j _ ↦ (zero_lt_one.trans_le (hB' j)).ne']
  simpa only [hlogC] using h

/-- Eliminate coordinate zero. The surviving coordinates are indexed by `Fin r`. -/
noncomputable def coordinateResultant {r : ℕ} (F G : MvPolynomial (Fin (r + 1)) K) :
    MvPolynomial (Fin r) K :=
  (finSuccEquiv K r F).resultant (finSuccEquiv K r G)

private lemma column_sylvester_eq_zero_or_coeff {r : ℕ}
    (F G : MvPolynomial (Fin (r + 1)) K) (m n : ℕ) (i j : Fin (m + n)) :
    let P : Fin (m + n) → MvPolynomial (Fin (r + 1)) K := Fin.addCases (fun _ : Fin m ↦ G) (fun _ : Fin n ↦ F)
    let A := Polynomial.sylvester (finSuccEquiv K r F) (finSuccEquiv K r G) m n
    A i j = 0 ∨ ∃ l, A i j = (finSuccEquiv K r (P j)).coeff l := by
  induction j using Fin.addCases <;> simp only [Polynomial.sylvester, Matrix.of_apply,
    Fin.addCases_left, Fin.addCases_right] <;> split_ifs
  all_goals first | exact Or.inr ⟨_, rfl⟩ | exact Or.inl rfl

/-- Bidegree and global projective coefficient-height bounds for the
Sylvester resultant. The degrees in the eliminated variable are `m` and `n`.
The factors of the two input heights are their complementary degrees. -/
theorem coordinateResultant_degree_height_le [AdmissibleAbsValues K] {r : ℕ} (F G : MvPolynomial (Fin (r + 1)) K)
    (hF : F ≠ 0) (hG : G ≠ 0) :
    let m := F.degreeOf 0
    let n := G.degreeOf 0
    (∀ a : Fin r, (coordinateResultant F G).degreeOf a ≤
      n * F.degreeOf a.succ + m * G.degreeOf a.succ) ∧
    (coordinateResultant F G).logHeight ≤ n * F.logHeight + m * G.logHeight +
      totalWeight K * (Real.log (m + n)! +
        (n * Real.log #F.support + m * Real.log #G.support)) := by
  classical
  intro m n
  let A := Polynomial.sylvester (finSuccEquiv K r F) (finSuccEquiv K r G) m n
  let P : Fin (m + n) → MvPolynomial (Fin (r + 1)) K := Fin.addCases (fun _ : Fin m ↦ G) (fun _ : Fin n ↦ F)
  have heq : coordinateResultant F G = A.det := by
    unfold coordinateResultant
    rw [natDegree_finSuccEquiv, natDegree_finSuccEquiv]
    rfl
  rw [heq]
  have hP (j) : P j ≠ 0 := by
    induction j using Fin.addCases <;> simpa only [P, Fin.addCases_left, Fin.addCases_right]
  have hc := column_sylvester_eq_zero_or_coeff F G m n
  constructor
  · intro a
    have hcol (i j) : (A i j).degreeOf a ≤ (P j).degreeOf a.succ := by
      rcases hc i j with h | ⟨l, h⟩
      · change (A i j) = 0 at h
        simp [h]
      · change A i j = (finSuccEquiv K r (P j)).coeff l at h
        rw [h]
        exact degreeOf_coeff_finSuccEquiv _ _ _
    have htotal : A.det.degreeOf a ≤ ∑ j, (P j).degreeOf a.succ := by
      rw [Matrix.det_apply]
      refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun π _ ↦ ?_)
      calc
        _ ≤ (∏ j, A (π j) j).degreeOf a := by
          apply degreeOf_le_iff.mpr
          exact fun e he ↦ monomial_le_degreeOf a (MvPolynomial.support_smul he)
        _ ≤ _ := (degreeOf_prod_le a _ _).trans (sum_le_sum fun j _ ↦ hcol (π j) j)
    simpa [Fin.sum_univ_add, P, add_comm] using htotal
  · have hs (i j) : #(A i j).support ≤ #(P j).support := by
      rcases hc i j with h | ⟨l, h⟩
      · change A i j = 0 at h
        simp [h]
      · change A i j = (finSuccEquiv K r (P j)).coeff l at h
        rw [h]
        exact card_le_card_of_injOn (fun e ↦ Finsupp.cons l e)
          (fun _ he ↦ mem_support_coeff_finSuccEquiv.mp he)
          (fun _ _ _ _ he ↦ Finsupp.cons_injective2 he |>.2)
    have hcoeff (i j a) : (A i j).coeff a = 0 ∨
        ∃ u ∈ (P j).support, (A i j).coeff a = (P j).coeff u := by
      rcases hc i j with h | ⟨l, h⟩
      · change A i j = 0 at h
        simp [h]
      · change A i j = (finSuccEquiv K r (P j)).coeff l at h
        rw [h, finSuccEquiv_coeff_coeff]
        by_cases ha : (P j).coeff (a.cons l) = 0
        · exact Or.inl ha
        · exact Or.inr ⟨a.cons l, mem_support_iff.mpr ha, rfl⟩
    have h := logHeight_det_le_column_heights A P hP (fun j ↦ #(P j).support)
      (fun j ↦ card_pos.mpr (MvPolynomial.support_nonempty.mpr (hP j))) hs hcoeff
    simpa [Fin.sum_univ_add, P, nsmul_eq_mul, add_comm] using h

/-- The sum of the powers of the eliminated variable in each nonzero
Sylvester determinant term is exactly `m * n`. This yields the usual total
degree Bézout bound for the projected equation. -/
theorem coordinateResultant_totalDegree_le {r : ℕ} (F G : MvPolynomial (Fin (r + 1)) K) :
    let m := F.degreeOf 0
    let n := G.degreeOf 0
    (coordinateResultant F G).totalDegree ≤ n * F.totalDegree + m * G.totalDegree - m * n := by
  classical
  intro m n
  let A := Polynomial.sylvester (finSuccEquiv K r F) (finSuccEquiv K r G) m n
  let P : Fin (m + n) → MvPolynomial (Fin (r + 1)) K :=
    Fin.addCases (fun _ : Fin m ↦ G) (fun _ : Fin n ↦ F)
  let shift : Fin (m + n) → ℕ := Fin.addCases Fin.val Fin.val
  have hentry (i j : Fin (m + n)) (h : A i j ≠ 0) :
      (A i j).totalDegree + i.val ≤ (P j).totalDegree + shift j := by
    induction j using Fin.addCases with
    | left j =>
      simp only [A, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left] at h ⊢
      split_ifs at h ⊢ with hij
      · have hb := totalDegree_coeff_finSuccEquiv_add_le G (i.val - j.val) h
        simp [P, shift]
        omega
      · exact (h rfl).elim
    | right j =>
      simp only [A, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right] at h ⊢
      split_ifs at h ⊢ with hij
      · have hb := totalDegree_coeff_finSuccEquiv_add_le F (i.val - j.val) h
        simp [P, shift]
        omega
      · exact (h rfl).elim
  have hsumShift : (∑ j : Fin (m + n), j.val) = (∑ j, shift j) + m * n := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp [shift, sum_add_distrib, Nat.mul_comm, Nat.add_left_comm, Nat.add_comm]
  have hsumP : (∑ j, (P j).totalDegree) = n * F.totalDegree + m * G.totalDegree := by
    simp [Fin.sum_univ_add, P, Nat.add_comm]
  change ((finSuccEquiv K r F).resultant (finSuccEquiv K r G)).totalDegree ≤ _
  rw [natDegree_finSuccEquiv, natDegree_finSuccEquiv]
  change A.det.totalDegree ≤ _
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro π _
  by_cases hn : ∀ j, A (π j) j ≠ 0
  · have hh := sum_le_sum (s := (univ : Finset (Fin (m + n)))) fun j _ ↦ hentry (π j) j (hn j)
    have hrows : (∑ j, (π j).val) = ∑ j : Fin (m + n), j.val := Equiv.sum_comp π Fin.val
    rw [sum_add_distrib, sum_add_distrib, hrows, hsumShift, hsumP] at hh
    exact (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans (by omega))
  · push Not at hn
    obtain ⟨j, hj⟩ := hn
    have hz : (∏ i : Fin (m + n), A (π i) i) = 0 := prod_eq_zero (mem_univ j) hj
    rw [hz, smul_zero, totalDegree_zero]
    exact Nat.zero_le _

/-- The total degree of the eliminant is at most the product of the
total degrees, including when a degree drops in the chosen coordinate. -/
theorem coordinateResultant_totalDegree_le_product {r : ℕ} (F G : MvPolynomial (Fin (r + 1)) K) :
    (coordinateResultant F G).totalDegree ≤ F.totalDegree * G.totalDegree := by
  apply (coordinateResultant_totalDegree_le F G).trans
  apply Nat.sub_le_of_le_add
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (degreeOf_le_totalDegree F 0)
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (degreeOf_le_totalDegree G 0)
  rw [ha, hb]
  nlinarith only [Nat.zero_le (a * b)]

/-- When at least one equation depends on the eliminated variable, the
resultant belongs to the contraction of the actual two-equation ideal. -/
theorem coordinateResultant_mem_eliminationIdeal {r : ℕ} (F G : MvPolynomial (Fin (r + 1)) K)
    (hdeg : F.degreeOf 0 ≠ 0 ∨ G.degreeOf 0 ≠ 0) :
    coordinateResultant F G ∈ (Ideal.span {F, G}).comap (rename (R := K) Fin.succ).toRingHom := by
  let E := finSuccEquiv K r
  let J := Ideal.span ({F, G} : Set _)
  have h := Polynomial.exists_mul_add_mul_eq_C_resultant (E F) (E G) le_rfl le_rfl
    (by simpa only [E, natDegree_finSuccEquiv] using hdeg)
  obtain ⟨u, v, _, _, huv⟩ := h
  have hren (z : MvPolynomial (Fin r) K) : E (rename Fin.succ z) = Polynomial.C z := by
    induction z using MvPolynomial.induction_on with
    | C c => simp [E, finSuccEquiv_apply]
    | add f g hf hg => simp [hf, hg]
    | mul_X p i hp => simp [E, finSuccEquiv_X_succ] at hp ⊢; rw [hp]
  have hid : rename Fin.succ (coordinateResultant F G) = F * E.symm u + G * E.symm v := by
    apply E.injective
    rw [hren, map_add, map_mul, map_mul, E.apply_symm_apply, E.apply_symm_apply]
    exact huv.symm
  change rename Fin.succ (coordinateResultant F G) ∈ J
  rw [hid]
  exact J.add_mem (J.mul_mem_right _ (Ideal.subset_span (by simp)))
    (J.mul_mem_right _ (Ideal.subset_span (by simp)))

/-- Coprimality over the generic point of the coordinate projection makes
the eliminant nonzero, even when the two affine hypersurfaces intersect. -/
theorem coordinateResultant_ne_zero_of_generic_coprime {r : ℕ}
    (F G : MvPolynomial (Fin (r + 1)) K)
    (h : let ψ := algebraMap (MvPolynomial (Fin r) K) (FractionRing (MvPolynomial (Fin r) K))
         IsCoprime (((finSuccEquiv K r) F).map ψ) (((finSuccEquiv K r) G).map ψ)) :
    coordinateResultant F G ≠ 0 := by
  let R := MvPolynomial (Fin r) K
  let ψ := algebraMap R (FractionRing R)
  have hψ := IsFractionRing.injective R (FractionRing R)
  let f := finSuccEquiv K r F
  let g := finSuccEquiv K r G
  have hn := Polynomial.resultant_ne_zero (f.map ψ) (g.map ψ) h
  rw [Polynomial.natDegree_map_eq_of_injective hψ, Polynomial.natDegree_map_eq_of_injective hψ,
    Polynomial.resultant_map_map] at hn
  exact fun h0 ↦ hn ((congrArg ψ h0).trans (map_zero ψ))

/-- Global coefficient-height cost of a cut built from the Hasse derivatives
of one polynomial. The sum of the natural coefficients enters only at
archimedean places. -/
theorem logHeight_bounded_derivative_cut_le [AdmissibleAbsValues K]
    (P : MvPolynomial τ K) {w : τ → ℕ} {t : ℝ≥0∞}
    (s : Finset (MvPolynomial τ K)) (hs : (s : Set _) ⊆ weightedDerivativeSet w t P)
    (c : s → ℕ) {B : ℕ} (hB : 1 ≤ B) (hc : ∑ j, c j ≤ B) :
    (∑ j, c j • j.val).logHeight ≤ P.logHeight + totalWeight K *
      (Real.log B + P.totalDegree * Real.log 2) := by
  classical
  let M (v : AbsoluteValue K ℝ) := ⨆ j : P.support, v (P.coeff j)
  have hM (v : AbsoluteValue K ℝ) : 0 ≤ M v := Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hcoeff (v : AbsoluteValue K ℝ) (u) : v (P.coeff u) ≤ M v := by
    by_cases h : u ∈ P.support
    · exact Finite.le_ciSup_of_le ⟨u, h⟩ le_rfl
    · simpa only [notMem_support_iff.mp h, map_zero] using hM v
  let D := P.totalDegree
  let C : ℝ := B * 2 ^ D
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hB' (one_le_pow₀ one_le_two)
  let Q : MvPolynomial τ K := ∑ j, c j • j.val
  have hm : Q.mulHeight ≤ C ^ totalWeight K * P.mulHeight := by
    rw [MvPolynomial.mulHeight_eq_support, MvPolynomial.mulHeight_eq_support, ← pow_one
      (Height.mulHeight (fun j : P.support ↦ P.coeff j))]
    apply mulHeight_le_of_forall_iSup_le _ _ hC (p := 1)
    · intro v _
      rw [pow_one]
      apply Real.iSup_le _ (mul_nonneg (zero_le_one.trans hC) (hM v))
      intro u
      change v ((∑ j, c j • j.val).coeff u.val) ≤ C * M v
      rw [MvPolynomial.coeff_sum]
      refine (v.sum_le _ _).trans ?_
      calc
        _ ≤ ∑ j, (c j : ℝ) * (2 ^ D * M v) := by
          apply sum_le_sum
          intro j _
          obtain ⟨a, _, hj⟩ := hs j.property
          change v (c j • j.val.coeff u.val) ≤ _
          rw [nsmul_eq_mul, hj]
          refine (v.apply_natCast_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          by_cases h : u.val + a ∈ P.support
          · exact (abv_coeff_hasseDeriv_le v a u.val P).trans (mul_le_mul
              (pow_le_pow_right₀ one_le_two (le_totalDegree h)) (hcoeff v _)
              (v.nonneg _) (by positivity))
          · rw [hasseDeriv_coeff, notMem_support_iff.mp h, mul_zero, map_zero]
            exact mul_nonneg (by positivity) (hM v)
        _ ≤ C * M v := by
          rw [← sum_mul, ← Nat.cast_sum]
          simpa only [C, mul_assoc] using
            mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (∑ j, c j : ℕ) ≤ (B : ℝ))
              (mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ D) (hM v))
    · intro v hv
      rw [pow_one]
      apply Real.iSup_le _ (hM v)
      intro u
      change v ((∑ j, c j • j.val).coeff u.val) ≤ M v
      rw [MvPolynomial.coeff_sum]
      let hv' := isNonarchimedean v hv
      by_cases hne : (univ : Finset s).Nonempty
      · refine (hv'.apply_sum_le_sup hne).trans (sup'_le _ _ fun j _ ↦ ?_)
        obtain ⟨a, _, hj⟩ := hs j.property
        change v (c j • j.val.coeff u.val) ≤ _
        rw [nsmul_eq_mul, hj]
        exact (hv'.nmul_le (by rw [map_zero]; exact v.nonneg _)).trans
          ((abv_coeff_hasseDeriv_le_of_isNonarchimedean hv' a u.val P).trans (hcoeff v _))
      · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, map_zero]
        exact hM v
  have h := Real.log_le_log (MvPolynomial.mulHeight_pos _) hm
  rw [Real.log_mul (pow_pos (zero_lt_one.trans_le hC) _).ne' (MvPolynomial.mulHeight_pos _).ne',
    Real.log_pow, add_comm] at h
  have he : Real.log C = Real.log B + D * Real.log 2 := by
    dsimp only [C]
    rw [Real.log_mul (zero_lt_one.trans_le hB').ne' (by positivity), Real.log_pow]
  simpa only [he, D, Q, MvPolynomial.logHeight_eq_log_mulHeight] using h

/-- Global height of the coordinate resultant of two of the arithmetic
parameter cuts, measured in terms of the one original polynomial. -/
theorem logHeight_coordinateResultant_derivative_cuts_le [AdmissibleAbsValues K] {r : ℕ}
    (P : MvPolynomial (Fin (r + 1)) K) {w : Fin (r + 1) → ℕ} {t : ℝ≥0∞}
    (s : Finset (MvPolynomial (Fin (r + 1)) K)) (hs : (s : Set _) ⊆ weightedDerivativeSet w t P)
    (c e : s → ℕ) {B C : ℕ} (hB : 1 ≤ B) (hC : 1 ≤ C) (hc : ∑ j, c j ≤ B) (he : ∑ j, e j ≤ C) :
    let F := ∑ j, c j • j.val
    let G := ∑ j, e j • j.val
    let m := F.degreeOf 0
    let n := G.degreeOf 0
    F ≠ 0 → G ≠ 0 → (coordinateResultant F G).logHeight ≤
      n * (P.logHeight + totalWeight K * (Real.log B + P.totalDegree * Real.log 2)) +
      m * (P.logHeight + totalWeight K * (Real.log C + P.totalDegree * Real.log 2)) +
      totalWeight K * (Real.log (m + n)! + (n * Real.log #F.support + m * Real.log #G.support)) := by
  intro F G m n hF hG
  apply (coordinateResultant_degree_height_le F G hF hG).2.trans
  gcongr
  · exact logHeight_bounded_derivative_cut_le P s hs c hB hc
  · exact logHeight_bounded_derivative_cut_le P s hs e hC he

end GonalityDensity

#print axioms GonalityDensity.coordinateResultant_degree_height_le
#print axioms GonalityDensity.coordinateResultant_mem_eliminationIdeal
#print axioms GonalityDensity.coordinateResultant_totalDegree_le
#print axioms GonalityDensity.coordinateResultant_totalDegree_le_product
#print axioms GonalityDensity.coordinateResultant_ne_zero_of_generic_coprime

#print axioms GonalityDensity.logHeight_bounded_derivative_cut_le
#print axioms GonalityDensity.logHeight_coordinateResultant_derivative_cuts_le
