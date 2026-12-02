import DensityMordellLangUniformSelectedTraceRows
import DensityMordellLangUniformHomogeneousProjectionRelations
import DensityMordellLangUniformHomogeneousProjectionLifts
import DensityMordellLangTraceCoefficientInputs
import DensityMordellLangMonomialWords
import TauCeti.RingTheory.MvPolynomial.Ideal

namespace GonalityDensity

open Matrix MvPolynomial Finset Height AdmissibleAbsValues
open scoped Nat

set_option maxHeartbeats 1600000

/-- Homogeneous cuts of bounded degree with empty projection centre give
exact coefficient matrices for homogeneous words on any chosen generic
residue. The affine height bound is uniform across cuts and components. -/
theorem exists_uniform_homogeneous_selected_rows
    {k σ ι : Type*} [Field k] [NumberField k]
    [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {r : ℕ}
    (d : ι → ℕ) (D : ℕ) (hd : ∀ i, d i ≤ D) (S : ℕ) (hS : 1 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : ι → MvPolynomial (σ ⊕ Fin r) k) (_ : ∀ i, (F i).IsHomogeneous (d i))
        (_ : ∀ i, (F i).support.card ≤ S),
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (F i)))).radical →
      let R := MvPolynomial (Fin r) k
      let K := FractionRing R
      let I := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K) (F i)))
      let A := MvPolynomial σ K ⧸ I
      let x : σ ⊕ Fin r → A := Sum.elim (fun l ↦ Ideal.Quotient.mk I (X l))
        (fun l ↦ algebraMap K A (algebraMap R K (X l)))
      let H := Height.logHeightAff
        (fun q : CenterCoeffIndex (σ ⊕ Fin r) d ↦ (F q.1).coeff q.2.val)
      ∀ (p : MaximalSpectrum A) {J : Type*} [Fintype J] (w : J → List (σ ⊕ Fin r)) (s : ℕ),
        (∀ j, (w j).length = s) →
        ∃ (m : Type) (_ : Fintype m) (N : Matrix m J k),
          (∀ i, Height.logHeightAff (N.row i) ≤ (s+2) * C * (1+H)) ∧
          ∀ c : J → k, N *ᵥ c = 0 ↔ Ideal.Quotient.mk p.asIdeal
            (∑ l, algebraMap R K (MvPolynomial.C (c l)) • ((w l).map x).prod) = 0 := by
  classical
  let R := MvPolynomial (Fin r) k
  let K := FractionRing R
  let f := algebraMap R K
  obtain ⟨N,hN⟩ := exists_uniform_homogeneousCenterLayer (k := k) (σ := σ) d
  let B := criticalLowMonomials σ N
  let v (i : B) : List (σ ⊕ Fin r) := (monomialWord i.val).map Sum.inl
  let b := Fintype.card B
  let top := (Fintype.card σ).multichoose (N+1)
  let m := top + B.card
  let e := top * D
  let Q₀ := max 1 (b ^ 2)
  let S₀ := 2 * ∏ _ : Fin r, (e+1)
  let C₀ : ℝ := totalWeight k * (Real.log m ! + m * Real.log S)
  let C₂ : ℝ := totalWeight k * Real.log Q₀
  let C₃ : ℝ := totalWeight k * (Real.log b ! + b * (Real.log S₀ + Real.log 2)) +
    Module.finrank ℚ k * (2 * (b + ∑ _ : Fin r, b * e) : ℕ) * Real.log 2
  obtain ⟨M,DR,A₀,A₁,hA₀,hA₁,hR⟩ :=
    exists_uniform_homogeneousProjectionRelationBounds_at_cutoff (k := k) (σ := σ) (r := r) d N hN
  let Drow := r * (DR + e + b * e) + 1
  obtain ⟨C,hC,hRows⟩ := exists_uniform_selected_rows_of_spanning (k := k) (r := r) Drow b v
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    apply mul_nonneg (by positivity)
    apply add_nonneg
    · exact Real.log_nonneg (by exact_mod_cast Nat.factorial_pos m)
    · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hS))
  have hC₂ : 0 ≤ C₂ := by
    dsimp [C₂,Q₀]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast le_max_left 1 (b^2)))
  have hC₃ : 0 ≤ C₃ := by
    dsimp [C₃]
    have hS₀ : 1 ≤ S₀ := by
      have hh : 1 ≤ ∏ _ : Fin r, (e+1) := one_le_prod' (fun _ _ ↦ by omega)
      dsimp [S₀]
      omega
    exact add_nonneg (mul_nonneg (by positivity) (add_nonneg
      (Real.log_nonneg (by exact_mod_cast Nat.factorial_pos b))
      (mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg (by exact_mod_cast hS₀))
        (Real.log_nonneg (by norm_num)))))) (by positivity)
  let Cb := 1 + A₀ + A₁ + C₀ + C₂ + C₃ + b * (C₂ + C₀) + (b+1) * m
  have hCb : 0 ≤ Cb := by dsimp [Cb]; positivity
  refine ⟨C*(1+Cb),mul_nonneg hC (by positivity),?_⟩
  intro F hF hSF hCenter _ _ I A x H p J _ w s hw
  obtain ⟨a,L,hu,ha,hLift,hDeg,hHeight⟩ :=
    exists_uniform_homogeneousProjectionMultiplicationLifts_at_cutoff
      (k := k) (σ := σ) (K := K) (r := r) d D hd N hN F hF hCenter S hS hSF
  let u (j : B) : A := Ideal.Quotient.mk I (monomial j.val 1)
  let q := Fintype.linearCombination K u
  have hq : Function.Surjective q := LinearMap.range_eq_top.mp
    ((Fintype.range_linearCombination K u).trans hu)
  letI : Module.Finite K A := Module.Finite.of_surjective q hq
  have hb : Module.finrank K A ≤ b := by
    simpa [b] using LinearMap.finrank_le_finrank_of_surjective hq
  have ha₀ : a ≠ 0 := fun h ↦ ha (by rw [h,map_zero])
  obtain ⟨n,Z,hZcount,hZdeg,hZexact,hZheight⟩ := hR F hF hCenter (K := K)
  let ZM : Matrix B (Fin n) R := fun i j ↦ Z j i
  have hker : q.ker = (ZM.map f).mulVecLin.range := by
    ext y
    rw [Matrix.range_mulVecLin]
    change (∑ j : B, y j • u j) = 0 ↔ _
    exact hZexact y
  let cf : (Σ i : ι, (F i).support) → CenterCoeffIndex (σ ⊕ Fin r) d :=
    fun z ↦ ⟨z.1, ⟨z.2.val, by rw [Finsupp.degree_eq_weight_one]; exact hF z.1 (mem_support_iff.mp z.2.property)⟩⟩
  have hCF : Height.logHeightAff (fun u : Σ i : ι, (F i).support ↦ (F u.1).coeff u.2.val) ≤ H :=
    Height.logHeightAff_comp_le cf _
  let Mheight := C₀ + m*H
  let E := weightedAuxiliaryBox (fun _ : Fin r ↦ e)
  let U := Option (σ × B × B) × E
  let V (j : U) := (j.1.elim a (fun p ↦ L p.1 p.2.1 p.2.2)).coeff j.2.val
  have hV : Height.logHeightAff V ≤ Mheight :=
    (hHeight (fun j : U ↦ j.2.val) (fun j ↦ j.1)).trans (by
      change C₀ + m * _ ≤ C₀ + m * H
      gcongr)
  have he (P : R) (hP : ∀ t, P.degreeOf t ≤ e) (j : Fin r →₀ ℕ) :
      P.coeff j = 0 ∨ j ∈ E := by
    by_cases h : P.coeff j = 0
    · exact Or.inl h
    · exact Or.inr ((mem_weightedAuxiliaryBox _ _).mpr (fun i ↦
        (le_degreeOf_of_mem_support i (mem_support_iff.mpr h)).trans (hP i)))
  have haV (j : Fin r →₀ ℕ) : a.coeff j = 0 ∨ ∃ u, a.coeff j = V u :=
    (he a (fun t ↦ (hDeg t).1) j).imp_right fun hj ↦ ⟨(none,⟨j,hj⟩),rfl⟩
  have hLV (l : σ) (i j : B) (p : Fin r →₀ ℕ) : (L l i j).coeff p = 0 ∨ ∃ u, (L l i j).coeff p = V u :=
    (he (L l i j) (fun t ↦ (hDeg t).2 l i j) p).imp_right fun hp ↦ ⟨(some (l,i,j),⟨p,hp⟩),rfl⟩
  obtain ⟨c,hc,G,hG,hG0,hGs,hGh,hGt⟩ :=
    exists_bounded_selected_trace_equation_of_multiplication_lifts p a ha₀ L (fun l ↦ x (.inl l))
      (Ideal.adjoin_range_quotient_mk_X_eq_top I) u hu hLift
      (fun _ ↦ e) (fun t ↦ (hDeg t).1) (fun t ↦ (hDeg t).2) V haV hLV
  have hc' : ∑ j, c j ≤ Q₀ := hc.trans (max_le_max le_rfl (Nat.pow_le_pow_left hb 2))
  have hQbound : max 1 ((Module.finrank K A)^2) ≤ Q₀ := max_le_max le_rfl (Nat.pow_le_pow_left hb 2)
  have hlogQ : Real.log (max 1 ((Module.finrank K A)^2) : ℕ) ≤ Real.log (Q₀ : ℕ) :=
    Real.log_le_log (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 ((Module.finrank K A)^2)))
      (by exact_mod_cast hQbound)
  have hGheight : G.logHeight ≤ b * (C₂ + Mheight) + C₃ := by
    refine hGh.trans ?_
    have harg : totalWeight k * Real.log (max 1 ((Module.finrank K A)^2) : ℕ) + Height.logHeightAff V ≤ C₂ + Mheight :=
      add_le_add (mul_le_mul_of_nonneg_left hlogQ (by positivity)) hV
    have hh := mul_le_mul_of_nonneg_left harg (show (0:ℝ) ≤ b by positivity)
    dsimp [C₃]
    linarith
  obtain ⟨scale,hscale,hGdeg,hGaff⟩ := exists_scalar_normalized_polynomial_coefficients G hG
  let G' := MvPolynomial.C scale * G
  let Q := finSuccEquiv k r G'
  have hQ : Q.natDegree ≤ b := by
    change (finSuccEquiv k r G').natDegree ≤ b
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact (hGdeg 0).trans hG0
  let t := ∑ j : σ, (c j : K) • x (.inl j)
  have hTest (z : A) : Ideal.Quotient.mk p.asIdeal z = 0 ↔
      ∀ i : B, Algebra.trace K A (Polynomial.aeval t (Q.map f) * z * ((v i).map x).prod) = 0 := by
    rw [hGt z]
    apply forall_congr'
    intro i
    have hh : ((v i).map x).prod = u i := by
      rw [show v i = (monomialWord i.val).map Sum.inl from rfl,List.map_map]
      exact monomialWord_prod (Ideal.Quotient.mkₐ K I) i.val
    rw [hh]
    exact (trace_test_scale_polynomial_iff G scale hscale t z (u i)).symm
  let Lt : Matrix B B R := fun i j ↦ ∑ l, MvPolynomial.C (c l : k) * L l i j
  let L' : Option (σ ⊕ Fin r) → Matrix B B R :=
    fun l ↦ l.elim Lt (Sum.elim L (fun i ↦ (a * X i) • (1 : Matrix B B R)))
  have hMul (l : Option (σ ⊕ Fin r)) :
      (Algebra.lmul K A (f a • l.elim t x)).comp q = q.comp ((L' l).map f).mulVecLin := by
    apply (Pi.basisFun K B).ext
    intro j
    rw [Pi.basisFun_apply]
    have hsingle (z : B) : q (Pi.single z 1) = u z :=
      Fintype.linearCombination_apply_single K u z (1 : K) |>.trans (one_smul _ _)
    change (f a • l.elim t x) * q (Pi.single j 1) = q (((L' l).map f) *ᵥ Pi.single j 1)
    rw [hsingle, Matrix.mulVec_single_one, Fintype.linearCombination_apply]
    cases l with
    | none =>
      change (f a • t) * u j = ∑ i : B, f (Lt i j) • u i
      rw [smul_mul_assoc, show t * u j = ∑ l : σ, (c l : K) • (x (.inl l)*u j) by
        simp only [t,Finset.sum_mul,smul_mul_assoc], Finset.smul_sum]
      calc
        _ = ∑ l : σ, ∑ i : B, ((c l : K) * f (L l i j)) • u i := by
          apply Finset.sum_congr rfl
          intro l _
          have hL : f a • (x (.inl l) * u j) = ∑ i : B, f (L l i j) • u i := hLift l j
          rw [smul_comm, hL, Finset.smul_sum]
          simp only [smul_smul]
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_smul]
          congr 1
          simp [Lt,map_sum,map_mul,f]
    | some l =>
      cases l with
      | inl l => exact (smul_mul_assoc _ _ _).trans (hLift l j)
      | inr l =>
        change (f a • algebraMap K A (f (X l))) * u j =
          ∑ i : B, f (((a * X l) • (1 : Matrix B B R)) i j) • u i
        rw [smul_mul_assoc, ← Algebra.smul_def, smul_smul]
        simp [Matrix.smul_apply,Matrix.one_apply,apply_ite]
  let Hrow := Cb * (1+H)
  have hH : 0 ≤ H := Height.logHeightAff_nonneg _
  have hHrow : 0 ≤ Hrow := by dsimp [Hrow]; positivity
  have hD₁ : ∀ j, (a.degreeOf j ≤ e) := fun j ↦ (hDeg j).1
  have hDt (i j : B) (l : Fin r) : (Lt i j).degreeOf l ≤ e := by
    apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro z _
    exact (degreeOf_C_mul_le _ _ _).trans ((hDeg l).2 z i j)
  have hLtH (i j : B) (p : Fin r →₀ ℕ) :
      Height.logHeight₁ ((Lt i j).coeff p) ≤ C₂ + Mheight := by
    have hh := logHeightAff_linear_combination_multiplication_coefficients_le
      a L V haV hLV c Q₀ (le_max_left _ _) hc'
      (fun _ : Unit ↦ some (i,j)) (fun _ ↦ p)
    exact (Height.logHeight₁_le_logHeightAff _ ()).trans
      (hh.trans (add_le_add_right hV C₂))
  have hBaseH (P : R) (hP : ∀ a, P.coeff a = 0 ∨ ∃ u, P.coeff a = V u) (j : Fin r →₀ ℕ) :
      Height.logHeight₁ (P.coeff j) ≤ Mheight := by
    rcases hP j with h | ⟨u,hu⟩
    · rw [h,Height.logHeight₁_zero]
      exact (Height.logHeightAff_nonneg V).trans hV
    · rw [hu]
      exact (Height.logHeight₁_le_logHeightAff _ u).trans hV
  have bounds :
      Mheight ≤ Hrow ∧ C₂ + Mheight ≤ Hrow ∧ A₀ + A₁*H ≤ Hrow ∧
        b*(C₂+Mheight)+C₃ ≤ Hrow := by
    dsimp [Hrow,Cb,Mheight]
    constructor
    · nlinarith [mul_nonneg hA₁ hH, mul_nonneg hC₀ hH, mul_nonneg hC₂ hH,
        mul_nonneg hC₃ hH, mul_nonneg (show (0:ℝ) ≤ b*m by positivity) hH]
    constructor
    · nlinarith [mul_nonneg hA₁ hH, mul_nonneg hC₀ hH, mul_nonneg hC₂ hH,
        mul_nonneg hC₃ hH, mul_nonneg (show (0:ℝ) ≤ b*m by positivity) hH]
    constructor
    · nlinarith [mul_nonneg hA₀ hH, mul_nonneg hC₀ hH, mul_nonneg hC₂ hH,
        mul_nonneg hC₃ hH, mul_nonneg (show (0:ℝ) ≤ b*m by positivity) hH]
    · nlinarith [mul_nonneg hA₀ hH, mul_nonneg hC₃ hH, mul_nonneg hC₂ hH,
        mul_nonneg (show (0:ℝ) ≤ b*(C₂+C₀) by positivity) hH]
  have hZcoeff (i : B) (j : Fin n) (p : Fin r →₀ ℕ) :
      Height.logHeight₁ ((ZM i j).coeff p) ≤ Hrow := by
    have hh := hZheight (fun _ : Unit ↦ j) (fun _ ↦ i) (fun _ ↦ p)
    exact (Height.logHeight₁_le_logHeightAff _ ()).trans (hh.trans bounds.2.2.1)
  have hDrow1 (a : ℕ) (ha : a ≤ DR+e+b*e) : r*a+1 ≤ Drow :=
    Nat.add_le_add_right (Nat.mul_le_mul_left r ha) 1
  have hDrow0 (a : ℕ) (ha : a ≤ DR+e+b*e) : r*a ≤ Drow :=
    (Nat.le_succ _).trans (hDrow1 a ha)
  obtain ⟨m',hm',A',hA',hExact⟩ := hRows p q hq ZM hker x t a ha₀ L' hMul Q hQ hTest Hrow hHrow
    (by
      intro i
      rcases i with _ | (i | (i | i))
      · exact (totalDegree_le_sum_degreeCaps a _ hD₁).trans (by simpa using hDrow0 e (by omega))
      · exact (totalDegree_le_sum_degreeCaps _ _ (fun j ↦ hZdeg i.2 i.1 j)).trans (by simpa using hDrow0 DR (by omega))
      · rcases i with ⟨l,i,j⟩
        rcases l with _ | l
        · exact (totalDegree_le_sum_degreeCaps (Lt i j) _ (hDt i j)).trans (by simpa using hDrow0 e (by omega))
        · cases l with
          | inl l =>
            exact (totalDegree_le_sum_degreeCaps (L l i j) (fun _ ↦ e)
              (fun z ↦ (hDeg z).2 l i j)).trans (by simpa using hDrow0 e (by omega))
          | inr l =>
            change (((a * X l) • (1 : Matrix B B R)) i j).totalDegree ≤ _
            by_cases hij : i = j
            · simp only [Matrix.smul_apply, Matrix.one_apply,hij,ite_true,smul_eq_mul,mul_one]
              exact (totalDegree_mul _ _).trans (by
                have hh := totalDegree_le_sum_degreeCaps a _ hD₁
                have hh' : a.totalDegree ≤ r*e := by simpa using hh
                rw [totalDegree_X]
                exact (Nat.add_le_add_right hh' _).trans (hDrow1 e (by omega)))
            · simp [Matrix.smul_apply,Matrix.one_apply,hij]
      · exact (totalDegree_le_sum_degreeCaps (Q.coeff i.val) (fun _ ↦ b*e) (fun l ↦
          (degreeOf_coeff_finSuccEquiv_le G' _ l).trans ((hGdeg _).trans (hGs l)))).trans
            (by simpa using hDrow0 (b*e) (by omega)))
    (by
      intro i j
      rcases i with _ | (i | (i | i))
      · exact (hBaseH a haV j).trans bounds.1
      · exact hZcoeff i.1 i.2 j
      · rcases i with ⟨l,i,z⟩
        rcases l with _ | l
        · exact (hLtH i z j).trans bounds.2.1
        · cases l with
          | inl l => exact (hBaseH _ (hLV l i z) j).trans bounds.1
          | inr l =>
            change Height.logHeight₁ ((((a * X l) • (1 : Matrix B B R)) i z).coeff j) ≤ _
            by_cases hiz : i = z
            · simp only [Matrix.smul_apply,Matrix.one_apply,hiz,ite_true,smul_eq_mul,mul_one,coeff_mul_X']
              split_ifs
              · exact (hBaseH _ haV _).trans bounds.1
              · simpa only [Height.logHeight₁_zero] using hHrow
            · simpa [Matrix.smul_apply,Matrix.one_apply,hiz, Height.logHeight₁_zero] using hHrow
      · exact ((logHeight₁_coeff_finSuccEquiv_le G' i.val j).trans_eq hGaff).trans
          (hGheight.trans bounds.2.2.2))
    w s hw
  refine ⟨m',hm',A',fun i ↦ (hA' i).trans ?_,hExact⟩
  have hh : 1+Hrow ≤ (1+Cb)*(1+H) := by dsimp [Hrow]; nlinarith
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hC) (by positivity)

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_homogeneous_selected_rows
