import DensityMordellLangComponentMultiplicity
import TauCeti.NumberTheory.Height.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.Kronecker
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.RingTheory.MvPolynomial.Initial.Weight

/-! # The norm form of a finite slice and its selected component -/

namespace GonalityDensity

open Module MvPolynomial
open scoped Polynomial

/-- The characteristic polynomial of a generic linear combination of the
listed functions, acting on a finite module. -/
noncomputable def sliceNormPolynomial (k : Type*) {A ι : Type*} [Field k] [CommRing A]
    [Algebra k A] (M : Type*) [AddCommGroup M] [Module A M] [Module k M]
    [IsScalarTower k A M] [Module.Finite k M] [Fintype ι] (x : ι → A) :
    Polynomial (MvPolynomial ι k) := by
  classical
  let b := Module.Free.chooseBasis k M
  exact (Matrix.of fun l j ↦ ∑ i, X i * C ((Algebra.lsmul k k M (x i)).toMatrix b b l j)).charpoly

theorem sliceNormPolynomial_monic (k : Type*) {A ι : Type*} [Field k] [CommRing A] [Algebra k A]
    (M : Type*) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
    [Module.Finite k M] [Fintype ι] (x : ι → A) : (sliceNormPolynomial k M x).Monic :=
  Matrix.charpoly_monic _

theorem sliceNormPolynomial_specialize (k : Type*) {A ι : Type*} [Field k] [CommRing A]
    [Algebra k A] (M : Type*) [AddCommGroup M] [Module A M] [Module k M]
    [IsScalarTower k A M] [Module.Finite k M] [Fintype ι] (x : ι → A) (u : ι → k) :
    (sliceNormPolynomial k M x).map (MvPolynomial.eval u) =
      (Algebra.lsmul k k M (∑ i, u i • x i)).charpoly := by
  classical
  let b := Module.Free.chooseBasis k M
  rw [sliceNormPolynomial, ← Matrix.charpoly_map, ← LinearMap.charpoly_toMatrix _ b]
  congr 1
  ext l j
  simp [Matrix.map_apply, Matrix.sum_apply, map_smul, b]

/-- The coefficient variables remain indeterminate: divisibility by the
full local-multiplicity power holds as a polynomial identity. -/
theorem sliceNormPolynomial_local_factor (k A : Type*) {ι : Type*} [Field k] [Infinite k]
    [CommRing A] [Algebra k A] [Module.Finite k A]
    (q : Ideal A) [q.IsMaximal] [Fintype ι] (x : ι → A) :
    let L := Localization.AtPrime q
    (sliceNormPolynomial k (A ⧸ q) x) ^ (Module.length L L).toNat ∣ sliceNormPolynomial k A x := by
  classical
  intro L
  let e := (Module.length L L).toNat
  let F := sliceNormPolynomial k (A ⧸ q) x
  let H := sliceNormPolynomial k A x
  have hm : (F ^ e).Monic := (sliceNormPolynomial_monic k _ x).pow e
  apply (Polynomial.modByMonic_eq_zero_iff_dvd hm).mp
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  apply MvPolynomial.funext
  intro u
  have hd := residue_charpoly_pow_localLength_dvd k A q (∑ i, u i • x i)
  have hmap : (F ^ e).map (eval u) ∣ H.map (eval u) := by
    simpa only [Polynomial.map_pow, F, H, sliceNormPolynomial_specialize] using hd
  have hz := (Polynomial.modByMonic_eq_zero_iff_dvd (hm.map (eval u))).mpr hmap
  rw [← Polynomial.map_modByMonic (eval u) hm] at hz
  simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, map_zero] using
    congrArg (fun Q : k[X] ↦ Q.coeff n) hz

/-- For a cut ideal, the exponent is the length of the localized cut quotient. -/
theorem finiteSlice_normForm_pow_dvd (k R : Type*) {ι : Type*} [Field k] [Infinite k]
    [CommRing R] [Algebra k R] (J : Ideal R) [Module.Finite k (R ⧸ J)]
    (q : Ideal (R ⧸ J)) [q.IsMaximal] [Fintype ι] (x : ι → R ⧸ J) :
    let p := q.comap (Ideal.Quotient.mk J)
    let L := Localization.AtPrime p
    let e := (Module.length L (L ⧸ J.map (algebraMap R L))).toNat
    (sliceNormPolynomial k ((R ⧸ J) ⧸ q) x) ^ e ∣ sliceNormPolynomial k (R ⧸ J) x := by
  intro p L e
  have hd := sliceNormPolynomial_local_factor k (R ⧸ J) q x
  simpa only [Ideal.length_localization_quotient J q] using hd

private def radixWeight {n : ℕ} (d : Fin n → ℕ) (i : Fin n) : ℕ :=
  ∏ j : Fin i.val, (d (Fin.castLE i.isLt.le j) + 1)

private lemma encode_box {k : Type*} [Field k] {n : ℕ} (d : Fin n → ℕ)
    (P : MvPolynomial (Fin n) k) (hP : ∀ i, P.degreeOf i ≤ d i) :
    MvPolynomial.aeval (fun i ↦ (Polynomial.X : k[X]) ^ radixWeight d i) P =
      ∑ i : Fin (∏ j, (d j + 1)), Polynomial.monomial i.val
        (P.coeff (boxMonomial d (finPiFinEquiv.symm i))) := by
  classical
  conv_lhs => rw [← ofBox_coeff hP, ofBox_apply, map_sum]
  rw [← Equiv.sum_comp finPiFinEquiv]
  apply Finset.sum_congr rfl
  intro i _
  simp [aeval_X_pow_left_monomial, Finsupp.weight_eq_sum, finPiFinEquiv_apply, radixWeight]

private theorem radix_coeff {k : Type*} [Field k] {n : ℕ}
    (d : Fin n → ℕ) (P : MvPolynomial (Fin n) k) (hP : ∀ i, P.degreeOf i ≤ d i)
    (i : Fin (∏ j, (d j + 1))) :
    (MvPolynomial.aeval (fun j ↦ (Polynomial.X : k[X]) ^ radixWeight d j) P).coeff i.val =
      P.coeff (boxMonomial d (finPiFinEquiv.symm i)) := by
  classical
  rw [encode_box d P hP, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hji]
  · simp

private theorem radix_height_degree {k : Type*} [Field k] [NumberField k] {n : ℕ}
    (d : Fin n → ℕ) (P : MvPolynomial (Fin n) k) (hP : ∀ i, P.degreeOf i ≤ d i) :
    let E := MvPolynomial.aeval (fun i ↦ (Polynomial.X : k[X]) ^ radixWeight d i) P
    E.natDegree < ∏ j, (d j + 1) ∧ E.logHeight = P.logHeight ∧ (P ≠ 0 → E ≠ 0) := by
  classical
  intro E
  let b := ∏ j, (d j + 1)
  have hb : 0 < b := Finset.prod_pos fun _ _ ↦ Nat.succ_pos _
  have hcoeff (i : Fin b) : E.coeff i.val = P.coeff (boxMonomial d (finPiFinEquiv.symm i)) :=
    radix_coeff d P hP i
  have hdeg : E.natDegree < b := by
    suffices E.natDegree ≤ b - 1 by omega
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro N hN
    rw [show E = _ from encode_box d P hP, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    have hi : i.val ≠ N := by have := i.isLt; change _ < b at this; omega
    simp [Polynomial.coeff_monomial, hi]
  refine ⟨hdeg, ?_, ?_⟩
  · rw [Polynomial.logHeight_eq_coeff_of_natDegree_lt E hdeg, ← Height.logHeight_comp_equiv finPiFinEquiv]
    have hfun : (fun i : Fin b ↦ E.coeff i.val) ∘ finPiFinEquiv =
        fun i ↦ P.coeff (boxMonomial d i) := by
      funext i
      simp only [Function.comp_apply, hcoeff, Equiv.symm_apply_apply]
    rw [hfun, ← MvPolynomial.logHeight_ofBox, ofBox_coeff hP]
  · intro hn hzero
    apply hn
    rw [← ofBox_coeff hP]
    suffices hz : (fun i ↦ P.coeff (boxMonomial d i)) = 0 by rw [hz, map_zero]
    funext i
    simpa [hzero] using (hcoeff (finPiFinEquiv i)).symm


/-- One algebra map on an entire multidegree box preserves both the
coefficient height and every local coefficient norm. Multiplication
remains polynomial multiplication, including at the finite places. -/
theorem exists_coefficientEncoding_of_box {k : Type*} [Field k] [NumberField k] {n : ℕ}
    (d : Fin n → ℕ) :
    ∃ E : MvPolynomial (Fin n) k →ₐ[k] k[X], ∀ (P : MvPolynomial (Fin n) k),
      (∀ j, P.degreeOf j ≤ d j) → (E P).logHeight = P.logHeight ∧ (P ≠ 0 → E P ≠ 0) ∧
        ∀ v : AbsoluteValue k ℝ, (E P).gaussNorm v 1 = ⨆ a, v (P.coeff a) := by
  classical
  let E := MvPolynomial.aeval (R := k) (fun j ↦ (Polynomial.X : k[X]) ^ radixWeight d j)
  refine ⟨E, fun P hP ↦ ?_⟩
  obtain ⟨hdeg, hh, hn⟩ := radix_height_degree d P hP
  refine ⟨hh, hn, fun v ↦ ?_⟩
  rw [Polynomial.gaussNorm_eq_iSup _ _ (zero_le_one' ℝ)]
  simp only [one_pow, mul_one]
  have hb : BddAbove (Set.range (fun a ↦ v (P.coeff a))) := by
    simpa only [Set.range_comp'] using ((AddMonoidAlgebra.coeff P).finite_range.image v).bddAbove
  have hb' : BddAbove (Set.range (fun i ↦ v ((E P).coeff i))) := by
    simpa only [Set.range_comp'] using ((AddMonoidAlgebra.coeff (E P)).finite_range.image v).bddAbove
  apply le_antisymm
  · refine Real.iSup_le (fun i ↦ ?_) (Real.iSup_nonneg (fun _ ↦ v.nonneg _))
    by_cases hi : i < ∏ j, (d j + 1)
    · rw [show (E P).coeff i = _ from radix_coeff d P hP ⟨i, hi⟩]
      exact le_ciSup hb _
    · have hlt : (E P).natDegree < i := hdeg.trans_le (Nat.le_of_not_gt hi)
      simp only [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero]
      exact Real.iSup_nonneg (fun _ ↦ v.nonneg _)
  · refine Real.iSup_le (fun a ↦ ?_) (Real.iSup_nonneg (fun _ ↦ v.nonneg _))
    by_cases ha : a ∈ P.support
    · obtain ⟨m, rfl⟩ := exists_boxMonomial_eq_of_mem_support hP ha
      have h := radix_coeff d P hP (finPiFinEquiv m)
      rw [Equiv.symm_apply_apply] at h
      rw [← h]
      exact le_ciSup hb' _
    · simp only [notMem_support_iff.mp ha, map_zero]
      exact Real.iSup_nonneg (fun _ ↦ v.nonneg _)

/-- A coefficient-height bound for a multivariate factor with its exact
multiplicity. Mixed-radix encoding gives an explicit error depending only
on the multidegree box of the whole polynomial. -/
theorem multivariate_factor_height_with_multiplicity {k : Type*} [Field k] [NumberField k]
    {n : ℕ} (F H : MvPolynomial (Fin n) k) {e : ℕ} (he : 0 < e)
    (hF : F ≠ 0) (hH : H ≠ 0) (hd : F ^ e ∣ H) :
    e * F.logHeight ≤ H.logHeight + Module.finrank ℚ k *
      ((∏ j, (H.degreeOf j + 1) : ℕ) - 1 : ℕ) * Real.log 2 := by
  let d := fun j ↦ H.degreeOf j
  let f := MvPolynomial.aeval (R := k) (fun i ↦ (Polynomial.X : k[X]) ^ radixWeight d i)
  have hbox (j) : F.degreeOf j ≤ d j := by
    obtain ⟨Q, hQ⟩ := hd
    have hnQ : Q ≠ 0 := fun h ↦ hH (by rw [hQ, h, mul_zero])
    change F.degreeOf j ≤ H.degreeOf j
    rw [hQ, degreeOf_mul_eq (pow_ne_zero _ hF) hnQ, degreeOf_pow_eq _ _ _ hF]
    exact (Nat.le_mul_of_pos_left _ he).trans (Nat.le_add_right _ _)
  obtain ⟨_, hfht, hfn⟩ := radix_height_degree d F hbox
  obtain ⟨hdeg, hhht, hhn⟩ := radix_height_degree d H (fun _ ↦ le_rfl)
  have hdiv : f F ^ e ∣ f H := by simpa only [map_pow] using map_dvd f hd
  have h := multiplicity_mul_logHeight_le_of_pow_dvd (f F) (f H) e (hfn hF) (hhn hH) hdiv
  change (f F).logHeight = _ at hfht
  change (f H).logHeight = _ at hhht
  rw [hfht, hhht] at h
  apply h.trans
  gcongr
  exact_mod_cast Nat.le_sub_one_of_lt hdeg

private theorem weighted_degree_mul_eq {k σ : Type*} [Field k] (w : σ → ℕ)
    {F G : MvPolynomial σ k} (hF : F ≠ 0) (hG : G ≠ 0) :
    (F * G).weightedTotalDegree w = F.weightedTotalDegree w + G.weightedTotalDegree w := by
  apply le_antisymm (weightedTotalDegree_mul_le w F G)
  by_contra! h
  have hz := weightedHomogeneousComponent_eq_zero (w := w) _ (F * G) h
  rw [weightedHomogeneousComponent_weightedTotalDegree_add] at hz
  exact (mul_ne_zero ((weightInitialForm_eq_zero_iff w F).not.mpr hF)
    ((weightInitialForm_eq_zero_iff w G).not.mpr hG)) hz

/-- Applied to an indicator weight this controls the degree of any entire
block of variables with the local multiplicity. -/
theorem weighted_degree_factor_with_multiplicity {k σ : Type*} [Field k] (w : σ → ℕ)
    (F H : MvPolynomial σ k) (e : ℕ) (hF : F ≠ 0) (hH : H ≠ 0) (hd : F ^ e ∣ H) :
    e * F.weightedTotalDegree w ≤ H.weightedTotalDegree w := by
  obtain ⟨Q, hQ⟩ := hd
  have hnQ : Q ≠ 0 := fun h ↦ hH (by rw [hQ, h, mul_zero])
  have hpow (l : ℕ) : l * F.weightedTotalDegree w ≤ (F ^ l).weightedTotalDegree w := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ, Nat.succ_mul, weighted_degree_mul_eq w (pow_ne_zero _ hF) hF]
      exact Nat.add_le_add_right ih _
  rw [hQ, weighted_degree_mul_eq w (pow_ne_zero _ hF) hnQ]
  exact (hpow e).trans (Nat.le_add_right _ _)

/-- For any finite cut algebra, in any ambient dimension, the norm form
of the selected residue field, with the original local intersection
multiplicity, satisfies all block-degree bounds and a global joint
coefficient-height bound against the norm form of the whole slice. -/
theorem finiteSlice_selected_normForm_bounds (k R : Type*) [Field k] [NumberField k]
    [CommRing R] [Algebra k R] (J : Ideal R) [Module.Finite k (R ⧸ J)]
    (q : Ideal (R ⧸ J)) [q.IsMaximal] {n : ℕ} (x : Fin n → R ⧸ J) :
    let p := q.comap (Ideal.Quotient.mk J)
    let L := Localization.AtPrime p
    let e := (Module.length L (L ⧸ J.map (algebraMap R L))).toNat
    let F := (finSuccEquiv k n).symm (sliceNormPolynomial k ((R ⧸ J) ⧸ q) x)
    let H := (finSuccEquiv k n).symm (sliceNormPolynomial k (R ⧸ J) x)
    F ^ e ∣ H ∧ (∀ w : Fin (n + 1) → ℕ, e * F.weightedTotalDegree w ≤ H.weightedTotalDegree w) ∧
      e * F.logHeight ≤ H.logHeight + Module.finrank ℚ k *
        ((∏ j, (H.degreeOf j + 1) : ℕ) - 1 : ℕ) * Real.log 2 := by
  classical
  intro p L e F H
  have hd := finiteSlice_normForm_pow_dvd k R J q x
  have hd' : F ^ e ∣ H := by simpa only [map_pow] using map_dvd (finSuccEquiv k n).symm hd
  have hF : F ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv k n).symm.injective).mpr
    (sliceNormPolynomial_monic k _ x).ne_zero
  have hH : H ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv k n).symm.injective).mpr
    (sliceNormPolynomial_monic k _ x).ne_zero
  have : IsArtinianRing (R ⧸ J) := IsArtinianRing.of_finite k _
  have he : 0 < e := by
    change 0 < (Module.length L (L ⧸ J.map (algebraMap R L))).toNat
    rw [← Ideal.length_localization_quotient J q]
    exact ENat.toNat_pos Module.length_pos.ne' Module.length_ne_top
  exact ⟨hd', fun w ↦ weighted_degree_factor_with_multiplicity w F H e hF hH hd',
    multivariate_factor_height_with_multiplicity F H he hF hH hd'⟩

end GonalityDensity

#print axioms GonalityDensity.finiteSlice_normForm_pow_dvd

#print axioms GonalityDensity.multivariate_factor_height_with_multiplicity
#print axioms GonalityDensity.finiteSlice_selected_normForm_bounds
