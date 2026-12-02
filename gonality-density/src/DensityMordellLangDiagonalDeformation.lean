import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Diagonal deformation of a square polynomial system -/

namespace GonalityDensity

open MvPolynomial Finset
open scoped Polynomial

variable {K σ : Type*} [Field K]

/-- At parameter zero this cut is the original equation. At parameter one
it is the pure power of its indexed variable. -/
noncomputable def diagonalDeformation (f : σ → MvPolynomial σ K) (e : σ → ℕ)
    (i : σ) : MvPolynomial σ K[X] :=
  C (1 - Polynomial.X) * map Polynomial.C (f i) + C Polynomial.X * X i ^ e i

@[simp]
theorem diagonalDeformation_eval_zero (f : σ → MvPolynomial σ K) (e : σ → ℕ) (i : σ) :
    map (Polynomial.evalRingHom (0 : K)) (diagonalDeformation f e i) = f i := by
  simp [diagonalDeformation]
  ext a
  simp [coeff_map]

@[simp]
theorem diagonalDeformation_eval_one (f : σ → MvPolynomial σ K) (e : σ → ℕ) (i : σ) :
    map (Polynomial.evalRingHom (1 : K)) (diagonalDeformation f e i) = X i ^ e i := by
  simp [diagonalDeformation]

/-- The diagonal deformation preserves the prescribed degree bounds in the
fibre variables over the rational function field in the new parameter. -/
theorem degree_diagonalDeformation_generic_le (f : σ → MvPolynomial σ K) (e : σ → ℕ)
    (he : ∀ i, (f i).totalDegree ≤ e i) (i : σ) :
    (map (algebraMap K[X] (FractionRing K[X])) (diagonalDeformation f e i)).totalDegree ≤ e i := by
  have hb : (diagonalDeformation f e i).totalDegree ≤ e i := by
    unfold diagonalDeformation
    apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    · apply le_trans (totalDegree_mul (C (1 - Polynomial.X)) (map Polynomial.C (f i)))
      rw [totalDegree_C, zero_add]
      exact (Finset.sup_mono (f := fun a : σ →₀ ℕ ↦ a.sum (fun _ n ↦ n))
        (support_map_subset Polynomial.C (f i))).trans (he i)
    · apply le_trans (totalDegree_mul (C Polynomial.X) (X i ^ e i))
      simp
  exact (Finset.sup_mono (f := fun a : σ →₀ ℕ ↦ a.sum (fun _ n ↦ n))
    (support_map_subset (algebraMap K[X] (FractionRing K[X])) _)).trans hb

variable [Fintype σ]

/-- A square family with the identity as its degree-layer coefficient
matrix after specialization spans that layer over the parameter field. -/
theorem mem_span_generic_degree_layer_of_identity {L : ℕ}
    (P : {a : σ →₀ ℕ // a.degree = L} → MvPolynomial σ K[X])
    (t : K) (hP : ∀ a, map (Polynomial.evalRingHom t) (P a) = monomial a.val 1)
    (a : σ →₀ ℕ) (ha : a.degree = L) :
    (monomial a (1 : FractionRing K[X])) ∈
      Submodule.span (FractionRing K[X]) (Set.range (fun b ↦
        homogeneousComponent L (map (algebraMap K[X] (FractionRing K[X])) (P b)))) := by
  classical
  let J := {a : σ →₀ ℕ // a.degree = L}
  have hfin : {a : σ →₀ ℕ | a.degree = L}.Finite := by
    simp only [Finsupp.degree_eq_weight_one]
    exact Finsupp.finite_of_nat_weight_eq (fun _ : σ ↦ 1) (by simp) L
  let : Fintype J := hfin.fintype
  let E := FractionRing K[X]
  let φ : K[X] →+* E := algebraMap K[X] E
  let A : Matrix J J K[X] := Matrix.of (fun r c ↦ (P c).coeff r.val)
  have hA : A.map (Polynomial.evalRingHom t) = 1 := by
    ext r c
    change (Polynomial.evalRingHom t) ((P c).coeff r.val) = (1 : Matrix J J K) r c
    rw [← coeff_map, hP c, coeff_monomial, Matrix.one_apply]
    by_cases hr : r = c
    · simp [hr]
    · have hval : c.val ≠ r.val := fun h ↦ hr (Subtype.ext h.symm)
      simp [hr, hval]
  have hdet : A.det ≠ 0 := by
    intro hz
    have hh := (Polynomial.evalRingHom t).map_det A
    rw [hz, map_zero] at hh
    change (0 : K) = (A.map (Polynomial.evalRingHom t)).det at hh
    rw [hA, Matrix.det_one] at hh
    exact zero_ne_one hh
  let B : Matrix J J E := A.map φ
  have hB : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← show φ A.det = B.det from φ.map_det A]
    intro h
    exact hdet (IsFractionRing.injective K[X] E (h.trans (map_zero φ).symm))
  let H (b : J) : MvPolynomial σ E := homogeneousComponent L (map φ (P b))
  let a' : J := ⟨a, ha⟩
  have hsum : ∑ b : J, B⁻¹ b a' • H b = monomial a (1 : E) := by
    ext r
    simp only [coeff_sum, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_monomial]
    by_cases hr : r.degree = L
    · let r' : J := ⟨r, hr⟩
      have hh := congrArg (fun M : Matrix J J E ↦ M r' a') (B.mul_nonsing_inv hB)
      rw [Matrix.mul_apply, Matrix.one_apply] at hh
      simp only [H, coeff_homogeneousComponent, hr, ite_true, coeff_map]
      have hentry (b : J) : φ ((P b).coeff r) = B r' b := rfl
      simp only [hentry]
      simp_rw [mul_comm (B⁻¹ _ _)]
      have heq : r' = a' ↔ a = r := ⟨fun h ↦ (congrArg Subtype.val h).symm,
        fun h ↦ Subtype.ext h.symm⟩
      simpa only [heq] using hh
    · have har : a ≠ r := fun h ↦ hr (h ▸ ha)
      simp [H, coeff_homogeneousComponent, hr, har]
  rw [← hsum]
  exact Submodule.sum_mem _ (fun b _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self b)))

/-- Every monomial at the critical degree has a pure power divisor. -/
theorem exists_diagonal_pivot (e : σ → ℕ) (a : σ →₀ ℕ)
    (ha : a.degree = 1 + ∑ i, (e i - 1)) : ∃ i, e i ≤ a i := by
  classical
  by_contra! h
  have hh : ∑ i, a i ≤ ∑ i, (e i - 1) := sum_le_sum (fun i _ ↦ by have := h i; omega)
  rw [← Finsupp.degree_eq_sum, ha] at hh
  omega

/-- At the critical degree, monomial multiples of the deformed cuts span
the full homogeneous layer over the generic parameter field. This uses
a minor specializing to the identity at the pure-power fibre. -/
theorem monomial_mem_span_generic_diagonalDeformation (f : σ → MvPolynomial σ K) (e : σ → ℕ)
    (a : σ →₀ ℕ) (ha : a.degree = 1 + ∑ i, (e i - 1)) :
    let E := FractionRing K[X]
    let L := 1 + ∑ i, (e i - 1)
    let T := {t : σ × (σ →₀ ℕ) | t.2.degree + e t.1 = L}
    (monomial a (1 : E)) ∈ Submodule.span E
      ((fun t : σ × (σ →₀ ℕ) ↦ homogeneousComponent L
        (monomial t.2 1 * map (algebraMap K[X] E) (diagonalDeformation f e t.1))) '' T) := by
  classical
  dsimp only
  let L := 1 + ∑ i, (e i - 1)
  let J := {a : σ →₀ ℕ // a.degree = L}
  choose i hi using fun a : J ↦ exists_diagonal_pivot e a.val a.property
  let s (a : J) := a.val - Finsupp.single (i a) (e (i a))
  have hs (b : J) : s b + Finsupp.single (i b) (e (i b)) = b.val :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (hi b))
  have hdeg (b : J) : (s b).degree + e (i b) = L := by
    have hh := congrArg Finsupp.degree (hs b)
    simpa only [map_add, Finsupp.degree_single, b.property] using hh
  let P (b : J) : MvPolynomial σ K[X] := monomial (s b) 1 * diagonalDeformation f e (i b)
  have hP (b : J) : map (Polynomial.evalRingHom (1 : K)) (P b) = monomial b.val 1 := by
    simp only [P, map_mul, map_monomial, map_one, diagonalDeformation_eval_one,
      X_pow_eq_monomial, monomial_mul_monomial, mul_one, hs]
  apply (Submodule.span_mono ?_) (mem_span_generic_degree_layer_of_identity P 1 hP a ha)
  rintro _ ⟨b, rfl⟩
  refine ⟨(i b, s b), hdeg b, ?_⟩
  simp only [P, map_mul, map_monomial, map_one]
  rfl

omit [Fintype σ] in
private theorem homogeneousComponent_monomial_shift {E : Type*} [Field E]
    (p : MvPolynomial σ E) (s : σ →₀ ℕ) {d L : ℕ} (h : s.degree + d = L) :
    homogeneousComponent L (monomial s 1 * p) = monomial s 1 * homogeneousComponent d p := by
  ext a
  rw [coeff_homogeneousComponent, coeff_monomial_mul', coeff_monomial_mul']
  by_cases ha : s ≤ a
  · have hh := congrArg Finsupp.degree (tsub_add_cancel_of_le ha)
    rw [map_add] at hh
    have hab : a.degree = L ↔ (a - s).degree = d := by omega
    simp [ha, hab, coeff_homogeneousComponent]
  · simp [ha]

/-- Every homogeneous polynomial at the critical degree lies in the ideal
generated by the leading forms of the generic deformed cuts. -/
theorem homogeneous_mem_generic_diagonalDeformation_ideal
    (f : σ → MvPolynomial σ K) (e : σ → ℕ) :
    ∀ p : MvPolynomial σ (FractionRing K[X]), p.IsHomogeneous (1 + ∑ i, (e i - 1)) →
      p ∈ Ideal.span (Set.range (fun i ↦ homogeneousComponent (e i)
        (map (algebraMap K[X] (FractionRing K[X])) (diagonalDeformation f e i)))) := by
  classical
  intro p hp
  let E := FractionRing K[X]
  let L := 1 + ∑ i, (e i - 1)
  let F (i : σ) : MvPolynomial σ E := map (algebraMap K[X] E) (diagonalDeformation f e i)
  let I := Ideal.span (Set.range (fun i ↦ homogeneousComponent (e i) (F i)))
  have hmono (a : σ →₀ ℕ) (ha : a.degree = L) : monomial a 1 ∈ I := by
    have hh := monomial_mem_span_generic_diagonalDeformation f e a ha
    apply (Submodule.span_le.mpr ?_ : _ ≤ I.restrictScalars E) hh
    rintro _ ⟨⟨i,s⟩, hs, rfl⟩
    change homogeneousComponent L (monomial s 1 * F i) ∈ I
    rw [homogeneousComponent_monomial_shift _ _ hs]
    exact I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i))
  rw [p.as_sum]
  apply Submodule.sum_mem
  intro a ha
  have hb : a.degree = L := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp ha)
  have hc : p.coeff a • (monomial a (1 : E)) = monomial a (p.coeff a) := by
    simp [smul_monomial, smul_eq_mul]
  rw [← hc]
  exact (I.restrictScalars E).smul_mem _ (hmono a hb)

end GonalityDensity

#print axioms GonalityDensity.diagonalDeformation_eval_zero
#print axioms GonalityDensity.degree_diagonalDeformation_generic_le
#print axioms GonalityDensity.monomial_mem_span_generic_diagonalDeformation

#print axioms GonalityDensity.homogeneous_mem_generic_diagonalDeformation_ideal
