import DensityMordellLangHomogeneousSelectedRows

namespace GonalityDensity

open Matrix MvPolynomial Finset Height

/-- The selected-residue row constant depends only on the common cut degree
cap, number field and dimensions, even as the individual cut degrees vary. -/
theorem exists_uniform_homogeneous_selected_rows_of_degreeCap
    {k σ ι : Type*} [Field k] [NumberField k]
    [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {r : ℕ} (D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (d : ι → ℕ) (_ : ∀ i, d i ≤ D)
        (F : ι → MvPolynomial (σ ⊕ Fin r) k) (_ : ∀ i, (F i).IsHomogeneous (d i)),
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
  let S : ℕ := 2^(Fintype.card (σ ⊕ Fin r)*D)
  have hS : 1 ≤ S := Nat.one_le_pow _ _ (by decide)
  choose C hC hA using fun d : ι → Fin (D+1) ↦
    exists_uniform_homogeneous_selected_rows (k := k) (σ := σ) (r := r)
      (fun i ↦ (d i).val) D (fun i ↦ Nat.le_of_lt_succ (d i).isLt) S hS
  refine ⟨∑ d, C d,Finset.sum_nonneg (fun d _ ↦ hC d),?_⟩
  intro d hd F hF hCenter R K I A x H p J _ w s hw
  let e (i : ι) : Fin (D+1) := ⟨d i, Nat.lt_succ_of_le (hd i)⟩
  have hSF (i : ι) : (F i).support.card ≤ S := by
    refine (card_support_le_two_pow _).trans (Nat.pow_le_pow_right (by decide) ?_)
    calc
      _ ≤ ∑ _ : σ ⊕ Fin r, D := Finset.sum_le_sum (fun j _ => (degreeOf_le_totalDegree _ _).trans
        ((hF i).totalDegree_le.trans (hd i)))
      _ = _ := by simp
  obtain ⟨m,hm,N,hN,hExact⟩ := hA e F hF hSF hCenter p w s hw
  have hC' : C e ≤ ∑ d, C d := single_le_sum (f := C) (fun d _ ↦ hC d) (mem_univ e)
  refine ⟨m,hm,N,fun i ↦ (hN i).trans ?_,hExact⟩
  have hH : 0 ≤ H := Height.logHeightAff_nonneg _
  gcongr

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_homogeneous_selected_rows_of_degreeCap
