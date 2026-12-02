import DensityMordellLangUniformPivotTraceRows
import DensityMordellLangGenericTracePivotLayout

namespace GonalityDensity

open Matrix MvPolynomial Finset Height

set_option maxHeartbeats 1000000

/-- Uniform exact coefficient matrices from redundant spanning data. Both
the generic pivot and the selected component can vary with the input. -/
theorem exists_uniform_selected_rows_of_spanning
    {k σ B : Type*} [Field k] [NumberField k] {r : ℕ}
    [Fintype σ] [Fintype B] (D d : ℕ) (v : B → List σ) :
    ∃ C : ℝ, 0 ≤ C ∧
      let R := MvPolynomial (Fin r) k
      let K := FractionRing R
      let f := algebraMap R K
      ∀ {A L : Type*} [CommRing A] [Algebra K A] [Module.Finite K A] [Fintype L]
        (p : MaximalSpectrum A) (q : (B → K) →ₗ[K] A) (_ : Function.Surjective q)
        (Z : Matrix B L R) (_ : q.ker = (Z.map f).mulVecLin.range)
        (x : σ → A) (t : A) (a : R) (_ : a ≠ 0)
        (M : Option σ → Matrix B B R)
        (_ : ∀ l, (Algebra.lmul K A (f a • l.elim t x)).comp q = q.comp ((M l).map f).mulVecLin)
        (Q : Polynomial R) (_ : Q.natDegree ≤ d)
        (_ : ∀ z : A, Ideal.Quotient.mk p.asIdeal z = 0 ↔
          ∀ i : B, Algebra.trace K A (Polynomial.aeval t (Q.map f) * z * ((v i).map x).prod) = 0)
        (H : ℝ) (_ : 0 ≤ H),
      let I := Unit ⊕ (B × L) ⊕ (Option σ × B × B) ⊕ Fin (d+1)
      let y : I → R := Sum.elim (fun _ ↦ a)
        (Sum.elim (fun p ↦ Z p.1 p.2)
          (Sum.elim (fun p ↦ M p.1 p.2.1 p.2.2) (fun n ↦ Q.coeff n.val)))
      (∀ i, (y i).totalDegree ≤ D) → (∀ i e, Height.logHeight₁ ((y i).coeff e) ≤ H) →
      ∀ {J : Type*} [Fintype J] (w : J → List σ) (s : ℕ), (∀ j, (w j).length = s) →
        ∃ (m : Type) (_ : Fintype m) (N : Matrix m J k),
          (∀ i, Height.logHeightAff (N.row i) ≤ (s+2) * C * (1+H)) ∧
          ∀ c : J → k, N *ᵥ c = 0 ↔ Ideal.Quotient.mk p.asIdeal
            (∑ l, f (MvPolynomial.C (c l)) • ((w l).map x).prod) = 0 := by
  classical
  let b := Fintype.card B
  let P := Fin (b+1)
  let I₀ (n : P) := Fin n.val
  let I₁ (n : P) := Fin (b - n.val)
  choose C hC hA using fun n : P ↦
    exists_uniform_selected_rows_on_pivot (k := k) (r := r) (ι := I₀ n) (κ := I₁ n) D d v
  let L₀ (n : P) := PivotTraceInput (I₀ n) (I₁ n) σ d × criticalLowMonomials (Fin r) D
  let T (n : P) : ℝ := max 1 (Fintype.card (L₀ n) : ℕ)
  let U := ∑ n : P, C n * T n
  have hT (n : P) : 1 ≤ T n := by dsimp [T]; exact_mod_cast le_max_left 1 (Fintype.card (L₀ n))
  have hCT (n : P) : 0 ≤ C n * T n := mul_nonneg (hC n) (zero_le_one.trans (hT n))
  refine ⟨U,Finset.sum_nonneg (fun n _ ↦ hCT n),?_⟩
  intro R K f A L _ _ _ _ p q hq Z hker x t a ha M hM Q hQ htest H hH I y hyD hyH J _ w s hw
  obtain ⟨n,e,c,hd,hrange⟩ := exists_complete_relation_pivot_layout (Z.map f)
  let g : PivotTraceInput (I₀ n) (I₁ n) σ d → R := Sum.elim (fun _ ↦ a)
    (Sum.elim (fun p ↦ Z (e p.1) (c p.2))
      (Sum.elim (fun p ↦ M p.1 (e p.2.1) (e p.2.2)) (fun n ↦ Q.coeff n.val)))
  have hy : ∃ η : PivotTraceInput (I₀ n) (I₁ n) σ d → I, g = y ∘ η := by
    refine ⟨(fun u ↦ match u with
      | .inl z => .inl z
      | .inr (.inl p) => .inr (.inl (e p.1,c p.2))
      | .inr (.inr (.inl p)) => .inr (.inr (.inl (p.1,e p.2.1,e p.2.2)))
      | .inr (.inr (.inr j)) => .inr (.inr (.inr j))),?_⟩
    funext l
    rcases l with l | (l | (l | l)) <;> rfl
  obtain ⟨η,hη⟩ := hy
  have hg (i : PivotTraceInput (I₀ n) (I₁ n) σ d) : (g i).totalDegree ≤ D := by rw [hη]; exact hyD _
  let qe := q.comp (LinearEquiv.piCongrLeft' K (fun _ : I₀ n ⊕ I₁ n ↦ K) e).toLinearMap
  have hqe : Function.Surjective qe := hq.comp (LinearEquiv.surjective _)
  let Ze := Z.submatrix e c
  have hqZ : qe.ker = (Ze.map f).mulVecLin.range := by
    have hh := reindexed_relation_range_eq_ker e ((Z.map f).submatrix id c) q (hker.trans hrange.symm)
    exact hh
  have hZdet : f ((Ze.submatrix Sum.inl id).det) ≠ 0 := by
    rw [f.map_det]
    exact hd
  have hMe (l : Option σ) : (Algebra.lmul K A (f a • l.elim t x)).comp qe =
      qe.comp (((M l).submatrix e e).map f).mulVecLin :=
    reindexed_multiplication_intertwines e q ((M l).map f) _ (hM l)
  have hc' (j : Fin (d+1)) : Q.coeff j.val = g (.inr (.inr (.inr j))) := rfl
  obtain ⟨m,hm,N,hN,hExact⟩ := hA n g hg p qe hqe hqZ hZdet ha x t Q hQ hc' hMe htest w s hw
  refine ⟨m,hm,N,fun i ↦ (hN i).trans ?_,hExact⟩
  let Hg := Height.logHeightAff (fun b : L₀ n ↦ (g b.1).coeff b.2.val)
  have hHg : Hg ≤ T n * H := by
    refine (Height.logHeightAff_le_sum_logHeight₁ _).trans ?_
    have hh := Finset.sum_le_sum (s := (univ : Finset (L₀ n)))
      (g := fun _ ↦ H) (fun j _ ↦ (show Height.logHeight₁ ((g j.1).coeff j.2.val) ≤ H by
        rw [hη]
        exact hyH _ _))
    exact hh.trans (by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by dsimp [T]; exact_mod_cast le_max_right 1 (Fintype.card (L₀ n))) hH)
  have hU : C n * T n ≤ U := single_le_sum (f := fun z ↦ C z * T z) (fun z _ ↦ hCT z) (mem_univ n)
  change (↑s+2) * C n * (1+Hg) ≤ (↑s+2) * U * (1+H)
  calc
    _ ≤ (↑s+2) * (C n * T n) * (1+H) := by
      have hh : 1+Hg ≤ T n * (1+H) := by linarith [hT n,hHg]
      simp only [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (hC n)) (by positivity)
    _ ≤ _ := by gcongr

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_selected_rows_of_spanning
