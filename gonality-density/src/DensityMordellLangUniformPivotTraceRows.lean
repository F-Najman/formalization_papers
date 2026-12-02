import DensityMordellLangPivotTraceFamily
import DensityMordellLangScaledPivotBasis
import DensityMordellLangSelectedTraceWordRows

namespace GonalityDensity

open Matrix MvPolynomial Finset Height AdmissibleAbsValues

set_option maxHeartbeats 800000

/-- Bounded polynomial data for a complete generic pivot and a selected-residue
multiplier give uniformly bounded exact rows for arbitrary homogeneous words. -/
theorem exists_uniform_selected_rows_on_pivot
    {k ι κ σ B : Type*} [Field k] [NumberField k] {r : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype σ] [Fintype B]
    (D d : ℕ) (v : B → List σ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : PivotTraceInput ι κ σ d → MvPolynomial (Fin r) k)
        (hg : ∀ l, (g l).totalDegree ≤ D),
      let R := MvPolynomial (Fin r) k
      let K := FractionRing R
      let f := algebraMap R K
      let a := g (.inl ())
      let Z : Matrix (ι ⊕ κ) ι R := fun i j ↦ g (.inr (.inl (i,j)))
      let M (l : Option σ) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
        fun i j ↦ g (.inr (.inr (.inl (l,i,j))))
      ∀ {A : Type*} [CommRing A] [Algebra K A] [Module.Finite K A]
        (p : MaximalSpectrum A) (q : (ι ⊕ κ → K) →ₗ[K] A)
        (hq : Function.Surjective q) (hker : q.ker = (Z.map f).mulVecLin.range)
        (hdet : f ((Z.submatrix Sum.inl id).det) ≠ 0) (ha : a ≠ 0)
        (x : σ → A) (t : A) (Q : Polynomial R) (hQ : Q.natDegree ≤ d)
        (hc : ∀ j : Fin (d+1), Q.coeff j.val = g (.inr (.inr (.inr j))))
        (hM : ∀ l, (Algebra.lmul K A (f a • l.elim t x)).comp q = q.comp ((M l).map f).mulVecLin)
        (htest : ∀ z : A, Ideal.Quotient.mk p.asIdeal z = 0 ↔
          ∀ i : B, Algebra.trace K A (Polynomial.aeval t (Q.map f) * z * ((v i).map x).prod) = 0),
      let H := Height.logHeightAff
        (fun b : PivotTraceInput ι κ σ d × criticalLowMonomials (Fin r) D ↦ (g b.1).coeff b.2.val)
      ∀ {J : Type*} [Fintype J] (w : J → List σ) (s : ℕ), (∀ j, (w j).length = s) →
        ∃ (m : Type) (_ : Fintype m) (N : Matrix m J k),
          (∀ i, Height.logHeightAff (N.row i) ≤ (s+2) * C * (1+H)) ∧
          ∀ c : J → k, N *ᵥ c = 0 ↔ Ideal.Quotient.mk p.asIdeal
            (∑ l, f (MvPolynomial.C (c l)) • ((w l).map x).prod) = 0 := by
  classical
  obtain ⟨E,C₀,C₁,h₀,h₁,hArith⟩ :=
    exists_uniform_pivotTraceMatrices_bounds (k := k) (τ := Fin r) (ι := ι) (κ := κ) D d v
  let S := (criticalLowMonomials (Fin r) E).card
  let T₀ : ℝ := totalWeight k * Real.log (max 1 (Fintype.card κ : ℕ))
  let T₁ : ℝ := totalWeight k * Real.log (max 1 (Fintype.card κ * S : ℕ))
  have hT₀ : 0 ≤ T₀ := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast le_max_left 1 (Fintype.card κ)))
  have hT₁ : 0 ≤ T₁ := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast le_max_left 1 (Fintype.card κ * S)))
  let C := T₀ + T₁ + C₀ + C₁
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro g hg R K f a Z M A _ _ _ p q hq hker hdet ha x t Q hQ hc hM htest H J _ w s hw
  obtain ⟨b,hb⟩ := exists_basis_of_scaled_pivot_multiplication f Z q hq hker hdet
    (fun l : Option σ ↦ l.elim t x) a M hM
  let δ := (Z.submatrix Sum.inl id).det * a
  have hδ : δ ≠ 0 := mul_ne_zero (fun h ↦ hdet (by rw [h,map_zero])) ha
  have hB (l : Option σ) : pivotTraceGenerator g l = pivotMultiplicationMatrix Z (M l) := rfl
  have hD : pivotTraceDenominator g = δ := rfl
  let ρ : A →ₐ[K] Matrix κ κ K :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul K A)
  have he (l : Option σ) : f.mapMatrix (pivotTraceGenerator g l) = ρ (f δ • l.elim t x) := hb l
  let T := pivotTraceMatrices v g
  let W (i : B) := ((v i).map x).prod
  have hT (l : Unit ⊕ σ ⊕ B) :
      f.mapMatrix (T l) = ρ
        (Sum.elim (fun _ ↦ f (δ^d) • Polynomial.aeval t (Q.map f))
          (Sum.elim (fun x' ↦ f δ • x x') (fun i ↦ f (δ^(v i).length) • W i)) l) := by
    cases l with
    | inl l =>
      have h := scaledPolynomialMatrixEval_map f ρ δ (pivotTraceGenerator g none) t (he none) Q d hQ
      rw [← map_pow f] at h
      have hT₀ : T (.inl l) = scaledPolynomialMatrixEval δ (pivotTraceGenerator g none) Q d := by
        unfold T pivotTraceMatrices scaledPolynomialMatrixEval
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro j _
        rw [hc j,hD]
      rw [hT₀]
      exact h
    | inr l =>
      cases l with
      | inl l => exact he (some l)
      | inr i =>
        have h := scaledMultiplicationWord_map f ρ δ (fun l ↦ pivotTraceGenerator g (some l)) x
          (fun l ↦ he (some l)) (v i)
        rw [← map_pow f] at h
        exact h
  let U := ((Unit ⊕ σ ⊕ B) × κ × κ) × criticalLowMonomials (Fin r) E
  let V (u : U) := (T u.1.1 u.1.2.1 u.1.2.2).coeff u.2.val
  have hSupp (l : Unit ⊕ σ ⊕ B) (i j : κ) :
      (T l i j).support ⊆ criticalLowMonomials (Fin r) E := fun a ha ↦
    (mem_criticalLowMonomials E a).2 ((le_totalDegree ha).trans ((hArith g hg).1 l i j))
  have hVS (l : Unit ⊕ σ ⊕ B) (i j : κ) (e : Fin r →₀ ℕ) :
      (T l i j).coeff e = 0 ∨ ∃ u, (T l i j).coeff e = V u := by
    by_cases h : (T l i j).coeff e = 0
    · exact Or.inl h
    · exact Or.inr ⟨((l,i,j),⟨e,hSupp l i j (mem_support_iff.mpr h)⟩),rfl⟩
  have hV : Height.logHeightAff V ≤ C₀ + C₁ * H :=
    (hArith g hg).2 (fun u : U ↦ u.1) (fun u ↦ u.2.val)
  obtain ⟨m,hm,N,hN,hExact⟩ := exists_selected_traceWordRows p (Polynomial.aeval t (Q.map f)) W
    htest x w s hw b (δ^d) δ (fun i ↦ δ^(v i).length) (pow_ne_zero _ hδ) hδ
    (fun i ↦ pow_ne_zero _ hδ) T hT V hVS S (fun l i j ↦ card_le_card (hSupp l i j))
  refine ⟨m,hm,N,fun i ↦ (hN i).trans ?_,hExact⟩
  change T₀ + (↑s+2) * (T₁ + Height.logHeightAff V) ≤ (↑s+2) * C * (1+H)
  have hH := Height.logHeightAff_nonneg
    (fun b : PivotTraceInput ι κ σ d × criticalLowMonomials (Fin r) D ↦ (g b.1).coeff b.2.val)
  change 0 ≤ H at hH
  calc
    _ ≤ (↑s+2) * (T₀ + T₁ + C₀ + C₁ * H) := by
      have hh : T₀ ≤ (↑s+2) * T₀ := le_mul_of_one_le_left hT₀ (by linarith [Nat.cast_nonneg (α := ℝ) s])
      nlinarith [mul_le_mul_of_nonneg_left hV (show 0 ≤ (s : ℝ)+2 by positivity)]
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr
      dsimp [C]
      nlinarith [mul_nonneg hT₀ hH, mul_nonneg hT₁ hH, mul_nonneg h₀ hH]

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_selected_rows_on_pivot
