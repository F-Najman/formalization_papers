import DensityMordellLangLeadingOrder
import DensityMordellLangVolumeHomogeneity
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# Separate weight degrees from growth on the positive integer grid
-/

open MvPolynomial

namespace GonalityDensity

noncomputable section

private theorem exists_eval_nat_ne_zero_fin {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (hP : P ≠ 0) :
    ∃ w : Fin n → ℕ, (∀ i, 0 < w i) ∧ MvPolynomial.eval (fun i => (w i : ℝ)) P ≠ 0 := by
  classical
  by_contra! h
  let N := P.totalDegree + 1
  let S := (Finset.range N).image (fun j => ((j + 1 : ℕ) : ℝ))
  have hS : S.card = N := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range N
    · intro a b h
      change ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) at h
      exact Nat.add_right_cancel (by exact_mod_cast h)
  have hFilter : ((Fintype.piFinset fun _ : Fin n => S).filter
      (fun x => MvPolynomial.eval x P = 0)) = Fintype.piFinset (fun _ : Fin n => S) := by
    apply Finset.filter_eq_self.mpr
    intro w hw
    have hMem (i : Fin n) : w i ∈ S := (Fintype.mem_piFinset.mp hw) i
    have hCast (i : Fin n) : ∃ j : ℕ, ((j + 1 : ℕ) : ℝ) = w i := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hMem i)
      exact ⟨j, hj⟩
    choose j hj using hCast
    simpa only [hj] using h (fun i => j i + 1) (fun _ => Nat.zero_lt_succ _)
  have hSZ := MvPolynomial.schwartz_zippel_totalDegree hP S
  rw [hFilter, Fintype.card_piFinset_const, Nat.cast_pow, hS] at hSZ
  have hN : (0 : ℚ≥0) < N := by positivity
  rw [div_self (pow_ne_zero _ hN.ne'), le_div_iff₀ hN, one_mul] at hSZ
  have hN' : N ≤ P.totalDegree := by exact_mod_cast hSZ
  omega

/-- A nonzero polynomial over the reals is nonzero on some positive integer grid point. -/
theorem exists_eval_nat_ne_zero {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ) (hP : P ≠ 0) :
    ∃ w : σ → ℕ, (∀ i, 0 < w i) ∧ MvPolynomial.eval (fun i => (w i : ℝ)) P ≠ 0 := by
  let e := Fintype.equivFin σ
  have hRename : MvPolynomial.rename e P ≠ 0 := by
    intro h
    exact hP ((MvPolynomial.rename_injective _ e.injective) (h.trans (map_zero _).symm))
  obtain ⟨w, hw, hW⟩ := exists_eval_nat_ne_zero_fin _ hRename
  rw [MvPolynomial.eval_rename] at hW
  exact ⟨w ∘ e, fun i => hw (e i), hW⟩

/-- A uniform bound on the integer grid implies the corresponding bound in each separate weight. -/
theorem degreeOf_le_of_abs_eval_nat_le {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (r : σ → ℕ) (C : ℝ)
    (hEval : ∀ w : σ → ℕ, (∀ i, 0 < w i) →
      |MvPolynomial.eval (fun i => (w i : ℝ)) P| ≤ C * ∏ i, (w i : ℝ) ^ r i) :
    ∀ i, P.degreeOf i ≤ r i := by
  classical
  intro i
  by_cases hP : P = 0
  · simp [hP]
  let e := Equiv.optionSubtypeNe i
  let R := MvPolynomial.rename e.symm P
  let Q := MvPolynomial.optionEquivLeft ℝ {j // j ≠ i} R
  have hQ : Q ≠ 0 := by
    intro h
    apply hP
    exact (MvPolynomial.rename_injective _ e.symm.injective)
      ((MvPolynomial.optionEquivLeft ℝ {j // j ≠ i}).injective (h.trans (map_zero _).symm))
  obtain ⟨w, hw, hW⟩ := exists_eval_nat_ne_zero Q.leadingCoeff
    (Polynomial.leadingCoeff_ne_zero.mpr hQ)
  let w' : {j // j ≠ i} → ℝ := fun j => w j
  let Ψ := Q.map (MvPolynomial.eval w')
  have hDegree : Ψ.natDegree = P.degreeOf i := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hW]
    exact (MvPolynomial.degreeOf_eq_natDegree i P).symm
  rw [← hDegree]
  let v (j : σ) := Option.elim (e.symm j) 1 w
  let D := C * ∏ j ∈ Finset.univ.erase i, (v j : ℝ) ^ r j
  apply natDegree_le_of_eventually_abs_eval_le_mul_pow Ψ (r i) 1 D
  intro n hn
  let u (j : σ) := Option.elim (e.symm j) n w
  have hu : ∀ j, 0 < u j := by
    intro j
    cases hje : e.symm j with
    | none => simpa only [u, hje, Option.elim] using (show 0 < n by omega)
    | some j => simpa only [u, hje, Option.elim] using hw j
  have hApp : Ψ.eval (n : ℝ) = MvPolynomial.eval (fun j => (u j : ℝ)) P := by
    rw [← MvPolynomial.optionEquivLeft_elim_eval ℝ _ w' (n : ℝ) R, MvPolynomial.eval_rename]
    have hInput : (fun x => x.elim (n : ℝ) w') ∘ e.symm = (fun j => (u j : ℝ)) := by
      funext j
      cases hje : e.symm j <;> simp only [Function.comp_apply, u, hje, Option.elim, w']
    rw [hInput]
  have hui : u i = n := by simp [u, e]
  have huv (j : σ) (hj : j ∈ Finset.univ.erase i) : u j = v j := by
    have hji := (Finset.mem_erase.mp hj).1
    have hje : e.symm j = some ⟨j, hji⟩ := Equiv.optionSubtypeNe_symm_of_ne hji
    simp only [u, v, hje, Option.elim]
  rw [hApp]
  refine (hEval u hu).trans_eq ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hui]
  have hProd : (∏ j ∈ Finset.univ.erase i, (u j : ℝ) ^ r j) =
      ∏ j ∈ Finset.univ.erase i, (v j : ℝ) ^ r j :=
    Finset.prod_congr rfl (fun j hj => by rw [huv j hj])
  rw [hProd]
  dsimp [D]
  ring

/-- For a homogeneous polynomial whose degree is the sum of the
factor exponents, a single bound on all positive integer weights gives
the full scaling formula at arbitrary real weights. -/
theorem eval_eq_eval_one_mul_prod_of_abs_eval_nat_le {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (r : σ → ℕ) (C : ℝ) (hP : P.IsHomogeneous (∑ i, r i))
    (hEval : ∀ w : σ → ℕ, (∀ i, 0 < w i) →
      |MvPolynomial.eval (fun i => (w i : ℝ)) P| ≤ C * ∏ i, (w i : ℝ) ^ r i)
    (w : σ → ℝ) :
    MvPolynomial.eval w P = MvPolynomial.eval (fun _ => 1) P * ∏ i, w i ^ r i := by
  let a : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm r
  have ha : a.degree = ∑ i, r i := Finsupp.degree_eq_sum a
  exact eval_eq_eval_one_mul_prod_of_isHomogeneous_of_degreeOf_le P a
    (ha.symm ▸ hP) (degreeOf_le_of_abs_eval_nat_le P r C hEval) w

/-- The same comparison applied to the rational Euler coefficient
polynomial, with the geometric bound expressed over the reals. -/
theorem rat_eval_eq_eval_one_mul_prod_of_abs_eval_nat_le {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℚ) (r : σ → ℕ) (C : ℝ) (hP : P.IsHomogeneous (∑ i, r i))
    (hEval : ∀ w : σ → ℕ, (∀ i, 0 < w i) →
      |(MvPolynomial.eval (fun i => (w i : ℚ)) P : ℝ)| ≤ C * ∏ i, (w i : ℝ) ^ r i)
    (w : σ → ℚ) :
    MvPolynomial.eval w P = MvPolynomial.eval (fun _ => 1) P * ∏ i, w i ^ r i := by
  let f := Rat.castHom ℝ
  let Q := MvPolynomial.map f P
  have hCast (u : σ → ℚ) :
      MvPolynomial.eval (fun i => (u i : ℝ)) Q = (MvPolynomial.eval u P : ℝ) := by
    change MvPolynomial.eval (f ∘ u) (MvPolynomial.map f P) = f (MvPolynomial.eval u P)
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_comp]
  have hQ : Q.IsHomogeneous (∑ i, r i) := hP.map f
  have hBound (u : σ → ℕ) (hu : ∀ i, 0 < u i) :
      |MvPolynomial.eval (fun i => (u i : ℝ)) Q| ≤ C * ∏ i, (u i : ℝ) ^ r i := by
    have hU := hCast (fun i => (u i : ℚ))
    simp only [Rat.cast_natCast] at hU
    rw [hU]
    exact hEval u hu
  have h := eval_eq_eval_one_mul_prod_of_abs_eval_nat_le Q r C hQ hBound (fun i => (w i : ℝ))
  rw [hCast w] at h
  have hOne := hCast (fun _ => 1)
  simp only [Rat.cast_one] at hOne
  rw [hOne] at h
  exact_mod_cast h

end
end GonalityDensity

#print axioms GonalityDensity.exists_eval_nat_ne_zero
#print axioms GonalityDensity.degreeOf_le_of_abs_eval_nat_le

#print axioms GonalityDensity.eval_eq_eval_one_mul_prod_of_abs_eval_nat_le

#print axioms GonalityDensity.rat_eval_eq_eval_one_mul_prod_of_abs_eval_nat_le
