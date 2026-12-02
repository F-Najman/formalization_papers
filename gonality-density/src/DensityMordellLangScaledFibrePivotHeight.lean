import DensityMordellLangScaledFibrePivot
import DensityMordellLangUniversalProjectionRelationHeight

/-! # Height and degree of the denominator-free pivot equations -/

namespace GonalityDensity

open MvPolynomial Finset Height

universe u v

/-- Two universal matrices give an eliminant and an exceptional pivot equation
with uniformly bounded parameter degrees and a common coefficient height bound.
The height estimate includes coefficients of the pivot, so the same bound applies
to the cut obtained when a generically nonzero pivot vanishes at the point. -/
theorem exists_uniform_pivotEliminant_bounds
    {k α τ ι κ : Type*} [Field k] [NumberField k] [Finite α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Z : Matrix (ι ⊕ κ) ι (MvPolynomial τ (MvPolynomial α k)))
    (T : Matrix (ι ⊕ κ) (ι ⊕ κ) (MvPolynomial τ (MvPolynomial α k)))
    (d₀ : MvPolynomial τ (MvPolynomial α k)) :
    ∃ (B : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (x : α → k),
      let Zₓ := Z.map (MvPolynomial.map (MvPolynomial.eval x))
      let Tₓ := T.map (MvPolynomial.map (MvPolynomial.eval x))
      let dₓ := MvPolynomial.map (MvPolynomial.eval x) d₀
      let δ := (Zₓ.submatrix Sum.inl id).det * dₓ
      let H := pivotScaledEliminant Zₓ Tₓ dₓ
      let F : Option (Fin (Fintype.card κ + 1)) → MvPolynomial τ k :=
        fun q => q.elim δ (fun n => H.coeff n.val)
      H.natDegree ≤ Fintype.card κ ∧ (∀ q t, (F q).degreeOf t ≤ B) ∧
      ∀ {U : Type*} [Finite U] (q : U → Option (Fin (Fintype.card κ + 1)))
        (m : U → τ →₀ ℕ),
        Height.logHeightAff (fun u => (F (q u)).coeff (m u)) ≤ C₀ + C₁ * Height.logHeightAff x := by
  classical
  let δ₀ := (Z.submatrix Sum.inl id).det * d₀
  let H₀ := pivotScaledEliminant Z T d₀
  let Q := Option (Fin (Fintype.card κ + 1))
  let F₀ : Q → MvPolynomial τ (MvPolynomial α k) :=
    fun q => q.elim δ₀ (fun n => H₀.coeff n.val)
  obtain ⟨C₀, C₁, h₀, h₁, hArith⟩ := exists_uniform_height_of_polynomialSpecialization F₀
  refine ⟨∑ q : Q, (F₀ q).totalDegree, C₀, C₁, h₀, h₁, ?_⟩
  intro x Zₓ Tₓ dₓ δ H F
  let f : MvPolynomial τ (MvPolynomial α k) →+* MvPolynomial τ k :=
    MvPolynomial.map (MvPolynomial.eval x)
  have hδ : f δ₀ = δ := by
    rw [show δ₀ = (Z.submatrix Sum.inl id).det * d₀ from rfl, map_mul, f.map_det]
    rfl
  have hH : H₀.map f = H := pivotScaledEliminant_map f Z T d₀
  have hF (q : Q) : f (F₀ q) = F q := by
    cases q with
    | none => exact hδ
    | some n => exact (Polynomial.coeff_map f n.val).symm.trans (congrArg (fun p => p.coeff n.val) hH)
  refine ⟨pivotScaledEliminant_natDegree_le Zₓ Tₓ dₓ, ?_, ?_⟩
  · intro q t
    rw [← hF q]
    exact ((hArith x).1 q t).trans ((degreeOf_le_totalDegree _ _).trans
      (single_le_sum (f := fun q : Q => (F₀ q).totalDegree) (fun j _ => Nat.zero_le _) (mem_univ q)))
  · intro U _ q m
    rw [show (fun u => (F (q u)).coeff (m u)) =
        (fun u => (f (F₀ (q u))).coeff (m u)) from funext (fun u => by rw [hF])]
    exact (hArith x).2 q m

private noncomputable def pvEntryTemplate {k I τ : Type*}
    [CommRing k] [Finite τ] (D : ℕ) (i : I) :
    MvPolynomial τ (MvPolynomial (I × criticalLowMonomials τ D) k) :=
  ∑ e : criticalLowMonomials τ D, MvPolynomial.monomial e.val (X (i, e))

private theorem pvEntryTemplate_specialization {k I τ : Type*}
    [CommRing k] [Finite τ] (D : ℕ) (g : I → MvPolynomial τ k)
    (hg : ∀ i, (g i).totalDegree ≤ D) (i : I) :
    MvPolynomial.map (MvPolynomial.eval (fun b : I × criticalLowMonomials τ D =>
      (g b.1).coeff b.2.val)) (pvEntryTemplate D i) = g i := by
  classical
  have hs : (g i).support ⊆ criticalLowMonomials τ D := fun e he =>
    (mem_criticalLowMonomials D e).2 ((le_totalDegree he).trans (hg i))
  rw [pvEntryTemplate, map_sum]
  simp only [map_monomial, eval_X]
  have hAttach : (Finset.univ : Finset (criticalLowMonomials τ D)) =
      (criticalLowMonomials τ D).attach := by ext; simp
  rw [hAttach]
  calc
    _ = ∑ e ∈ criticalLowMonomials τ D, MvPolynomial.monomial e ((g i).coeff e) :=
      Finset.sum_attach _ (fun e => MvPolynomial.monomial e ((g i).coeff e))
    _ = ∑ e ∈ (g i).support, MvPolynomial.monomial e ((g i).coeff e) :=
      (Finset.sum_subset hs (fun e _ he => by simp [notMem_support_iff.mp he])).symm
    _ = g i := MvPolynomial.support_sum_monomial_coeff _

/-- Uniform pivot arithmetic for arbitrary degree-capped input matrices,
with only the common affine height of their input coefficients as a cost. -/
theorem exists_uniform_pivotEliminant_bounds_of_totalDegree
    {k τ ι κ : Type*} [Field k] [NumberField k] [Finite τ]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (D : ℕ) :
    ∃ (B : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (Z : Matrix (ι ⊕ κ) ι (MvPolynomial τ k))
        (T : Matrix (ι ⊕ κ) (ι ⊕ κ) (MvPolynomial τ k)) (d : MvPolynomial τ k),
      let I := Option (((ι ⊕ κ) × ι) ⊕ ((ι ⊕ κ) × (ι ⊕ κ)))
      let g : I → MvPolynomial τ k :=
        fun q => q.elim d (Sum.elim (fun p => Z p.1 p.2) (fun p => T p.1 p.2))
      (∀ i, (g i).totalDegree ≤ D) →
      let δ := (Z.submatrix Sum.inl id).det * d
      let H := pivotScaledEliminant Z T d
      let F : Option (Fin (Fintype.card κ + 1)) → MvPolynomial τ k :=
        fun q => q.elim δ (fun n => H.coeff n.val)
      H.natDegree ≤ Fintype.card κ ∧ (∀ q t, (F q).degreeOf t ≤ B) ∧
      ∀ {U : Type*} [Finite U] (q : U → Option (Fin (Fintype.card κ + 1)))
        (m : U → τ →₀ ℕ),
        Height.logHeightAff (fun u => (F (q u)).coeff (m u)) ≤ C₀ + C₁ *
          Height.logHeightAff (fun b : I × criticalLowMonomials τ D =>
            (g b.1).coeff b.2.val) := by
  classical
  let I := Option (((ι ⊕ κ) × ι) ⊕ ((ι ⊕ κ) × (ι ⊕ κ)))
  let R := MvPolynomial τ (MvPolynomial (I × criticalLowMonomials τ D) k)
  let Z₀ : Matrix (ι ⊕ κ) ι R := fun i j => pvEntryTemplate D (some (.inl (i,j)))
  let T₀ : Matrix (ι ⊕ κ) (ι ⊕ κ) R := fun i j => pvEntryTemplate D (some (.inr (i,j)))
  let d₀ : R := pvEntryTemplate D (none : I)
  obtain ⟨B,C₀,C₁,h₀,h₁,h⟩ := exists_uniform_pivotEliminant_bounds Z₀ T₀ d₀
  refine ⟨B,C₀,C₁,h₀,h₁,?_⟩
  intro Z T d _ g hg δ H F
  let x (b : I × criticalLowMonomials τ D) := (g b.1).coeff b.2.val
  let f : R →+* MvPolynomial τ k := MvPolynomial.map (MvPolynomial.eval x)
  have he (i : I) : f (pvEntryTemplate D i) = g i :=
    pvEntryTemplate_specialization D g hg i
  have hZ : Z₀.map f = Z := by
    apply Matrix.ext
    intro i j
    exact he (some (.inl (i,j)))
  have hT : T₀.map f = T := by
    apply Matrix.ext
    intro i j
    exact he (some (.inr (i,j)))
  have hd : f d₀ = d := he none
  specialize h x
  change _ ∧ _ ∧ _ at h
  simpa only [show MvPolynomial.map (MvPolynomial.eval x) = f from rfl, hZ, hT, hd] using h

/-- The common coefficient estimate gives the ordinary polynomial height and
total degree of both equations used in projective cutting and implicit differentiation. -/
theorem degree_logHeight_of_pivot_coefficients {k : Type u} {τ : Type v}
    [Field k] [NumberField k] [Fintype τ]
    (H : Polynomial (MvPolynomial τ k)) (δ : MvPolynomial τ k)
    (N B : ℕ) (C : ℝ)
    (hH : H.natDegree ≤ N)
    (hdeg : ∀ (q : Option (Fin (N+1))) t,
      (q.elim δ (fun n => H.coeff n.val)).degreeOf t ≤ B)
    (hheight : ∀ {U : Type v} [Finite U] (q : U → Option (Fin (N+1)))
      (m : U → τ →₀ ℕ),
      Height.logHeightAff (fun u => (q u |>.elim δ (fun n => H.coeff n.val) |>.coeff (m u))) ≤ C) :
    let Q := (MvPolynomial.optionEquivLeft k τ).symm H
    (Q.totalDegree ≤ N + Fintype.card τ * B ∧ Q.logHeight ≤ C) ∧
      (δ.totalDegree ≤ Fintype.card τ * B ∧ δ.logHeight ≤ C) := by
  classical
  intro Q
  have hc (m : Option τ →₀ ℕ) :
      (H.coeff (m none)).coeff m.some = Q.coeff m := by
    exact (by simpa only [Q, AlgEquiv.apply_symm_apply] using
      MvPolynomial.optionEquivLeft_coeff_some_coeff_none (R := k) τ m Q)
  have hidx (m : (Option τ →₀ ℕ)) (hm : m ∈ Q.support) : m none ≤ N := by
    apply (Polynomial.le_natDegree_of_ne_zero ?_).trans hH
    intro hz
    exact mem_support_iff.mp hm (by simp [← hc, hz])
  have hsupp (m : (Option τ →₀ ℕ)) (hm : m ∈ Q.support) :
      m.some ∈ (H.coeff (m none)).support :=
    mem_support_iff.mpr (hc m ▸ mem_support_iff.mp hm)
  constructor
  · constructor
    · rw [MvPolynomial.totalDegree]
      apply Finset.sup_le
      intro m hm
      change m.degree ≤ _
      rw [Finsupp.degree_eq_sum, Fintype.sum_option]
      refine add_le_add (hidx m hm) (?_ : (∑ t : τ, m (some t)) ≤ _)
      calc
        _ ≤ ∑ t : τ, B := Finset.sum_le_sum (fun t _ =>
          (le_degreeOf_of_mem_support t (hsupp m hm)).trans
            (hdeg (some ⟨m none, Nat.lt_succ_of_le (hidx m hm)⟩) t))
        _ = _ := by simp
    · rw [MvPolynomial.logHeight_eq_coeff Q Q.support (fun _ hm => hm)]
      apply (Height.logHeight_le_logHeightAff _).trans
      simpa only [Option.elim_some, hc] using hheight
        (fun m : Q.support => some ⟨m.val none, Nat.lt_succ_of_le (hidx m m.property)⟩)
        (fun m : Q.support => m.val.some)
  · constructor
    · rw [MvPolynomial.totalDegree]
      apply Finset.sup_le
      intro m hm
      change m.degree ≤ _
      rw [Finsupp.degree_eq_sum]
      calc
        _ ≤ ∑ t : τ, B := Finset.sum_le_sum (fun t _ =>
          (le_degreeOf_of_mem_support t hm).trans (hdeg none t))
        _ = _ := by simp
    · rw [MvPolynomial.logHeight_eq_coeff δ δ.support (fun _ hm => hm)]
      exact (Height.logHeight_le_logHeightAff _).trans (hheight
        (fun _ : δ.support => none) Subtype.val)

#print axioms exists_uniform_pivotEliminant_bounds
#print axioms exists_uniform_pivotEliminant_bounds_of_totalDegree
#print axioms degree_logHeight_of_pivot_coefficients

end GonalityDensity
