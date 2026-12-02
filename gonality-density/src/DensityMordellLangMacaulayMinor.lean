import DensityMordellLangMacaulayBounds
import TauCeti.LinearAlgebra.Matrix.Rank

/-! # Constructing a Macaulay minor for a finite polynomial quotient -/

namespace GonalityDensity

open MvPolynomial Finset Submodule

variable {K σ ι d : Type*} [Field K]

/-- Every finite independent list of polynomials has a nonsingular
coefficient minor, using genuine distinct monomials as the rows. -/
theorem exists_coefficient_minor_of_support [Fintype d] [DecidableEq d]
    (f : d → MvPolynomial σ K) (hf : LinearIndependent K f)
    (T : Set (σ →₀ ℕ)) (hT : ∀ i, ↑(f i).support ⊆ T) :
    ∃ row : d ↪ (σ →₀ ℕ), (∀ i, row i ∈ T) ∧
      (Matrix.of fun i j ↦ (f j).coeff (row i)).det ≠ 0 := by
  classical
  let s := univ.biUnion fun i ↦ (f i).support
  let A : Matrix d s K := Matrix.of fun i v ↦ (f i).coeff v.val
  have ha : LinearIndependent K A.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    apply Fintype.linearIndependent_iff.mp hf g
    ext v
    rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero]
    by_cases h : v ∈ s
    · simpa [A, Matrix.row, Finset.sum_apply] using
        congrFun hg (⟨v, h⟩ : s)
    · apply sum_eq_zero
      intro i _
      have hv : v ∉ (f i).support := fun hi ↦ h (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)
      simp [MvPolynomial.notMem_support_iff.mp hv]
  obtain ⟨u, hu⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp ha
  refine ⟨u.trans (Function.Embedding.subtype _), ?_, ?_⟩
  · intro i
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp (u i).property
    exact hT j hj
  ·
    have hh : Matrix.of (fun i j ↦ (f j).coeff (u i).val) = (A.submatrix id u).transpose := rfl
    change (Matrix.of (fun i j ↦ (f j).coeff (u i).val)).det ≠ 0
    rwa [hh, Matrix.det_transpose]

/-- As a vector space the ideal of the original cuts is spanned by their
monomial multiples. -/
private theorem mem_span_shifted_cuts [Fintype ι] (f : ι → MvPolynomial σ K)
    {g : MvPolynomial σ K} (hg : g ∈ Ideal.span (Set.range f)) :
    g ∈ Submodule.span K (Set.range (fun t : ι × (σ →₀ ℕ) ↦ monomial t.2 1 * f t.1)) := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hg
  apply sum_mem
  intro i _
  rw [(c i).as_sum, Finset.sum_mul]
  apply sum_mem
  intro v _
  have hx := Submodule.subset_span (R := K)
    (Set.mem_range_self (f := fun t : ι × (σ →₀ ℕ) ↦ monomial t.2 1 * f t.1) (i, v))
  simpa only [← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one] using
    (Submodule.smul_mem _ ((c i).coeff v) hx)

/-- Choose finitely many independent monomial multiples of the actual
cuts which simultaneously express all prescribed relations. -/
private theorem exists_finite_shifted_reductions [Fintype d]
    (f : ι → MvPolynomial σ K) (g : d → MvPolynomial σ K)
    (S : Set (ι × (σ →₀ ℕ)))
    (hg : ∀ j, g j ∈ Submodule.span K ((fun t : ι × (σ →₀ ℕ) ↦
      monomial t.2 1 * f t.1) '' S)) :
    ∃ (s : Finset (ι × (σ →₀ ℕ))) (c : s → d → K),
      (↑s ⊆ S) ∧ LinearIndependent K (fun t : s ↦ monomial t.val.2 1 * f t.val.1) ∧
      ∀ j, ∑ t : s, c t j • (monomial t.val.2 1 * f t.val.1) = g j := by
  classical
  let v (t : ι × (σ →₀ ℕ)) := monomial t.2 1 * f t.1
  obtain ⟨B, hBS, _, hspan, hind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K v) (Set.empty_subset S)
  have hB (j : d) : g j ∈ Submodule.span K (Set.range (fun i : B ↦ v i.val)) := by
    apply (Submodule.span_le.mpr ?_) (hg j)
    simpa [← Set.image_eq_range] using hspan
  choose c hc using fun j ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp (hB j)
  let T := univ.biUnion fun j ↦ (c j).support
  let s := T.map (Function.Embedding.subtype _)
  let e : ↥T ≃ ↥s := Finset.equivMap (Function.Embedding.subtype (fun t ↦ t ∈ B)) T
  have hb : ∀ t ∈ s, t ∈ B := by
    intro t ht
    obtain ⟨v, _, rfl⟩ := mem_map.mp ht
    exact v.property
  refine ⟨s, fun i j ↦ c j (e.symm i).val, fun t ht ↦ hBS (hb t ht), ?_, ?_⟩
  · exact hind.comp (fun i : s ↦ (⟨i.val, hb i.val i.property⟩ : B))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun t : B ↦ t.val) h))
  · intro j
    rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply]
    change ∑ i : T, c j i.val • v i.val.val = _
    rw [Finset.sum_coe_sort T (fun i : B ↦ c j i • v i.val), ← hc j]
    change _ = ∑ i ∈ (c j).support, _
    apply (sum_subset _ _).symm
    · exact fun i hi ↦ mem_biUnion.mpr ⟨j, mem_univ _, hi⟩
    · intro i _ hi
      simp [Finsupp.notMem_support_iff.mp hi]

/-- A spanning set of residue monomials contains a basis of the finite quotient. -/
theorem exists_monomial_basis_of_spanning_set (I : Ideal (MvPolynomial σ K))
    [Module.Finite K (MvPolynomial σ K ⧸ I)] (B : Set (σ →₀ ℕ))
    (gen : Submodule.span K ((fun t ↦ Ideal.Quotient.mk I (monomial t 1)) '' B) = ⊤) :
    ∃ (s : Finset (σ →₀ ℕ)) (b : Module.Basis s K (MvPolynomial σ K ⧸ I)),
      (↑s ⊆ B) ∧ ∀ j : s, b j = Ideal.Quotient.mk I (monomial j.val 1) := by
  classical
  let v (t : σ →₀ ℕ) := Ideal.Quotient.mk I (monomial t 1)
  obtain ⟨S, hSB, _, hspan, hind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K v) (Set.empty_subset B)
  have : Finite S := hind.finite
  let s := S.toFinite.toFinset
  have hs : (s : Set _) = S := Set.Finite.coe_toFinset _
  have hl : LinearIndependent K (fun t : s ↦ v t.val) := by
    change LinearIndepOn K v (s : Set _)
    rw [hs]
    exact hind
  have htop : ⊤ ≤ Submodule.span K (Set.range (fun t : s ↦ v t.val)) := by
    apply (le_of_eq gen.symm).trans (Submodule.span_le.mpr ?_)
    have him : Set.range (fun t : s ↦ v t.val) = v '' S := by
      rw [← hs]
      exact (Set.image_eq_range v (s : Set _)).symm
    rw [him]
    simpa using hspan
  exact ⟨s, Module.Basis.mk hl htop, hs ▸ hSB, fun j ↦ Module.Basis.mk_apply _ _ _⟩

/-- A finite cut algebra possesses a basis of actual residue monomials. -/
theorem exists_monomial_basis_of_finite_quotient (I : Ideal (MvPolynomial σ K))
    [Module.Finite K (MvPolynomial σ K ⧸ I)] :
    ∃ (s : Finset (σ →₀ ℕ)) (b : Module.Basis s K (MvPolynomial σ K ⧸ I)),
      ∀ j : s, b j = Ideal.Quotient.mk I (monomial j.val 1) := by
  classical
  let v (t : σ →₀ ℕ) := Ideal.Quotient.mk I (monomial t 1)
  have gen : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro x _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [p.as_sum, map_sum]
    apply sum_mem
    intro t _
    have ht := Submodule.smul_mem (Submodule.span K (Set.range v)) (p.coeff t)
      (Submodule.subset_span (Set.mem_range_self t))
    have he : (p.coeff t) • monomial t (1 : K) = monomial t (p.coeff t) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [← he]
    change (Ideal.Quotient.mkₐ K I) (_ • _) ∈ _
    rw [map_smul]
    exact ht
  have h := exists_monomial_basis_of_spanning_set I Set.univ (by
    simpa [Set.image_univ, v] using top_unique gen)
  obtain ⟨s, b, _, hb⟩ := h
  exact ⟨s, b, hb⟩

/-- Extract a square minor with bounded rows and columns from a filtered presentation. -/
theorem exists_macaulay_minor_of_filtered_quotient [DecidableEq ι] [DecidableEq σ]
    (f : ι → MvPolynomial σ K) (x : MvPolynomial σ K)
    [Module.Finite K (MvPolynomial σ K ⧸ Ideal.span (Set.range f))] :
    let I := Ideal.span (Set.range f)
    let C := MvPolynomial σ K ⧸ I
    ∀ (B T : Set (σ →₀ ℕ)) (S : Set (ι × (σ →₀ ℕ))),
    Submodule.span K ((fun t ↦ Ideal.Quotient.mk I (monomial t 1)) '' B) = ⊤ →
    B ⊆ T →
    (∀ t ∈ S, ↑(monomial t.2 1 * f t.1).support ⊆ T) →
    (∀ g : MvPolynomial σ K, ↑g.support ⊆ T → g ∈ I →
      g ∈ Submodule.span K ((fun t : ι × (σ →₀ ℕ) ↦ monomial t.2 1 * f t.1) '' S)) →
    (∀ t ∈ B, ↑(x * monomial t 1).support ⊆ T) →
    ∃ (d : Finset (σ →₀ ℕ)) (b : Module.Basis d K C) (s : Finset (ι × (σ →₀ ℕ)))
      (row : (s ⊕ d) ↪ (σ →₀ ℕ)) (Q : Matrix s d K),
      (↑d ⊆ B) ∧ (↑s ⊆ S) ∧ (∀ i, row i ∈ T) ∧
      (∀ j : d, b j = Ideal.Quotient.mk I (monomial j.val 1)) ∧
      let Rel := Matrix.of fun (i : s ⊕ d) (j : s) ↦
        (monomial j.val.2 1 * f j.val.1).coeff (row i)
      let U := Matrix.of fun (i : s ⊕ d) (j : d) ↦ (monomial j.val (1 : K)).coeff (row i)
      let V := Matrix.of fun (i : s ⊕ d) (j : d) ↦ (x * monomial j.val 1).coeff (row i)
      (Matrix.fromCols Rel U).det ≠ 0 ∧
      V = Rel * Q + U * ((Algebra.lsmul K K C (Ideal.Quotient.mk I x)).toMatrix b b) := by
  classical
  intro I C B T S hB hBT hS htrunc hx
  obtain ⟨d, b, hd, hb⟩ := exists_monomial_basis_of_spanning_set I B hB
  let u (j : d) : MvPolynomial σ K := monomial j.val 1
  let π := Ideal.Quotient.mkₐ K I
  have hu (j : d) : π (u j) = b j := (hb j).symm
  let M := (Algebra.lsmul K K C (π x)).toMatrix b b
  let g (j : d) := x * u j - ∑ l, M l j • u l
  have hg (j : d) : g j ∈ I := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change π (x * u j - ∑ l, M l j • u l) = 0
    simp only [map_sub, map_mul, map_sum, map_smul, hu, sub_eq_zero]
    dsimp only [M]
    simp only [LinearMap.toMatrix_apply]
    rw [b.sum_repr]
    exact (by simp [Algebra.lsmul_coe] : π x * b j = (Algebra.lsmul K K C (π x)) (b j))
  have huT (j : d) : ↑(u j).support ⊆ T := by
    simpa [u, MvPolynomial.support_monomial] using hBT (hd j.property)
  have hgT (j : d) : ↑(g j).support ⊆ T := by
    intro t ht
    rcases Finset.mem_union.mp (MvPolynomial.support_sub _ _ _ ht) with hh | hh
    · exact hx j.val (hd j.property) hh
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hh
      obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
      exact huT l (MvPolynomial.mem_support_iff.mpr (fun hz ↦
        hl (by simp only [AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, hz, smul_zero])))
  obtain ⟨s, Q, hs, hli, hQ⟩ := exists_finite_shifted_reductions f g S
    (fun j ↦ htrunc _ (hgT j) (hg j))
  let rel (t : s) := monomial t.val.2 1 * f t.val.1
  have hrel (t : s) : π (rel t) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr
      (I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self t.val.1)))
  have hcols : LinearIndependent K (Sum.elim rel u) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    rw [Fintype.sum_sum_type] at ha
    simp only [Sum.elim_inl, Sum.elim_inr] at ha
    have hz := congrArg π ha
    simp only [map_add, map_sum, map_smul, hrel, smul_zero, sum_const_zero, zero_add,
      hu, map_zero] at hz
    have hu0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hz
    have hr0 := Fintype.linearIndependent_iff.mp hli (fun i ↦ a (.inl i))
      (by simpa only [hu0, zero_smul, sum_const_zero, add_zero, rel] using ha)
    rintro (j | j)
    · exact hr0 j
    · exact hu0 j
  obtain ⟨row, hrT, hrow⟩ := exists_coefficient_minor_of_support _ hcols T (by
    rintro (t | j)
    · exact hS t.val (hs t.property)
    · exact huT j)
  refine ⟨d, b, s, row, Q, hd, hs, hrT, hb, ?_, ?_⟩
  · have heq : Matrix.fromCols (Matrix.of fun i t ↦ (rel t).coeff (row i))
        (Matrix.of fun i l ↦ (u l).coeff (row i)) =
        Matrix.of (fun i j ↦ (Sum.elim rel u j).coeff (row i)) := by
      ext i (j | j) <;> rfl
    rwa [heq]
  · ext i j
    have hh := congrArg (fun z : MvPolynomial σ K ↦ z.coeff (row i)) (hQ j)
    simp only [g, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hh
    change (x * u j).coeff (row i) =
      (∑ t : s, (monomial t.val.2 1 * f t.val.1).coeff (row i) * Q t j) +
        ∑ l : d, (u l).coeff (row i) * M l j
    simpa only [mul_comm] using (eq_add_of_sub_eq hh.symm)

/-- For any finite cut algebra and any polynomial coordinate, a genuine
square minor of shifted equations and basis monomials is nonsingular.
In the same rows the products by the chosen coordinate reduce against
the shifted equations and the actual multiplication matrix. -/
theorem exists_macaulay_minor_of_finite_quotient [Fintype ι] [DecidableEq ι] [DecidableEq σ]
    (f : ι → MvPolynomial σ K) (x : MvPolynomial σ K)
    [Module.Finite K (MvPolynomial σ K ⧸ Ideal.span (Set.range f))] :
    let I := Ideal.span (Set.range f)
    let C := MvPolynomial σ K ⧸ I
    ∃ (d : Finset (σ →₀ ℕ)) (b : Module.Basis d K C) (s : Finset (ι × (σ →₀ ℕ)))
      (row : (s ⊕ d) ↪ (σ →₀ ℕ)) (Q : Matrix s d K),
      (∀ j : d, b j = Ideal.Quotient.mk I (monomial j.val 1)) ∧
      let Rel := Matrix.of fun (i : s ⊕ d) (j : s) ↦
        (monomial j.val.2 1 * f j.val.1).coeff (row i)
      let U := Matrix.of fun (i : s ⊕ d) (j : d) ↦ (monomial j.val (1 : K)).coeff (row i)
      let V := Matrix.of fun (i : s ⊕ d) (j : d) ↦ (x * monomial j.val 1).coeff (row i)
      (Matrix.fromCols Rel U).det ≠ 0 ∧
      V = Rel * Q + U * ((Algebra.lsmul K K C (Ideal.Quotient.mk I x)).toMatrix b b) := by
  classical
  intro I C
  have hgen : Submodule.span K ((fun t ↦ Ideal.Quotient.mk I (monomial t 1)) ''
      (Set.univ : Set (σ →₀ ℕ))) = ⊤ := by
    obtain ⟨d, b, hb⟩ := exists_monomial_basis_of_finite_quotient I
    apply top_unique
    calc
      ⊤ = Submodule.span K (Set.range b) := b.span_eq.symm
      _ ≤ _ := Submodule.span_mono (by
        rintro _ ⟨t, rfl⟩
        exact ⟨t.val, Set.mem_univ _, (hb t).symm⟩)
  obtain ⟨d, b, s, row, Q, _, _, _, hb, h⟩ :=
    exists_macaulay_minor_of_filtered_quotient f x Set.univ Set.univ Set.univ hgen
      (Set.subset_univ _) (fun _ _ ↦ Set.subset_univ _)
      (fun g _ hg ↦ by simpa only [Set.image_univ] using mem_span_shifted_cuts f hg)
      (fun _ _ ↦ Set.subset_univ _)
  exact ⟨d, b, s, row, Q, hb, h⟩

end GonalityDensity

#print axioms GonalityDensity.exists_macaulay_minor_of_finite_quotient

#print axioms GonalityDensity.exists_macaulay_minor_of_filtered_quotient
#print axioms GonalityDensity.exists_coefficient_minor_of_support
