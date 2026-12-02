import DensityMordellLangCriticalLayer
import DensityMordellLangConeLinearNormalization
import DensityMordellLangFiniteLinearProjectionCut
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-! # Open matrix-rank conditions and a finite uniform selection -/

namespace GonalityDensity

open Matrix MvPolynomial Finset TopologicalSpace

variable {k τ r s : Type*} [Field k] [Fintype τ] [Fintype r] [Fintype s]

omit [Fintype τ] in
/-- A rectangular matrix is surjective precisely on the union of the principal
opens obtained by squaring it with constant trial right inverses. -/
theorem surjective_eval_matrix_iff_exists_det [DecidableEq r] (T : Matrix r s (MvPolynomial τ k))
    (c : τ → k) :
    Function.Surjective ((T.map (MvPolynomial.eval c)).mulVec) ↔
      ∃ U : Matrix s r k, MvPolynomial.eval c ((T * U.map C).det) ≠ 0 := by
  classical
  have he (U : Matrix s r k) :
      MvPolynomial.eval c ((T * U.map C).det) = ((T.map (MvPolynomial.eval c)) * U).det := by
    rw [RingHom.map_det]
    change ((T * U.map C).map (MvPolynomial.eval c)).det = _
    rw [Matrix.map_mul]
    congr 2
    ext i j
    simp
  constructor
  · intro h
    choose b hb using fun i : r ↦ h (Pi.single i (1 : k))
    let U : Matrix s r k := fun j i ↦ b i j
    refine ⟨U, ?_⟩
    rw [he]
    have hmul : (T.map (MvPolynomial.eval c)) * U = 1 := by
      ext i j
      have hh := congrFun (hb j) i
      change (∑ l, (T.map (MvPolynomial.eval c)) i l * b j l) = (1 : Matrix r r k) i j
      simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using hh
    simp [hmul]
  · rintro ⟨U,hU⟩
    rw [he] at hU
    let V := (T.map (MvPolynomial.eval c)) * U
    intro x
    refine ⟨U.mulVec (V⁻¹.mulVec x), ?_⟩
    rw [Matrix.mulVec_mulVec]
    change V.mulVec (V⁻¹.mulVec x) = x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hU),
      Matrix.one_mulVec]

/-- The coefficient point in the affine parameter space. -/
noncomputable def projectionCoefficientPoint (c : τ → k) : PrimeSpectrum (MvPolynomial τ k) :=
  ⟨RingHom.ker (MvPolynomial.eval c), RingHom.ker_isPrime _⟩

/-- This open of the affine coefficient spectrum has precisely the desired
surjectivity condition at its ground-field coefficient points. -/
noncomputable def matrixSurjectivityOpen (T : Matrix r s (MvPolynomial τ k)) :
    TopologicalSpace.Opens (PrimeSpectrum (MvPolynomial τ k)) := by
  classical
  exact ⨆ U : Matrix s r k, PrimeSpectrum.basicOpen ((T * U.map C).det)

omit [Fintype τ] in
theorem mem_matrixSurjectivityOpen_iff (T : Matrix r s (MvPolynomial τ k)) (c : τ → k) :
    projectionCoefficientPoint c ∈ matrixSurjectivityOpen T ↔
      Function.Surjective ((T.map (MvPolynomial.eval c)).mulVec) := by
  classical
  rw [surjective_eval_matrix_iff_exists_det, matrixSurjectivityOpen, Opens.mem_iSup]
  exact exists_congr fun U ↦ PrimeSpectrum.mem_basicOpen _ _

/-- From any indexed set of open center-avoidance tests on a fixed coefficient
space, choose a finite set of projection matrices that works for every
coefficient point passing at least one test. -/
theorem exists_uniform_nat_projection_of_open_family
    {α β : Type*} [Fintype α] [Fintype β]
    (O : (α → β → ℕ) → TopologicalSpace.Opens (PrimeSpectrum (MvPolynomial τ k))) :
    ∃ B : ℕ, ∀ c : τ → k,
      (∃ M, projectionCoefficientPoint c ∈ O M) →
      ∃ M, (∀ i j, M i j ≤ B) ∧ projectionCoefficientPoint c ∈ O M := by
  classical
  let S := ⋃ M, (O M : Set (PrimeSpectrum (MvPolynomial τ k)))
  obtain ⟨t,ht⟩ := (NoetherianSpace.isCompact S).elim_finite_subcover
    (fun M ↦ (O M : Set (PrimeSpectrum (MvPolynomial τ k)))) (fun M ↦ (O M).isOpen) (by rfl)
  let B := t.sup (fun M ↦ (univ : Finset (α × β)).sup (fun ij ↦ M ij.1 ij.2))
  refine ⟨B,fun c hc ↦ ?_⟩
  have hcS : projectionCoefficientPoint c ∈ S := Set.mem_iUnion.mpr hc
  obtain ⟨M,hM⟩ := Set.mem_iUnion.mp (ht hcS)
  obtain ⟨hMt,hcM⟩ := Set.mem_iUnion.mp hM
  exact ⟨M, fun i j ↦ (Finset.le_sup (f := fun ij : α × β ↦ M ij.1 ij.2)
    (Finset.mem_univ (i,j))).trans (Finset.le_sup (f := fun M : α → β → ℕ ↦
      (univ : Finset (α × β)).sup (fun ij ↦ M ij.1 ij.2)) hMt), hcM⟩

section Layer

variable {σ ι : Type*} [Fintype σ] [Fintype ι]

abbrev projectionLayerRows (σ : Type*) (D : ℕ) := {u : σ →₀ ℕ // u.degree = D}
abbrev projectionLayerColumns (σ ι : Type*) (d : ι → ℕ) (D : ℕ) :=
  {z : ι × (σ →₀ ℕ) // z.2.degree + d z.1 = D}

noncomputable instance (D : ℕ) : Fintype (projectionLayerRows σ D) :=
  (Finsupp.finite_of_degree_le D |>.subset
    (show {u : σ →₀ ℕ | u.degree = D} ⊆ _ from fun _ hu ↦ Nat.le_of_eq hu)).fintype

noncomputable instance (d : ι → ℕ) (D : ℕ) : Fintype (projectionLayerColumns σ ι d D) :=
  ((Set.finite_univ.prod (Finsupp.finite_of_degree_le D)).subset
    (show {t : ι × (σ →₀ ℕ) | t.2.degree + d t.1 = D} ⊆ _ from
      fun _ ht ↦ ⟨Set.mem_univ _, Nat.le.intro ht⟩)).fintype

noncomputable def projectionLayerMatrix (F : ι → MvPolynomial σ (MvPolynomial τ k))
    (d : ι → ℕ) (D : ℕ) :
    Matrix (projectionLayerRows σ D) (projectionLayerColumns σ ι d D) (MvPolynomial τ k) :=
  fun i j ↦ (homogeneousComponent D (monomial j.val.2 1 * F j.val.1)).coeff i.val

omit [Fintype τ] in
/-- A Macaulay-layer open tests precisely whether the specialized homogeneous
equations generate the entire (D)-th graded piece. -/
theorem mem_projectionLayerOpen_iff
    (F : ι → MvPolynomial σ (MvPolynomial τ k)) (d : ι → ℕ) (D : ℕ) (c : τ → k)
    (hF : ∀ j, (F j).IsHomogeneous (d j)) :
    projectionCoefficientPoint c ∈ matrixSurjectivityOpen (projectionLayerMatrix F d D) ↔
      ∀ p : MvPolynomial σ k, p.IsHomogeneous D →
        p ∈ Ideal.span (Set.range (fun j ↦ (F j).map (MvPolynomial.eval c))) := by
  classical
  rw [mem_matrixSurjectivityOpen_iff]
  let f (j : ι) := (F j).map (MvPolynomial.eval c)
  have hf (j : ι) : (f j).IsHomogeneous (d j) := (hF j).map _
  let C := projectionLayerColumns σ ι d D
  let V := projectionLayerRows σ D
  let b := TauCeti.homogeneousMonomialBasis (σ := σ) (R := k) D
  let g (j : C) : homogeneousSubmodule σ k D :=
    ⟨homogeneousComponent D (monomial j.val.2 1 * f j.val.1),
      homogeneousComponent_isHomogeneous _ _⟩
  let A := (projectionLayerMatrix F d D).map (MvPolynomial.eval c)
  have he (i : V) (j : C) : A i j = (g j).val.coeff i.val := by
    change MvPolynomial.eval c ((homogeneousComponent D (monomial j.val.2 1 * F j.val.1)).coeff i.val)
      = _
    rw [← coeff_map, map_homogeneousComponent, map_mul, map_monomial, map_one]
  have hvec (x : C → k) (p : homogeneousSubmodule σ k D) :
      A.mulVec x = b.equivFun p ↔ (∑ j, x j • g j) = p := by
    have hsum : A.mulVec x = b.equivFun (∑ j, x j • g j) := by
      funext i
      rw [Module.Basis.equivFun_apply]
      change (∑ j, A i j * x j) = (b.repr (∑ j, x j • g j)) i
      dsimp only [b]
      rw [TauCeti.homogeneousMonomialBasis_repr_apply, Submodule.coe_sum]
      simp only [he, Submodule.coe_smul, coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      congr 1
    rw [hsum]
    exact b.equivFun.injective.eq_iff
  change Function.Surjective A.mulVec ↔ ∀ p, p.IsHomogeneous D →
    p ∈ Ideal.span (Set.range f)
  constructor
  · intro h p hp
    obtain ⟨x,hx⟩ := h (b.equivFun ⟨p,hp⟩)
    have hsum := congrArg Subtype.val ((hvec x ⟨p,hp⟩).mp hx)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
    rw [← hsum]
    apply Ideal.sum_mem
    intro j _
    rw [Algebra.smul_def]
    apply Ideal.mul_mem_left
    change homogeneousComponent D (monomial j.val.2 1 * f j.val.1) ∈ _
    rw [homogeneousComponent_eq_self (by
      convert (isHomogeneous_monomial (1 : k) rfl).mul (hf j.val.1) using 1
      exact j.property.symm)]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _))
  · intro h p
    have hh : ∀ p : MvPolynomial σ k, p.IsHomogeneous D →
        p ∈ Ideal.span (Set.range (fun j ↦ homogeneousComponent (d j) (f j))) := by
      simpa only [funext (fun j ↦ homogeneousComponent_eq_self (hf j))] using h
    let q := b.equivFun.symm p
    have hs := criticalLayer_span f d hh
    have hq : q.val ∈ Submodule.span k (Set.range fun j : C ↦ (g j).val) := by
      have hset : Set.range (fun j : C ↦ (g j).val) =
        (fun t : ι × (σ →₀ ℕ) ↦ homogeneousComponent D (monomial t.2 1 * f t.1)) ''
          {t | t.2.degree + d t.1 = D} := by
            exact (Set.image_eq_range (fun t : ι × (σ →₀ ℕ) ↦
              homogeneousComponent D (monomial t.2 1 * f t.1))
              {t | t.2.degree + d t.1 = D}).symm
      rw [hset, ← hs]
      exact q.property
    obtain ⟨x,hx⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hq
    refine ⟨x, ?_⟩
    rw [← b.equivFun.apply_symm_apply p]
    apply (hvec x q).mpr
    apply Subtype.ext
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using hx

omit [Fintype τ] [Fintype ι] in
theorem idealOfVars_le_radical_iff_full_layer (J : Ideal (MvPolynomial σ k)) :
    idealOfVars σ k ≤ J.radical ↔ ∃ D : ℕ,
      ∀ p : MvPolynomial σ k, p.IsHomogeneous D → p ∈ J := by
  constructor
  · intro h
    obtain ⟨D,hD⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)
    refine ⟨D,fun p hp ↦ hD ?_⟩
    by_cases hD0 : D = 0
    · simp [hD0]
    · have h : homogeneousSubmodule σ k 1 ≤ (idealOfVars σ k).restrictScalars k := by
        rw [homogeneousSubmodule_one_eq_span_X]
        exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact Ideal.subset_span (Set.mem_range_self i))
      have h' := pow_le_pow_left' h D
      rw [homogeneousSubmodule_one_pow, ← Submodule.restrictScalars_pow (A := k) hD0] at h'
      exact h' hp
  · rintro ⟨D,hD⟩
    change Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤ J.radical
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨D,hD _ (by simpa using (isHomogeneous_X k i).pow D)⟩

noncomputable def centerFamily {α : Type*} (F : ι → MvPolynomial σ (MvPolynomial τ k))
    (M : α → σ → ℕ) : ι ⊕ α → MvPolynomial σ (MvPolynomial τ k) :=
  Sum.elim F (fun i ↦ ∑ j, C (M i j : MvPolynomial τ k) * X j)

noncomputable def centerFamilyIdeal {α : Type*} (F : ι → MvPolynomial σ (MvPolynomial τ k))
    (c : τ → k) (M : α → σ → ℕ) : Ideal (MvPolynomial σ k) :=
  Ideal.span (Set.range (fun j ↦ (F j).map (MvPolynomial.eval c))) ⊔
    Ideal.span (Set.range (projectionLinearForm (fun i j ↦ (M i j : k))))

noncomputable def projectionCenterOpen {α : Type*} [Fintype α]
    (F : ι → MvPolynomial σ (MvPolynomial τ k)) (d : ι → ℕ) (M : α → σ → ℕ) :
    TopologicalSpace.Opens (PrimeSpectrum (MvPolynomial τ k)) :=
  ⨆ D : ℕ, matrixSurjectivityOpen (projectionLayerMatrix (centerFamily F M) (Sum.elim d (fun _ ↦ 1)) D)

omit [Fintype τ] in
/-- The union of the Macaulay opens is exactly the empty-center condition. -/
theorem mem_projectionCenterOpen_iff {α : Type*} [Fintype α]
    (F : ι → MvPolynomial σ (MvPolynomial τ k)) (d : ι → ℕ)
    (hF : ∀ j, (F j).IsHomogeneous (d j)) (c : τ → k) (M : α → σ → ℕ) :
    projectionCoefficientPoint c ∈ projectionCenterOpen F d M ↔
      idealOfVars σ k ≤ (centerFamilyIdeal F c M).radical := by
  classical
  have hh (j : ι ⊕ α) :
      (centerFamily F M j).IsHomogeneous (Sum.elim d (fun _ ↦ 1) j) := by
    cases j with
    | inl j => exact hF j
    | inr j =>
      change (∑ i, C (M j i : MvPolynomial τ k) * X i).IsHomogeneous 1
      apply IsHomogeneous.sum
      intro i _
      exact (isHomogeneous_X _ i).C_mul _
  have he (j : α) : (∑ i, C (M j i : MvPolynomial τ k) * X i).map
      (MvPolynomial.eval c) = projectionLinearForm (fun i l ↦ (M i l : k)) j := by
    simp [projectionLinearForm]
  have hspan : Ideal.span (Set.range (fun j ↦ (centerFamily F M j).map (MvPolynomial.eval c))) =
      centerFamilyIdeal F c M := by
    unfold centerFamilyIdeal
    rw [← Ideal.span_union]
    congr 1
    ext z
    constructor
    · rintro ⟨i | j,rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨j,(he j).symm⟩
    · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
      · exact ⟨Sum.inl i,rfl⟩
      · exact ⟨Sum.inr j,he j⟩
  rw [projectionCenterOpen, Opens.mem_iSup, idealOfVars_le_radical_iff_full_layer]
  exact exists_congr fun D ↦ (mem_projectionLayerOpen_iff _ _ D c hh).trans (by rw [hspan])

/-- In a fixed homogeneous polynomial family, the integral matrices admitting
a center-free projection can be chosen from one finite bounded integer grid. -/
theorem exists_uniform_centerFree_projection {α : Type*} [Fintype α]
    (F : ι → MvPolynomial σ (MvPolynomial τ k)) (d : ι → ℕ)
    (hF : ∀ j, (F j).IsHomogeneous (d j)) :
    ∃ B : ℕ, ∀ c : τ → k,
      (∃ M : α → σ → ℕ, idealOfVars σ k ≤ (centerFamilyIdeal F c M).radical) →
      ∃ M : α → σ → ℕ, (∀ i j, M i j ≤ B) ∧
        idealOfVars σ k ≤ (centerFamilyIdeal F c M).radical := by
  obtain ⟨B,hB⟩ := exists_uniform_nat_projection_of_open_family (α := α) (projectionCenterOpen F d)
  refine ⟨B,fun c hc ↦ ?_⟩
  obtain ⟨M,hM,hcenter⟩ := hB c (hc.imp
    (fun M ↦ (mem_projectionCenterOpen_iff F d hF c M).mpr))
  exact ⟨M,hM,(mem_projectionCenterOpen_iff F d hF c M).mp hcenter⟩

section Geometric

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem projectionQuotient_radical_iff (I : Ideal (MvPolynomial σ k))
    {α : Type*} (M : α → σ → ℕ) :
    let π := Ideal.Quotient.mkₐ k I
    let x := fun i : σ ↦ π (X i)
    let L := projectionLinearForm (fun i j ↦ (M i j : k))
    idealOfVars σ k ≤ (I ⊔ Ideal.span (Set.range L)).radical ↔
      Ideal.span (Set.range x) ≤ (Ideal.span (Set.range fun i ↦ π (L i))).radical := by
  intro π x L
  have hmap (p : α → MvPolynomial σ k) :
      Ideal.map π.toRingHom (Ideal.span (Set.range p)) =
        Ideal.span (Set.range fun i ↦ π (p i)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hxmap : Ideal.map π.toRingHom (idealOfVars σ k) = Ideal.span (Set.range x) := by
    change Ideal.map π.toRingHom (Ideal.span (Set.range X)) = _
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [← hmap, ← hxmap, Ideal.map_le_iff_le_comap, Ideal.comap_radical,
    Ideal.comap_map_of_surjective π.toRingHom (show Function.Surjective π.toRingHom from
      Ideal.Quotient.mk_surjective)]
  change idealOfVars σ k ≤ (I ⊔ Ideal.span (Set.range L)).radical ↔
      idealOfVars σ k ≤ (Ideal.span (Set.range L) ⊔ RingHom.ker π.toRingHom).radical
  rw [show RingHom.ker π.toRingHom = I from Ideal.mk_ker, sup_comm I]

private theorem quotient_projectionLinearForm {α : Type*}
    (I : Ideal (MvPolynomial σ k)) (M : α → σ → ℕ) (i : α) :
    Ideal.Quotient.mkₐ k I (projectionLinearForm (fun i j ↦ (M i j : k)) i) =
      centerLinearForm (k := k) (fun j : σ ↦ Ideal.Quotient.mk I (X j)) (M i) := by
  simp [projectionLinearForm, centerLinearForm, Algebra.smul_def]

/-- Every proper homogeneous polynomial cone admits an integral matrix with
the expected number of rows and empty projective center. -/
theorem exists_centerFree_of_polynomial_cone_dimension [CharZero k]
    (I : HomogeneousIdeal (homogeneousSubmodule σ k)) (hI : I.toIdeal ≠ ⊤)
    (n : ℕ) (hdim : ringKrullDim (MvPolynomial σ k ⧸ I.toIdeal) = n) :
    ∃ M : Fin n → σ → ℕ,
      idealOfVars σ k ≤ (I.toIdeal ⊔
        Ideal.span (Set.range (projectionLinearForm (fun i j ↦ (M i j : k))))).radical := by
  classical
  obtain ⟨rows, hrows, -, -, -, hcenter⟩ :=
    exists_bounded_linear_normalization_on_polynomial_cone I hI n hdim
  let e : Fin n ≃ Fin rows.length := finCongr hrows.symm
  let M (i : Fin n) : σ → ℕ := rows[e i]
  refine ⟨M, (projectionQuotient_radical_iff I.toIdeal M).mpr ?_⟩
  have he : Set.range (fun j : Fin n ↦ centerLinearForm (k := k)
    (fun i : σ ↦ Ideal.Quotient.mk I.toIdeal (X i)) (M j)) =
      Set.range (fun j : Fin rows.length ↦ centerLinearForm (k := k)
        (fun i : σ ↦ Ideal.Quotient.mk I.toIdeal (X i)) rows[j]) :=
    e.surjective.range_comp (fun j : Fin rows.length ↦ centerLinearForm (k := k)
      (fun i : σ ↦ Ideal.Quotient.mk I.toIdeal (X i)) rows[j])
  simp_rw [quotient_projectionLinearForm, he]
  exact hcenter

/-- A center-free matrix gives a finite and injective map from the polynomial
algebra whenever its row count is the dimension of the cone. -/
theorem finite_injective_projection_of_centerFree
    (I : HomogeneousIdeal (homogeneousSubmodule σ k))
    (n : ℕ) (hdim : ringKrullDim (MvPolynomial σ k ⧸ I.toIdeal) = n)
    (M : Fin n → σ → ℕ) (hcenter : idealOfVars σ k ≤ (I.toIdeal ⊔
        Ideal.span (Set.range (projectionLinearForm (fun i j ↦ (M i j : k))))).radical) :
    let π := Ideal.Quotient.mkₐ k I.toIdeal
    let g := π.comp (projectionPullback (fun i j ↦ (M i j : k)))
    g.toRingHom.Finite ∧ Function.Injective g := by
  classical
  intro π g
  let G := I.quotientGrading
  let x (i : σ) := π (X i)
  let L := projectionLinearForm (fun i j ↦ (M i j : k))
  let : ∀ d, Module.Finite k (G d) := fun d ↦ Module.Finite.iff_fg.mpr
    ((homogeneousSubmodule_fg σ k d).map π.toLinearMap)
  have hs (d : ℕ) : (G 1) ^ d = G d := by
    change ((homogeneousSubmodule σ k 1).map π.toLinearMap) ^ d = (homogeneousSubmodule σ k d).map π.toLinearMap
    rw [← Submodule.map_pow, homogeneousSubmodule_one_pow]
  let J := Ideal.span (Set.range x)
  have hxs : G 1 ≤ J.restrictScalars k := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp ha
    rw [homogeneousSubmodule_one_eq_span_X] at hp
    have hm : Submodule.span k (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.comap π.toRingHom J).restrictScalars k :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact Ideal.subset_span (Set.mem_range_self i))
    exact hm hp
  have hL (i : Fin n) : π (L i) ∈ G 1 := by
    apply Submodule.mem_map.mpr
    refine ⟨L i, ?_, rfl⟩
    change (∑ j, C (M i j : k) * X j).IsHomogeneous 1
    exact IsHomogeneous.sum _ _ _ (fun j _ ↦ (isHomogeneous_X _ j).C_mul _)
  have hf := finite_aeval_of_irrelevant_le_radical G (fun i ↦ π (L i)) hL hs J
    (IsNoetherian.noetherian _) hxs ((projectionQuotient_radical_iff I.toIdeal M).mp hcenter)
  have hg : g = MvPolynomial.aeval (R := k) (fun i ↦ π (L i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    change π (MvPolynomial.aeval L (X i)) = MvPolynomial.aeval _ (X i)
    simp
  rw [hg]
  refine ⟨hf, ?_⟩
  have hd : ringKrullDim (MvPolynomial (Fin n) k) = n := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  let : FiniteRingKrullDim (MvPolynomial (Fin n) k) := FiniteRingKrullDim.of_ringKrullDim_eq_natCast hd
  exact RingHom.injective_of_isIntegral_of_ringKrullDim_le _ hf.to_isIntegral (by rw [hd,hdim])

/-- For a homogeneous coefficient family and fixed cone dimension, one bounded
integer grid contains a normalization matrix for every proper specialization
of the given dimension. -/
theorem exists_uniform_linear_normalization_family [CharZero k]
    (F : ι → MvPolynomial σ (MvPolynomial τ k)) (d : ι → ℕ)
    (hF : ∀ j, (F j).IsHomogeneous (d j)) (n : ℕ) :
    ∃ B : ℕ, ∀ c : τ → k,
      let I := Ideal.span (Set.range (fun j ↦ (F j).map (MvPolynomial.eval c)))
      I ≠ ⊤ → ringKrullDim (MvPolynomial σ k ⧸ I) = n →
      ∃ M : Fin n → σ → ℕ, (∀ i j, M i j ≤ B) ∧
        let g := (Ideal.Quotient.mkₐ k I).comp (projectionPullback (fun i j ↦ (M i j : k)))
        g.toRingHom.Finite ∧ Function.Injective g := by
  obtain ⟨B,hB⟩ := exists_uniform_centerFree_projection (α := Fin n) F d hF
  refine ⟨B, ?_⟩
  intro c I hI hdim
  let J : HomogeneousIdeal (homogeneousSubmodule σ k) := ⟨I, by
    apply Ideal.homogeneous_span
    rintro _ ⟨i,rfl⟩
    exact ⟨d i, (hF i).map _⟩⟩
  obtain ⟨M,hM,hcenter⟩ := hB c (exists_centerFree_of_polynomial_cone_dimension J hI n hdim)
  exact ⟨M,hM,finite_injective_projection_of_centerFree J n hdim M hcenter⟩

abbrev universalHomogeneousParameter (σ : Type*) (d : ι → ℕ) :=
  Σ i : ι, projectionLayerRows σ (d i)

noncomputable def universalHomogeneousEquation (d : ι → ℕ) (i : ι) :
    MvPolynomial σ (MvPolynomial (universalHomogeneousParameter σ d) k) :=
  ∑ m : projectionLayerRows σ (d i), monomial m.val (X (⟨i,m⟩ : universalHomogeneousParameter σ d))

theorem universalHomogeneousEquation_homogeneous (d : ι → ℕ) (i : ι) :
    (universalHomogeneousEquation (k := k) (σ := σ) d i).IsHomogeneous (d i) :=
  IsHomogeneous.sum _ _ _ (fun m _ ↦ isHomogeneous_monomial _ m.property)

theorem universalHomogeneousEquation_specialize
    (d : ι → ℕ) (f : ι → MvPolynomial σ k) (hf : ∀ i, (f i).IsHomogeneous (d i))
    (i : ι) :
    (universalHomogeneousEquation (k := k) d i).map
      (MvPolynomial.eval (fun im : universalHomogeneousParameter σ d ↦ (f im.1).coeff im.2.val)) =
      f i := by
  classical
  let T := universalHomogeneousParameter σ d
  let c (im : T) : k := (f im.1).coeff im.2.val
  change (∑ m : projectionLayerRows σ (d i), monomial m.val (X (⟨i,m⟩ : T))).map _ = _
  rw [map_sum]
  simp only [map_monomial, eval_X, c]
  ext u
  rw [coeff_sum]
  by_cases hu : u.degree = d i
  · let v : projectionLayerRows σ (d i) := ⟨u,hu⟩
    rw [Finset.sum_eq_single v]
    · simp [v]
    · intro w hw hwv
      simp [coeff_monomial, show w.val ≠ u from fun h ↦ hwv (Subtype.ext h)]
    · simp
  · have hcoeff : (f i).coeff u = 0 := by
      by_contra hn
      apply hu
      rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
      exact (hf i) hn
    rw [hcoeff]
    apply Finset.sum_eq_zero
    intro m _
    simp [coeff_monomial, show m.val ≠ u from fun h ↦ hu (h ▸ m.property)]

/-- The same matrix bound works for every tuple of homogeneous equations of
the prescribed degrees whose proper cone has the prescribed dimension. -/
theorem exists_uniform_linear_normalization_by_degrees [CharZero k]
    (d : ι → ℕ) (n : ℕ) :
    ∃ B : ℕ, ∀ f : ι → MvPolynomial σ k, (∀ i, (f i).IsHomogeneous (d i)) →
      let I := Ideal.span (Set.range f)
      I ≠ ⊤ → ringKrullDim (MvPolynomial σ k ⧸ I) = n →
      ∃ M : Fin n → σ → ℕ, (∀ i j, M i j ≤ B) ∧
        let g := (Ideal.Quotient.mkₐ k I).comp (projectionPullback (fun i j ↦ (M i j : k)))
        g.toRingHom.Finite ∧ Function.Injective g := by
  classical
  let F := universalHomogeneousEquation (k := k) (σ := σ) d
  obtain ⟨B,hB⟩ := exists_uniform_linear_normalization_family F d
    (universalHomogeneousEquation_homogeneous d) n
  refine ⟨B, ?_⟩
  intro f hf I hI hdim
  let c (im : universalHomogeneousParameter σ d) : k := (f im.1).coeff im.2.val
  have he : (fun i ↦ (F i).map (MvPolynomial.eval c)) = f :=
    funext (universalHomogeneousEquation_specialize d f hf)
  have hc := hB c
  dsimp only at hc
  rw [he] at hc
  exact hc hI hdim

/-- A common degree cap suffices, even when the degrees of the individual
equations vary between specializations. -/
theorem exists_uniform_linear_normalization_by_degree_cap [CharZero k]
    (D n : ℕ) :
    ∃ B : ℕ, ∀ f : ι → MvPolynomial σ k,
      (∀ i, ∃ d ≤ D, (f i).IsHomogeneous d) →
      let I := Ideal.span (Set.range f)
      I ≠ ⊤ → ringKrullDim (MvPolynomial σ k ⧸ I) = n →
      ∃ M : Fin n → σ → ℕ, (∀ i j, M i j ≤ B) ∧
        let g := (Ideal.Quotient.mkₐ k I).comp (projectionPullback (fun i j ↦ (M i j : k)))
        g.toRingHom.Finite ∧ Function.Injective g := by
  classical
  choose B hB using fun d : ι → Fin (D+1) ↦
    exists_uniform_linear_normalization_by_degrees (k := k) (σ := σ) (fun i ↦ (d i : ℕ)) n
  refine ⟨Finset.univ.sup B, ?_⟩
  intro f hf I hI hdim
  choose d hd hh using hf
  let e (i : ι) : Fin (D+1) := ⟨d i, Nat.lt_succ_iff.mpr (hd i)⟩
  obtain ⟨M,hM,hfin,hinj⟩ := hB e f hh hI hdim
  exact ⟨M, fun i j ↦ (hM i j).trans (Finset.le_sup (f := B) (Finset.mem_univ e)), hfin,hinj⟩

end Geometric

end Layer

end GonalityDensity

#print axioms GonalityDensity.mem_matrixSurjectivityOpen_iff
#print axioms GonalityDensity.exists_uniform_nat_projection_of_open_family

#print axioms GonalityDensity.mem_projectionLayerOpen_iff

#print axioms GonalityDensity.exists_uniform_centerFree_projection

#print axioms GonalityDensity.exists_uniform_linear_normalization_family

#print axioms GonalityDensity.exists_uniform_linear_normalization_by_degrees

#print axioms GonalityDensity.exists_uniform_linear_normalization_by_degree_cap
