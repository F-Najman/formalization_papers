import DensityMordellLangUniversalProjectionOpens

/-! # Simultaneously center-free and tangent-injective linear projections -/

namespace GonalityDensity

open Matrix MvPolynomial Finset TopologicalSpace

variable {k σ ι : Type*} [Field k] [CharZero k] [Fintype σ] [Fintype ι]

omit [CharZero k] in
private theorem matrix_det_eval {τ r s : Type*} [Fintype r] [Fintype s] [DecidableEq r]
    (T : Matrix r s (MvPolynomial τ k)) (W : Matrix s r k) (c : τ → k) :
    MvPolynomial.eval c ((T * W.map C).det) = ((T.map (MvPolynomial.eval c)) * W).det := by
  rw [RingHom.map_det]
  change ((T * W.map C).map (MvPolynomial.eval c)).det = _
  rw [Matrix.map_mul]
  congr 2
  ext i j
  simp

omit [CharZero k] [Fintype ι] in
private theorem exists_left_matrix_inverse {r : Type*} [Fintype r] [DecidableEq r]
    (W : Matrix σ r k) (hW : Function.Injective W.mulVec) :
    ∃ L : Matrix r σ k, L * W = 1 := by
  classical
  obtain ⟨f,hf⟩ := W.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hW)
  let L : Matrix r σ k := LinearMap.toMatrix' f
  refine ⟨L, ?_⟩
  apply Matrix.mulVec_injective
  funext x
  change (L * W).mulVec x = (1 : Matrix r r k).mulVec x
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  have h := LinearMap.congr_fun hf x
  simpa only [L, LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply, LinearMap.toMatrix'_mulVec] using h

private noncomputable def universalCenterForms {r : Type*}
    (f : ι → MvPolynomial σ k) :
    ι ⊕ r → MvPolynomial σ (MvPolynomial (r × σ) k) :=
  Sum.elim (fun i ↦ (f i).map C) (fun i ↦ ∑ j, C (X (i,j)) * X j)

omit [CharZero k] [Fintype ι] in
private theorem universalCenterForms_homogeneous {r : Type*}
    (f : ι → MvPolynomial σ k) (d : ι → ℕ) (hf : ∀ i, (f i).IsHomogeneous (d i))
    (i : ι ⊕ r) :
    (universalCenterForms f i).IsHomogeneous (Sum.elim d (fun _ ↦ 1) i) := by
  cases i with
  | inl i => exact (hf i).map _
  | inr i =>
    change (∑ j, C (X (i,j) : MvPolynomial (r × σ) k) * X j).IsHomogeneous 1
    exact IsHomogeneous.sum _ _ _ (fun j _ ↦ (isHomogeneous_X _ j).C_mul _)

omit [CharZero k] [Fintype ι] in
private theorem universalCenterForms_ideal {r : Type*}
    (f : ι → MvPolynomial σ k) (z : r × σ → k) :
    Ideal.span (Set.range (fun j : ι ⊕ r ↦ (universalCenterForms f j).map (MvPolynomial.eval z))) =
      Ideal.span (Set.range f) ⊔ Ideal.span
        (Set.range (projectionLinearForm (fun i j ↦ z (i,j)))) := by
  classical
  have he (i : r) : (universalCenterForms f (Sum.inr i)).map (MvPolynomial.eval z) =
      projectionLinearForm (fun i j ↦ z (i,j)) i := by
    simp [universalCenterForms, projectionLinearForm]
  have hf (i : ι) : (universalCenterForms f (Sum.inl i : ι ⊕ r)).map
      (MvPolynomial.eval z) = f i := by
    ext a
    simp [universalCenterForms, coeff_map]
  rw [← Ideal.span_union]
  congr 1
  ext p
  constructor
  · rintro ⟨i | j,rfl⟩
    · exact Or.inl ⟨i,(hf i).symm⟩
    · exact Or.inr ⟨j,(he j).symm⟩
  · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
    · exact ⟨Sum.inl i,hf i⟩
    · exact ⟨Sum.inr j,he j⟩

/-- If one integral matrix has empty projective center and the chosen tangent
frame has full column rank, one integral matrix meets both conditions at once. -/
theorem exists_centerFree_tangent_projection
    (f : ι → MvPolynomial σ k) (d : ι → ℕ) (hf : ∀ i, (f i).IsHomogeneous (d i))
    (n : ℕ) (W : Matrix σ (Fin n) k) (hW : Function.Injective W.mulVec)
    (hcenter : ∃ M₀ : Fin n → σ → ℕ, idealOfVars σ k ≤
      (Ideal.span (Set.range f) ⊔ Ideal.span
        (Set.range (projectionLinearForm (fun i j ↦ (M₀ i j : k))))).radical) :
    ∃ M : Fin n → σ → ℕ, idealOfVars σ k ≤
      (Ideal.span (Set.range f) ⊔ Ideal.span
        (Set.range (projectionLinearForm (fun i j ↦ (M i j : k))))).radical ∧
      ((Matrix.of (fun i j ↦ (M i j : k))) * W).det ≠ 0 := by
  classical
  obtain ⟨M₀,hM₀⟩ := hcenter
  let z₀ : Fin n × σ → k := fun ij ↦ M₀ ij.1 ij.2
  let J := Ideal.span (Set.range f) ⊔ Ideal.span
    (Set.range (projectionLinearForm (fun i j ↦ z₀ (i,j))))
  obtain ⟨D,hD⟩ := (idealOfVars_le_radical_iff_full_layer J).mp hM₀
  let E := universalCenterForms (r := Fin n) f
  let w := Sum.elim d (fun (_ : Fin n) ↦ 1)
  let A := projectionLayerMatrix E w D
  have hA : Function.Surjective ((A.map (MvPolynomial.eval z₀)).mulVec) := by
    apply (mem_matrixSurjectivityOpen_iff A z₀).mp
    apply (mem_projectionLayerOpen_iff E w D z₀ (universalCenterForms_homogeneous f d hf)).mpr
    rw [universalCenterForms_ideal]
    exact hD
  obtain ⟨U,hU⟩ := (surjective_eval_matrix_iff_exists_det A z₀).mp hA
  let P := (A * U.map C).det
  have hP : P ≠ 0 := by
    intro h
    apply hU
    change MvPolynomial.eval z₀ P = 0
    rw [h, map_zero]
  let V : Matrix (Fin n) σ (MvPolynomial (Fin n × σ) k) := fun i j ↦ X (i,j)
  let Q := (V * W.map C).det
  obtain ⟨L,hL⟩ := exists_left_matrix_inverse W hW
  have hQ : Q ≠ 0 := by
    intro h
    have hh := congrArg (MvPolynomial.eval (fun ij : Fin n × σ ↦ L ij.1 ij.2)) h
    rw [show Q = (V * W.map C).det from rfl, matrix_det_eval, map_zero] at hh
    have hVL : V.map (MvPolynomial.eval (fun ij : Fin n × σ ↦ L ij.1 ij.2)) = L := by
      ext i j
      exact eval_X _
    rw [hVL,hL,Matrix.det_one] at hh
    exact one_ne_zero hh
  obtain ⟨m,-,hm⟩ := exists_nat_eval_ne_zero_sum_le_totalDegree (mul_ne_zero hP hQ)
  let z : Fin n × σ → k := fun ij ↦ m ij
  rw [map_mul, mul_ne_zero_iff] at hm
  let M : Fin n → σ → ℕ := fun i j ↦ m (i,j)
  refine ⟨M, ?_, ?_⟩
  · have hh := (mem_projectionLayerOpen_iff E w D z (universalCenterForms_homogeneous f d hf)).mp
      ((mem_matrixSurjectivityOpen_iff A z).mpr
        ((surjective_eval_matrix_iff_exists_det A z).mpr ⟨U,hm.1⟩))
    rw [universalCenterForms_ideal] at hh
    exact (idealOfVars_le_radical_iff_full_layer _).mpr ⟨D,hh⟩
  · have hq := hm.2
    change MvPolynomial.eval z ((V * W.map C).det) ≠ 0 at hq
    rw [matrix_det_eval] at hq
    have hVM : V.map (MvPolynomial.eval z) = Matrix.of (fun i j ↦ (M i j : k)) := by
      ext i j
      exact eval_X _
    rwa [hVM] at hq

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Uniform integral normalization of proper cones in a fixed coefficient
family, also restricting to an isomorphism on a prescribed tangent frame. -/
theorem exists_uniform_linear_normalization_family_tangent
    {τ : Type*} [Fintype τ] (F : ι → MvPolynomial σ (MvPolynomial τ k)) (d : ι → ℕ)
    (hF : ∀ i, (F i).IsHomogeneous (d i)) (n : ℕ) :
    ∃ B : ℕ, ∀ (c : τ → k) (W : Matrix σ (Fin n) k), Function.Injective W.mulVec →
      let I := Ideal.span (Set.range (fun j ↦ (F j).map (MvPolynomial.eval c)))
      I ≠ ⊤ → ringKrullDim (MvPolynomial σ k ⧸ I) = n →
      ∃ M : Fin n → σ → ℕ, (∀ i j, M i j ≤ B) ∧
        ((Matrix.of (fun i j ↦ (M i j : k))) * W).det ≠ 0 ∧
        let g := (Ideal.Quotient.mkₐ k I).comp (projectionPullback (fun i j ↦ (M i j : k)))
        g.toRingHom.Finite ∧ Function.Injective g := by
  classical
  let T := τ ⊕ (σ × Fin n)
  let F' (i : ι) : MvPolynomial σ (MvPolynomial T k) := (F i).map (rename Sum.inl).toRingHom
  have hF' (i : ι) : (F' i).IsHomogeneous (d i) := (hF i).map _
  let V : Matrix σ (Fin n) (MvPolynomial T k) := fun j l ↦ X (Sum.inr (j,l))
  let P (M : Fin n → σ → ℕ) :=
    ((Matrix.of (fun i j ↦ (M i j : MvPolynomial T k))) * V).det
  let O (M : Fin n → σ → ℕ) := projectionCenterOpen F' d M ⊓ PrimeSpectrum.basicOpen (P M)
  obtain ⟨B,hB⟩ := exists_uniform_nat_projection_of_open_family O
  refine ⟨B, ?_⟩
  intro c W hW I hI hdim
  let z : T → k := Sum.elim c (fun jl ↦ W jl.1 jl.2)
  have he (i : ι) : (F' i).map (MvPolynomial.eval z) = (F i).map (MvPolynomial.eval c) := by
    ext a
    simp [F', coeff_map, eval_rename, z, Function.comp_def]
  have hcc (M : Fin n → σ → ℕ) : centerFamilyIdeal F' z M = centerFamilyIdeal F c M := by
    unfold centerFamilyIdeal
    rw [funext he]
  have hdet (M : Fin n → σ → ℕ) : MvPolynomial.eval z (P M) =
      ((Matrix.of (fun i j ↦ (M i j : k))) * W).det := by
    change MvPolynomial.eval z
      (((Matrix.of (fun i j ↦ (M i j : MvPolynomial T k))) * V).det) = _
    rw [RingHom.map_det]
    change (((Matrix.of (fun i j ↦ (M i j : MvPolynomial T k))) * V).map
      (MvPolynomial.eval z)).det = _
    rw [Matrix.map_mul]
    congr 2
    · ext i j
      exact map_natCast (MvPolynomial.eval z) (M i j)
    · ext j i
      exact eval_X _
  have hmem (M : Fin n → σ → ℕ) :
      projectionCoefficientPoint z ∈ O M ↔
      idealOfVars σ k ≤ (centerFamilyIdeal F c M).radical ∧
        ((Matrix.of (fun i j ↦ (M i j : k))) * W).det ≠ 0 := by
    change projectionCoefficientPoint z ∈
      projectionCenterOpen F' d M ⊓ PrimeSpectrum.basicOpen (P M) ↔ _
    rw [Opens.mem_inf, mem_projectionCenterOpen_iff F' d hF' z M, hcc,
      PrimeSpectrum.mem_basicOpen]
    change (_ ∧ MvPolynomial.eval z (P M) ≠ 0) ↔ _
    rw [hdet]
  let J : HomogeneousIdeal (homogeneousSubmodule σ k) := ⟨I, by
    apply Ideal.homogeneous_span
    rintro _ ⟨i,rfl⟩
    exact ⟨d i, (hF i).map _⟩⟩
  obtain ⟨M₀,hM₀,hM₀W⟩ := exists_centerFree_tangent_projection _ d
    (fun i ↦ (hF i).map _) n W hW (exists_centerFree_of_polynomial_cone_dimension J hI n hdim)
  obtain ⟨M,hM,hGood⟩ := hB z ⟨M₀,(hmem M₀).mpr ⟨hM₀,hM₀W⟩⟩
  obtain ⟨hcenter,hT⟩ := (hmem M).mp hGood
  exact ⟨M,hM,hT,finite_injective_projection_of_centerFree J n hdim M hcenter⟩

/-- The uniform normalization and tangent determinant bound depend only on the
degrees and number of equations, the ambient dimensions and the base field. -/
theorem exists_uniform_linear_normalization_by_degrees_tangent (d : ι → ℕ) (n : ℕ) :
    ∃ B : ℕ, ∀ (f : ι → MvPolynomial σ k) (W : Matrix σ (Fin n) k),
      (∀ i, (f i).IsHomogeneous (d i)) → Function.Injective W.mulVec →
      let I := Ideal.span (Set.range f)
      I ≠ ⊤ → ringKrullDim (MvPolynomial σ k ⧸ I) = n →
      ∃ M : Fin n → σ → ℕ, (∀ i j, M i j ≤ B) ∧
        ((Matrix.of (fun i j ↦ (M i j : k))) * W).det ≠ 0 ∧
        let g := (Ideal.Quotient.mkₐ k I).comp (projectionPullback (fun i j ↦ (M i j : k)))
        g.toRingHom.Finite ∧ Function.Injective g := by
  classical
  let F := universalHomogeneousEquation (k := k) (σ := σ) d
  obtain ⟨B,hB⟩ := exists_uniform_linear_normalization_family_tangent F d
    (universalHomogeneousEquation_homogeneous d) n
  refine ⟨B, ?_⟩
  intro f W hf hW I hI hdim
  let c (im : universalHomogeneousParameter σ d) : k := (f im.1).coeff im.2.val
  have he : (fun i ↦ (F i).map (MvPolynomial.eval c)) = f :=
    funext (universalHomogeneousEquation_specialize d f hf)
  have hc := hB c W hW
  dsimp only at hc
  rw [he] at hc
  exact hc hI hdim

/-- Uniform tangent normalization with a common cap on all input degrees. -/
theorem exists_uniform_linear_normalization_by_degree_cap_tangent (D n : ℕ) :
    ∃ B : ℕ, ∀ (f : ι → MvPolynomial σ k) (W : Matrix σ (Fin n) k),
      (∀ i, ∃ d ≤ D, (f i).IsHomogeneous d) → Function.Injective W.mulVec →
      let I := Ideal.span (Set.range f)
      I ≠ ⊤ → ringKrullDim (MvPolynomial σ k ⧸ I) = n →
      ∃ M : Fin n → σ → ℕ, (∀ i j, M i j ≤ B) ∧
        ((Matrix.of (fun i j ↦ (M i j : k))) * W).det ≠ 0 ∧
        let g := (Ideal.Quotient.mkₐ k I).comp (projectionPullback (fun i j ↦ (M i j : k)))
        g.toRingHom.Finite ∧ Function.Injective g := by
  classical
  choose B hB using fun d : ι → Fin (D+1) ↦
    exists_uniform_linear_normalization_by_degrees_tangent (k := k) (σ := σ)
      (fun i ↦ (d i : ℕ)) n
  refine ⟨Finset.univ.sup B, ?_⟩
  intro f W hf hW I hI hdim
  choose d hd hh using hf
  let e (i : ι) : Fin (D+1) := ⟨d i, Nat.lt_succ_iff.mpr (hd i)⟩
  obtain ⟨M,hM,hT,hfin,hinj⟩ := hB e f W hh hW hI hdim
  exact ⟨M, fun i j ↦ (hM i j).trans (Finset.le_sup (f := B) (Finset.mem_univ e)), hT,hfin,hinj⟩

/-- It is enough to have bounded equations for an ambient cone of the same
dimension as the chosen component. The tangent frame may be that of the true
component. In particular a bounded set-theoretic presentation suffices. -/
theorem exists_uniform_linear_normalization_of_bounded_ambient_tangent (D n : ℕ) :
    ∃ B : ℕ, ∀ (f : ι → MvPolynomial σ k) (W : Matrix σ (Fin n) k),
      (∀ i, ∃ d ≤ D, (f i).IsHomogeneous d) → Function.Injective W.mulVec →
      let J := Ideal.span (Set.range f)
      J ≠ ⊤ → ringKrullDim (MvPolynomial σ k ⧸ J) = n →
      ∀ I : Ideal (MvPolynomial σ k), J ≤ I → ringKrullDim (MvPolynomial σ k ⧸ I) = n →
      ∃ M : Fin n → σ → ℕ, (∀ i j, M i j ≤ B) ∧
        ((Matrix.of (fun i j ↦ (M i j : k))) * W).det ≠ 0 ∧
        let g := (Ideal.Quotient.mkₐ k I).comp (projectionPullback (fun i j ↦ (M i j : k)))
        g.toRingHom.Finite ∧ Function.Injective g := by
  obtain ⟨B,hB⟩ :=
    exists_uniform_linear_normalization_by_degree_cap_tangent (k := k) (σ := σ) (ι := ι) D n
  refine ⟨B, ?_⟩
  intro f W hf hW J hJ hdJ I hJI hdI
  obtain ⟨M,hM,hMW,hfin,-⟩ := hB f W hf hW hJ hdJ
  let L : Fin n → σ → k := fun i j ↦ M i j
  let π := Ideal.Quotient.factorₐ k hJI
  let a := (Ideal.Quotient.mkₐ k J).comp (projectionPullback L)
  let g := (Ideal.Quotient.mkₐ k I).comp (projectionPullback L)
  have he : π.comp a = g := by
    ext j
    rfl
  have hπ : π.toRingHom.Finite := RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective hJI)
  have hg : g.toRingHom.Finite := by
    rw [← he]
    exact hπ.comp hfin
  have hd : ringKrullDim (MvPolynomial (Fin n) k) = n := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  let : FiniteRingKrullDim (MvPolynomial (Fin n) k) := FiniteRingKrullDim.of_ringKrullDim_eq_natCast hd
  exact ⟨M,hM,hMW,hg,
    RingHom.injective_of_isIntegral_of_ringKrullDim_le _ hg.to_isIntegral (by rw [hd,hdI])⟩

end GonalityDensity

#print axioms GonalityDensity.exists_centerFree_tangent_projection

#print axioms GonalityDensity.exists_uniform_linear_normalization_family_tangent

#print axioms GonalityDensity.exists_uniform_linear_normalization_by_degree_cap_tangent

#print axioms GonalityDensity.exists_uniform_linear_normalization_of_bounded_ambient_tangent
