import DensityMordellLangActualProjectionFrame
import DensityMordellLangActualProjectionChartInput
import DensityMordellLangAffineHeightLocalProduct

/-! # The original homogeneous coordinate ratios in the actual chart -/

open MvPolynomial Finset Height HomogeneousLocalization

namespace GonalityDensity

universe u

variable {k α σ : Type u} [Field k] [NumberField k] [Fintype α] [Fintype σ]
  [DecidableEq α] [DecidableEq σ] {n : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- In the completed projection frame, the original coordinate divided by
the projection pivot is an affine linear polynomial in all remaining rows. -/
noncomputable def originalProjectionAffineForm
    (b : Module.Basis (Option (σ ⊕ Fin n)) k (α → k)) (a : α) : MvPolynomial (σ ⊕ Fin n) k :=
  projectionDenominatorSpecialization 1 (projectionPullback (projectionFrameInverse b) (X a))

theorem originalProjectionAffineForm_eq
    (b : Module.Basis (Option (σ ⊕ Fin n)) k (α → k)) (a : α) :
    originalProjectionAffineForm b a = C (projectionFrameInverse b a none) +
      ∑ j : σ ⊕ Fin n, C (projectionFrameInverse b a (some j)) * X j := by
  rw [originalProjectionAffineForm,show projectionPullback (projectionFrameInverse b) (X a) =
      projectionLinearForm (projectionFrameInverse b) a from aeval_X _ _,
    projectionLinearForm,Fintype.sum_option]
  rw [projectionDenominatorSpecialization_eq_aeval,map_one]
  simp

theorem originalProjectionAffineForm_degree
    (b : Module.Basis (Option (σ ⊕ Fin n)) k (α → k)) (a : α) :
    (originalProjectionAffineForm b a).totalDegree ≤ 1 :=
  (totalDegree_projectionDenominatorSpecialization_one _).trans
    (projectionPullback_homogeneous (projectionFrameInverse b) (isHomogeneous_X k a)).totalDegree_le


/-- Every coefficient of the affine row is zero or an entry of that same
row of the inverse frame matrix. -/
theorem originalProjectionAffineForm_coeff
    (b : Module.Basis (Option (σ ⊕ Fin n)) k (α → k)) (a : α)
    (m : (σ ⊕ Fin n) →₀ ℕ) :
    (originalProjectionAffineForm b a).coeff m = 0 ∨
      ∃ j, (originalProjectionAffineForm b a).coeff m = projectionFrameInverse b a j := by
  classical
  rw [originalProjectionAffineForm_eq,MvPolynomial.coeff_add, coeff_sum]
  by_cases hm : m = 0
  · subst m
    right
    refine ⟨none,?_⟩
    simp [coeff_C_mul,coeff_X,Finsupp.single_eq_zero]
  · by_cases hs : ∃ j, m = Finsupp.single j 1
    · obtain ⟨j,rfl⟩ := hs
      right
      refine ⟨some j,?_⟩
      simp [coeff_C,Ne.symm hm,coeff_C_mul,coeff_X,Finsupp.single_eq_single_iff,
        Finsupp.single_eq_zero,Finset.sum_ite_eq']
    · left
      push Not at hs
      simp [coeff_C,Ne.symm hm,coeff_C_mul,coeff_X,fun j => (hs j).symm]

/-- The inverse frame matrices themselves, before any normalization of their
coefficients, have bounded joint affine height because the input matrices
range over a finite set. -/
theorem exists_uniform_projectionFrameInverse_affine_height (L : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ b : Module.Basis (Option (σ ⊕ Fin n)) k (α → k),
      (∀ i j, ∃ t : ℕ, t ≤ L ∧ b i j = (t : k)) →
      logHeightAff (fun a : α × Option (σ ⊕ Fin n) => projectionFrameInverse b a.1 a.2) ≤ B := by
  classical
  let β := Option (σ ⊕ Fin n)
  let S := {b : Module.Basis β k (α → k) // ∀ i j, ∃ t : ℕ, t ≤ L ∧ b i j = (t : k)}
  let f (b : S) (i : β) (j : α) : Fin (L+1) :=
    ⟨(b.property i j).choose, Nat.lt_succ_of_le (b.property i j).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro b c h
    apply Subtype.ext
    apply DFunLike.coe_injective
    funext i j
    have hh := congrArg (fun q : β → α → Fin (L+1) => (q i j).val) h
    exact (b.property i j).choose_spec.2.trans
      ((congrArg (fun t : ℕ => (t : k)) hh).trans (c.property i j).choose_spec.2.symm)
  letI : Finite S := Finite.of_injective f hf
  letI := Fintype.ofFinite S
  let h (b : S) := logHeightAff (fun a : α × β => projectionFrameInverse b.val a.1 a.2)
  have hh (b : S) : 0 ≤ h b := logHeightAff_nonneg _
  refine ⟨∑ b : S, h b, sum_nonneg (fun b _ => hh b),?_⟩
  intro b hb
  exact Finset.single_le_sum (f := h) (fun b _ => hh b) (Finset.mem_univ ⟨b,hb⟩)

/-- The affine polynomial for each original coordinate evaluates to the
actual normalized homogeneous localization coordinate on the chosen chart. -/
theorem originalProjectionAffineForm_aeval
    (I : HomogeneousIdeal (homogeneousSubmodule α k))
    (M : Fin (n+1) → α → k) (i : Fin (n+1))
    (b : Module.Basis (Option (σ ⊕ Fin n)) k (α → k))
    (hzero : b none = M i) (hsucc : ∀ j : Fin n, b (some (Sum.inr j)) = M (i.succAbove j))
    (a : α) :
    let H := I.quotientGrading
    let g := gradedPolynomialProjection I M
    let p := gradedPolynomialFrame I b
    let A := projectionSourceChart g i 1
    let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
    letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
    letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
    let y := projectionChartComplementaryCoordinates H g p i
    aeval (Sum.elim y (etaleCoordinate (k := k))) (originalProjectionAffineForm b a) =
      projectionChartReadCone g i 1 (Ideal.Quotient.mk I.toIdeal (X a)) := by
  intro H g p A ρ y
  obtain ⟨hpC,hp0,hpX⟩ := gradedPolynomialFrame_compatibility I M b i hzero hsucc
  have ha := (projectionChart_generation_and_specialized_cuts H g p i
    (gradedPolynomialFrame_surjective I b) hpC hp0 hpX).2
      (projectionPullback (projectionFrameInverse b) (X a))
  have he : p (projectionPullback (projectionFrameInverse b) (X a)) =
      Ideal.Quotient.mk I.toIdeal (X a) := by
    change Ideal.Quotient.mk _ ((projectionPullback b).comp
      (projectionPullback (projectionFrameInverse b)) (X a)) = _
    rw [(projectionPullback_inverse b).1]
    rfl
  exact ha.trans (congrArg (projectionChartReadCone g i 1) he)

/-- The chosen point on the chart evaluates every original coordinate as
its ratio to the chosen projection row. -/
theorem originalProjectionChart_coordinate_ratio
    (I : HomogeneousIdeal (homogeneousSubmodule α k))
    (M : Fin (n+1) → α → k) (i : Fin (n+1))
    (eval : (MvPolynomial α k ⧸ I.toIdeal) →+* k)
    (a : α)
    (hconst : ∀ c : k, eval (gradedPolynomialProjection I M (C c)) = c)
    (hu : IsUnit (eval (gradedPolynomialProjection I M (normalizedProjectionDenominator i 1)))) :
    let g := gradedPolynomialProjection I M
    (projectionChartPointAlgHom g i 1 one_ne_zero eval hconst hu)
        (projectionChartReadCone g i 1 (Ideal.Quotient.mk I.toIdeal (X a))) =
      eval (Ideal.Quotient.mk I.toIdeal (X a)) / eval (g (normalizedProjectionDenominator i 1)) := by
  intro g
  exact projectionChartReadCone_eval_degree_one g i 1 eval hu _
    (Submodule.mem_map.mpr ⟨X a,isHomogeneous_X _ _,rfl⟩)

/-- The full numerator center has affine height at most the projective
height of the new homogeneous frame, with leading coefficient one. -/
theorem logHeightAff_projectionChartFullCenter_le
    (I : HomogeneousIdeal (homogeneousSubmodule α k))
    (M : Fin (n+1) → α → k) (i : Fin (n+1))
    (b : Module.Basis (Option (σ ⊕ Fin n)) k (α → k))
    (hzero : b none = M i) (hsucc : ∀ j : Fin n, b (some (Sum.inr j)) = M (i.succAbove j))
    (eval : (MvPolynomial α k ⧸ I.toIdeal) →+* k)
    (hconst : ∀ c : k, eval (gradedPolynomialProjection I M (C c)) = c)
    (hu : IsUnit (eval (gradedPolynomialProjection I M (normalizedProjectionDenominator i 1)))) :
    let H := I.quotientGrading
    let g := gradedPolynomialProjection I M
    let p := gradedPolynomialFrame I b
    let A := projectionSourceChart g i 1
    let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
    letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
    letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
    let y := projectionChartComplementaryCoordinates H g p i
    let φ := projectionChartPointAlgHom g i 1 one_ne_zero eval hconst hu
    logHeightAff (fun j : σ ⊕ Fin n => φ (Sum.elim y (etaleCoordinate (k := k)) j)) ≤
      Height.logHeight (fun t : Option (σ ⊕ Fin n) => eval (p (X t))) := by
  intro H g p A ρ y φ
  letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
  letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
  obtain ⟨_,hp0,hpX⟩ := gradedPolynomialFrame_compatibility I M b i hzero hsucc
  let u (t : Option (σ ⊕ Fin n)) := eval (p (X t))
  have hu₀ : u none ≠ 0 := by
    change eval (p (X none)) ≠ 0
    rw [hp0]
    simpa [normalizedProjectionDenominator] using hu.ne_zero
  have hE (j : σ ⊕ Fin n) :
      φ (Sum.elim y (etaleCoordinate (k := k)) j) = u (some j) / u none := by
    have hh := projectionChart_point_coordinates H g p i hp0 hpX eval hconst hu j
    cases j <;> exact hh
  simp_rw [hE]
  exact (Height.logHeightAff_comp_le some (fun t => u t / u none)).trans
    (logHeightAff_coordinateRatios u none hu₀).le

#print axioms originalProjectionAffineForm_coeff
#print axioms exists_uniform_projectionFrameInverse_affine_height
#print axioms originalProjectionAffineForm_aeval
#print axioms originalProjectionChart_coordinate_ratio
#print axioms logHeightAff_projectionChartFullCenter_le

end GonalityDensity
