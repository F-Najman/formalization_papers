import DensityMordellLangProjectionFrameEquations
import DensityMordellLangSmoothProjectiveProjection

/-! # The completed homogeneous frame on the selected integral cone -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues

universe u

variable {k α σ : Type u} [Field k] [NumberField k] [Fintype α] [Fintype σ]
  [DecidableEq α] [DecidableEq σ] {n : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- All homogeneous coordinates on the selected cone, expressed in the new
full frame. The first coordinate is the chosen projection pivot. -/
noncomputable def gradedPolynomialFrame
    (I : HomogeneousIdeal (homogeneousSubmodule α k))
    (M : Option (σ ⊕ Fin n) → α → k) :
    homogeneousSubmodule (Option (σ ⊕ Fin n)) k →+*ᵍ I.quotientGrading where
  toRingHom := ((Ideal.Quotient.mkₐ k I.toIdeal).comp (projectionPullback M)).toRingHom
  map_mem := by
    intro d T hT
    exact Submodule.mem_map.mpr ⟨projectionPullback M T,
      projectionPullback_homogeneous M hT, rfl⟩

theorem gradedPolynomialFrame_surjective
    (I : HomogeneousIdeal (homogeneousSubmodule α k))
    (b : Module.Basis (Option (σ ⊕ Fin n)) k (α → k)) :
    Function.Surjective (gradedPolynomialFrame I b) := by
  intro x
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective (I := I.toIdeal) x
  refine ⟨projectionPullback (projectionFrameInverse b) P,?_⟩
  change Ideal.Quotient.mk _ ((projectionPullback b).comp
    (projectionPullback (projectionFrameInverse b)) P) = _
  rw [(projectionPullback_inverse b).1]
  rfl

theorem gradedPolynomialFrame_compatibility
    (I : HomogeneousIdeal (homogeneousSubmodule α k))
    (M : Fin (n+1) → α → k) (p : Option (σ ⊕ Fin n) → α → k)
    (i : Fin (n+1)) (hzero : p none = M i)
    (hsucc : ∀ j : Fin n, p (some (Sum.inr j)) = M (i.succAbove j)) :
    let g := gradedPolynomialProjection I M
    let r := gradedPolynomialFrame I p
    (∀ a : k, r (C a) = g (C a)) ∧ r (X none) = g (X i) ∧
      (∀ j : Fin n, r (X (some (Sum.inr j))) = g (X (i.succAbove j))) := by
  intro g r
  constructor
  · intro a
    change Ideal.Quotient.mk I.toIdeal (projectionPullback p (C a)) =
      Ideal.Quotient.mk I.toIdeal (projectionPullback M (C a))
    simp [projectionPullback]
  constructor
  · change Ideal.Quotient.mk I.toIdeal (projectionPullback p (X none)) =
      Ideal.Quotient.mk I.toIdeal (projectionPullback M (X i))
    simp [projectionPullback,projectionLinearForm,hzero]
  · intro j
    change Ideal.Quotient.mk I.toIdeal (projectionPullback p (X (some (Sum.inr j)))) =
      Ideal.Quotient.mk I.toIdeal (projectionPullback M (X (i.succAbove j)))
    simp [projectionPullback, projectionLinearForm,hsucc]

/-- The projective point used by the chart has the actual coordinates of the
bounded linear image of the original projective point. -/
theorem gradedPolynomialFrame_point_height
    (I : HomogeneousIdeal (homogeneousSubmodule α k))
    (p : Option (σ ⊕ Fin n) → α → k)
    (x : α → k) (eval : (MvPolynomial α k ⧸ I.toIdeal) →+* k)
    (heval : eval.comp (Ideal.Quotient.mk I.toIdeal) = MvPolynomial.eval x) :
    Height.logHeight (fun t : Option (σ ⊕ Fin n) => eval (gradedPolynomialFrame I p (X t))) ≤
      totalWeight k * Real.log (Nat.card α) +
        Height.logHeight (fun ij : Option (σ ⊕ Fin n) × α => p ij.1 ij.2) + Height.logHeight x := by
  have he (t : Option (σ ⊕ Fin n)) : eval (gradedPolynomialFrame I p (X t)) =
      ∑ j, p t j * x j := by
    change (eval.comp (Ideal.Quotient.mk I.toIdeal)) (projectionPullback p (X t)) = _
    rw [heval]
    simp [projectionPullback, projectionLinearForm]
  simp_rw [he]
  exact logHeight_linearMap_apply_le (fun ij : Option (σ ⊕ Fin n) × α => p ij.1 ij.2) x



/-- Dominant linear projection forces its chosen rows to be independent. -/
theorem linearIndependent_rows_of_injective_graded_projection
    (I : HomogeneousIdeal (homogeneousSubmodule α k))
    (M : Fin (n+1) → α → k) (hinj : Function.Injective (gradedPolynomialProjection I M)) :
    LinearIndependent k M := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let P : MvPolynomial (Fin (n+1)) k := ∑ t, C (c t) * X t
  have hp : projectionPullback M P = 0 := by
    simp only [P,map_sum,map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      projectionPullback,aeval_X,projectionLinearForm,mul_sum]
    simp only [← mul_assoc,← C_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_mul,← map_sum]
    have hj : ∑ t, c t * M t j = 0 := by
      simpa [Pi.smul_apply,smul_eq_mul] using congrFun hc j
    rw [hj,map_zero,zero_mul]
  have hP : P = 0 := hinj (by
    change Ideal.Quotient.mk I.toIdeal (projectionPullback M P) =
      (gradedPolynomialProjection I M) 0
    rw [hp,map_zero,map_zero])
  have hi := congrArg (fun Q : MvPolynomial (Fin (n+1)) k => Q.coeff (Finsupp.single i 1)) hP
  simpa [P,coeff_X,coeff_C_mul,Finsupp.single_eq_single_iff] using hi

/-- The selected cone centre condition transfers to the affine coefficient
input after the inverse frame change. The original form of the condition is
emptiness of the common projective locus of the cuts and the projection rows. -/
theorem projectionFrame_center_condition
    {ι : Type u} (F : ι → MvPolynomial α k)
    (b : Module.Basis (Option (σ ⊕ Fin n)) k (α → k))
    (M : Fin (n+1) → α → k) (i : Fin (n+1))
    (hzero : b none = M i)
    (hsucc : ∀ j : Fin n, b (some (Sum.inr j)) = M (i.succAbove j))
    (h : Ideal.span (Set.range (X : α → MvPolynomial α k)) ≤
      (Ideal.span (Set.range F ∪ Set.range (projectionLinearForm M))).radical) :
    let ζ : MvPolynomial (Option (σ ⊕ Fin n)) k →ₐ[k] MvPolynomial σ k :=
      aeval (fun v => v.elim (0 : MvPolynomial σ k) (Sum.elim X (fun _ => 0)))
    Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
      (Ideal.span (Set.range (fun j => ζ (projectionPullback (projectionFrameInverse b) (F j))))).radical := by
  intro ζ
  let ψ := ζ.comp (projectionPullback (projectionFrameInverse b))
  let J := Ideal.span (Set.range F ∪ Set.range (projectionLinearForm M))
  let J' := Ideal.span (Set.range (fun j => ψ (F j)))
  have hb (j : Option (σ ⊕ Fin n)) :
      ψ (projectionLinearForm b j) = ζ (X j) := by
    have he := DFunLike.congr_fun (projectionPullback_inverse b).2 (X j)
    exact congrArg ζ (by simpa [projectionPullback] using he)
  have hM (j : Fin (n+1)) : ψ (projectionLinearForm M j) = 0 := by
    by_cases hj : j = i
    · subst j
      rw [show projectionLinearForm M i = projectionLinearForm b none by
        simp [projectionLinearForm,hzero],hb]
      simp [ζ]
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj
      rw [show projectionLinearForm M (i.succAbove j) =
        projectionLinearForm b (some (.inr j)) by simp [projectionLinearForm,hsucc],hb]
      simp [ζ]
  have hJ : J ≤ J'.comap ψ.toRingHom := by
    apply Ideal.span_le.mpr
    rintro a (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · exact Ideal.subset_span (Set.mem_range_self j)
    · change ψ (projectionLinearForm M j) ∈ J'
      rw [hM]
      exact Ideal.zero_mem _
  have hR : J.radical ≤ J'.radical.comap ψ.toRingHom := by
    rw [Ideal.comap_radical]
    exact Ideal.radical_mono hJ
  apply Ideal.span_le.mpr
  rintro a ⟨j,rfl⟩
  have hf : projectionLinearForm b (some (.inl j)) ∈ J.radical := by
    apply Ideal.sum_mem
    intro l hl
    exact Ideal.mul_mem_left _ _ (h (Ideal.subset_span (Set.mem_range_self l)))
  have hh := hR hf
  change ψ (projectionLinearForm b (some (.inl j))) ∈ J'.radical at hh
  rw [hb] at hh
  change X j ∈ J'.radical
  simpa [ζ] using hh

#print axioms gradedPolynomialFrame_surjective
#print axioms gradedPolynomialFrame_point_height
#print axioms projectionFrame_center_condition
#print axioms linearIndependent_rows_of_injective_graded_projection

end GonalityDensity
