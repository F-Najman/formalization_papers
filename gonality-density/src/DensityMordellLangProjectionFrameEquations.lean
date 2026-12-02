import DensityMordellLangBoundedProjectionBasisCompletion
import DensityMordellLangFiniteLinearProjectionCut
import TauCeti.NumberTheory.Height.LinearForm

/-! # Coordinate change for the actual projection frame -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues

section Field

variable {k α β : Type*} [Field k] [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]

/-- Expressing each original coordinate row in a full new frame gives
the rows of the inverse change of coordinates. -/
noncomputable def projectionFrameInverse (b : Module.Basis β k (α → k)) : α → β → k :=
  fun i j => b.repr (Pi.single i (1 : k)) j

theorem projectionFrameInverse_left (b : Module.Basis β k (α → k)) (i j : α) :
    ∑ t, projectionFrameInverse b i t * b t j = (Pi.single i (1 : k) : α → k) j := by
  simpa [projectionFrameInverse, smul_eq_mul] using
    congrArg (fun x : α → k => x j) (b.sum_repr (Pi.single i (1 : k)))

theorem projectionFrameInverse_right (b : Module.Basis β k (α → k)) (i j : β) :
    ∑ t, b i t * projectionFrameInverse b t j = (Pi.single i (1 : k) : β → k) j := by
  have he : (∑ t : α, b i t • (Pi.single t (1 : k) : α → k)) = b i :=
    by simpa only [Pi.basisFun_apply, Pi.basisFun_repr] using
      (Pi.basisFun k α).sum_repr (b i)
  simpa [projectionFrameInverse, Finsupp.single_eq_pi_single, smul_eq_mul] using
    congrArg (fun y : α → k => b.repr y j) he

private theorem projectionPullback_comp {K : Type*} [Field K] {η ξ ζ : Type*} [Fintype ξ] [Fintype ζ]
      (M : η → ξ → K) (N : ξ → ζ → K) :
      (projectionPullback N).comp (projectionPullback M) =
        projectionPullback (fun i j => ∑ t, M i t * N t j)  := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, projectionPullback, aeval_X, projectionLinearForm,
      map_sum, map_mul, aeval_C]
  simp only [MvPolynomial.algebraMap_eq, mul_sum, sum_mul, map_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← C_mul]

/-- Linear substitution along the new coordinate frame is an algebra
isomorphism. Its inverse substitutes the old coordinates in the new frame. -/
theorem projectionPullback_inverse (b : Module.Basis β k (α → k)) :
    (projectionPullback b).comp (projectionPullback (projectionFrameInverse b)) = AlgHom.id k _ ∧
    (projectionPullback (projectionFrameInverse b)).comp (projectionPullback b) = AlgHom.id k _ := by
  classical
  constructor
  · rw [projectionPullback_comp]
    apply MvPolynomial.algHom_ext
    intro i
    simp [projectionPullback, projectionLinearForm, projectionFrameInverse_left,
      Pi.single_apply, Finset.sum_ite_eq']
  · rw [projectionPullback_comp]
    apply MvPolynomial.algHom_ext
    intro i
    simp [projectionPullback, projectionLinearForm, projectionFrameInverse_right,
      Pi.single_apply, Finset.sum_ite_eq']


/-- Both directions of a bounded integral frame change have uniformly
bounded projective matrix height. This uses the finite set of possible
forward matrices, so no estimate for determinants is required. -/
theorem exists_uniform_projectionFrame_height [AdmissibleAbsValues k] (B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ b : Module.Basis β k (α → k),
      (∀ i j, ∃ t : ℕ, t ≤ B ∧ b i j = (t : k)) →
      Height.logHeight (fun ij : β × α => b ij.1 ij.2) ≤ C ∧
      Height.logHeight (fun ij : α × β => projectionFrameInverse b ij.1 ij.2) ≤ C := by
  classical
  let S := {b : Module.Basis β k (α → k) //
    ∀ i j, ∃ t : ℕ, t ≤ B ∧ b i j = (t : k)}
  let f (b : S) (i : β) (j : α) : Fin (B+1) :=
    ⟨(b.property i j).choose, Nat.lt_succ_of_le (b.property i j).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro b c h
    apply Subtype.ext
    apply DFunLike.coe_injective
    funext i j
    have hh := congrArg (fun q : β → α → Fin (B+1) => (q i j).val) h
    exact (b.property i j).choose_spec.2.trans
      ((congrArg (fun t : ℕ => (t : k)) hh).trans (c.property i j).choose_spec.2.symm)
  letI : Finite S := Finite.of_injective f hf
  letI := Fintype.ofFinite S
  let h (b : S) :=
    Height.logHeight (fun ij : β × α => b.val ij.1 ij.2) +
      Height.logHeight (fun ij : α × β => projectionFrameInverse b.val ij.1 ij.2)
  have hh (b : S) : 0 ≤ h b := add_nonneg (Height.logHeight_nonneg _) (Height.logHeight_nonneg _)
  refine ⟨∑ b : S, h b, sum_nonneg (fun b _ => hh b),?_⟩
  intro b hb
  have hu := Finset.single_le_sum (f := h) (fun b _ => hh b) (Finset.mem_univ ⟨b,hb⟩)
  exact ⟨(le_add_of_nonneg_right (Height.logHeight_nonneg _)).trans hu,
    (le_add_of_nonneg_left (Height.logHeight_nonneg _)).trans hu⟩


/-- The arithmetic cost of converting bounded-degree equations in either
direction is a uniform additive constant. -/
theorem exists_uniform_projectionFrame_equation_height
    [AdmissibleAbsValues k] [Nonempty α] [Nonempty β] (B D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ b : Module.Basis β k (α → k),
      (∀ i j, ∃ t : ℕ, t ≤ B ∧ b i j = (t : k)) →
      (∀ {T : MvPolynomial β k} {d : ℕ}, T.IsHomogeneous d → d ≤ D →
        (projectionPullback b T).logHeight ≤ T.logHeight + C) ∧
      (∀ {T : MvPolynomial α k} {d : ℕ}, T.IsHomogeneous d → d ≤ D →
        (projectionPullback (projectionFrameInverse b) T).logHeight ≤ T.logHeight + C) := by
  obtain ⟨C,hC,h⟩ := exists_uniform_projectionFrame_height (k := k) (α := α) (β := β) B
  let Wα := totalWeight k * ((Fintype.card β : ℝ) * Real.log 2 + Real.log (Fintype.card α))
  let Wβ := totalWeight k * ((Fintype.card α : ℝ) * Real.log 2 + Real.log (Fintype.card β))
  have hα : 0 ≤ Wα := by
    dsimp [Wα]
    exact mul_nonneg (by positivity) (add_nonneg (by positivity)
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)))
  have hβ : 0 ≤ Wβ := by
    dsimp [Wβ]
    exact mul_nonneg (by positivity) (add_nonneg (by positivity)
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)))
  refine ⟨D * (C + Wα + Wβ), by positivity, ?_⟩
  intro b hb
  obtain ⟨hbc,hic⟩ := h b hb
  have hb₀ : (fun ij : β × α => b ij.1 ij.2) ≠ 0 := by
    intro hz
    let i : β := Classical.arbitrary β
    exact b.ne_zero i (funext fun j => congrFun hz (i,j))
  have hi₀ : (fun ij : α × β => projectionFrameInverse b ij.1 ij.2) ≠ 0 := by
    intro hz
    let i : α := Classical.arbitrary α
    have hi := projectionFrameInverse_left b i i
    have he (j : β) : projectionFrameInverse b i j = 0 := congrFun hz (i,j)
    simp [he] at hi
  constructor
  · intro T d hT hd
    by_cases hz : T = 0
    · simp [hz,show (0:ℝ) ≤ D*(C+Wα+Wβ) by positivity]
    refine (logHeight_projectionPullback_le_degree b hb₀ hz hT).trans ?_
    have hdc : (d : ℝ) ≤ D := by exact_mod_cast hd
    change T.logHeight + d * (_ + Wα) ≤ T.logHeight + D * (C + Wα + Wβ)
    apply add_le_add_right
    exact mul_le_mul hdc (by linarith) (by positivity) (by positivity)
  · intro T d hT hd
    by_cases hz : T = 0
    · simp [hz,show (0:ℝ) ≤ D*(C+Wα+Wβ) by positivity]
    refine (logHeight_projectionPullback_le_degree (projectionFrameInverse b) hi₀ hz hT).trans ?_
    have hdc : (d : ℝ) ≤ D := by exact_mod_cast hd
    change T.logHeight + d * (_ + Wβ) ≤ T.logHeight + D * (C + Wα + Wβ)
    apply add_le_add_right
    exact mul_le_mul hdc (by linarith) (by positivity) (by positivity)

end Field

#print axioms projectionPullback_inverse
#print axioms exists_uniform_projectionFrame_height
#print axioms exists_uniform_projectionFrame_equation_height

end GonalityDensity
