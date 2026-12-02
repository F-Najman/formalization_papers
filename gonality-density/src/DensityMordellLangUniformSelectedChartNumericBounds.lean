import DensityMordellLangFullChartCenterHeight
import DensityMordellLangSelectOriginalProjectionChart
import DensityMordellLangUniformOriginalNumeratorFrameBudget
import DensityMordellLangActualChartFrameAlternative

/-! # Uniform losses for a fixed profile of selected projection charts -/

open Finset MvPolynomial Height

namespace GonalityDensity

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Bounded integer chart frames give one common bound on the loss from
the original projective height to the normalized chart center. -/
theorem exists_uniform_selected_chart_center_loss
    {k α σ : Type u} [Field k] [NumberField k] [Fintype α] [Nonempty α]
    [Fintype σ] [DecidableEq α] [DecidableEq σ] {n : ℕ} (L : ℕ) :
    ∃ U : ℝ, 0 ≤ U ∧
      ∀ (b : Module.Basis (Option (σ ⊕ Fin n)) k (α → k)),
        (∀ l j, ∃ t : ℕ, t ≤ L ∧ b l j = (t:k)) →
        (totalWeight k : ℝ)*Real.log (Nat.card α) +
          Height.logHeight (fun q : Option (σ ⊕ Fin n) × α => b q.1 q.2) ≤ U := by
  obtain ⟨B,hB,h⟩ :=
    exists_uniform_projectionFrame_height (k := k) (α := α) (β := Option (σ ⊕ Fin n)) L
  have hc : (1:ℝ) ≤ Nat.card α := by exact_mod_cast Nat.card_pos (α := α)
  refine ⟨(totalWeight k : ℝ)*Real.log (Nat.card α) + B,
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hc)) hB, ?_⟩
  intro b hb
  exact add_le_add_right ((h b hb).1) _

/-- The arithmetic constants for the actual chart-frame alternative can be
chosen for the full state profile before the cuts and rational points. -/
theorem exists_uniform_selected_chart_numeric_bounds
    {k : Type u} {κ : Type*} [Field k] [NumberField k] [Fintype κ]
    {α σ : κ → Type u} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] [∀ i, DecidableEq (α i)]
    [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
    (n L D S : κ → ℕ) (C : κ → ℝ) (hC : ∀ i, 0 ≤ C i) :
    ∃ U V J E C₀ : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ 0 ≤ J ∧ 0 ≤ E ∧ 0 ≤ C₀ ∧
      (∀ i, (totalWeight k : ℝ) *
        Real.log (etaleJetRadiusConstant (max (D i) 1) (max (S i) 2) (Fintype.card (Fin (n i)))) ≤ J) ∧
      (∀ i, ((2*(max (D i) 1+2) : ℕ) : ℝ) ≤ E) ∧
      (∀ i, C i ≤ C₀) ∧
      ∀ (b : ∀ i, Module.Basis (Option (σ i ⊕ Fin (n i))) k (α i → k)),
        (∀ i l j, ∃ t : ℕ, t ≤ L i ∧ b i l j = (t:k)) →
        ∀ i,
          (totalWeight k : ℝ)*Real.log (Nat.card (α i)) +
            Height.logHeight (fun q : Option (σ i ⊕ Fin (n i)) × α i => b i q.1 q.2) ≤ U ∧
          logHeightAff (fun a : α i × Option (σ i ⊕ Fin (n i)) =>
            projectionFrameInverse (b i) a.1 a.2) +
              totalWeight k * (Fintype.card (Σ i, α i) +
                Fintype.card (Σ i, σ i ⊕ Fin (n i)) + 1) * Real.log 2 ≤ V := by
  classical
  choose U hU hU' using fun i : κ =>
    exists_uniform_selected_chart_center_loss (k := k) (α := α i) (σ := σ i) (n := n i) (L i)
  obtain ⟨V,hV,hV'⟩ := exists_uniform_originalNumeratorFrameBudget (k := k) (α := α) (σ := σ) (n := n) L
  let J (i : κ) : ℝ := totalWeight k *
    Real.log (etaleJetRadiusConstant (max (D i) 1) (max (S i) 2) (Fintype.card (Fin (n i))))
  let E (i : κ) : ℝ := ((2*(max (D i) 1+2) : ℕ) : ℝ)
  have hJ (i : κ) : 0 ≤ J i := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
    (one_le_etaleJetRadiusConstant ..))
  have hE (i : κ) : 0 ≤ E i := Nat.cast_nonneg _
  refine ⟨∑ i,U i,V,∑ i,J i,∑ i,E i,∑ i,C i,Finset.sum_nonneg (fun i _ => hU i),hV,
    Finset.sum_nonneg (fun i _ => hJ i),Finset.sum_nonneg (fun i _ => hE i),
    Finset.sum_nonneg (fun i _ => hC i),?_,?_,?_,?_⟩
  · intro i
    exact Finset.single_le_sum (fun j _ => hJ j) (Finset.mem_univ i)
  · intro i
    exact Finset.single_le_sum (fun j _ => hE j) (Finset.mem_univ i)
  · intro i
    exact Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  · intro b hb i
    exact ⟨(hU' i (b i) (hb i)).trans
      (Finset.single_le_sum (fun j _ => hU j) (Finset.mem_univ i)), hV' b hb i⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The selected normalized coordinates cost the height of the actual
given representative once, plus its bounded frame loss. -/
theorem logHeightAff_selected_chart_center_le
    {k α σ : Type u} [Field k] [NumberField k] [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {n : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule α k))
    (M : Fin (n+1) → α → k) (i : Fin (n+1))
    (b : Module.Basis (Option (σ ⊕ Fin n)) k (α → k))
    (hzero : b none = M i) (hsucc : ∀ j : Fin n, b (some (Sum.inr j)) = M (i.succAbove j))
    (x : α → k) (hx : ∀ f ∈ I.toIdeal, eval x f = 0)
    (U : ℝ)
    (hU : (totalWeight k : ℝ)*Real.log (Nat.card α) +
      Height.logHeight (fun q : Option (σ ⊕ Fin n) × α => b q.1 q.2) ≤ U) :
    let χ := coneRationalEvaluation I.toIdeal x hx
    let H := I.quotientGrading
    let g := gradedPolynomialProjection I M
    let p := gradedPolynomialFrame I b
    let A := projectionSourceChart g i 1
    let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
    letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
    letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
    ∀ (hconst : ∀ c : k, χ (g (C c)) = c)
      (hu : IsUnit (χ (g (normalizedProjectionDenominator i 1)))),
    let y : σ → A := projectionChartComplementaryCoordinates (σ := σ) H g p i
    let φ := projectionChartPointAlgHom g i 1 one_ne_zero χ.toRingHom hconst hu
    logHeightAff (fun j : σ ⊕ Fin n => φ (fullEtaleChartCoordinate (k := k) (σ := Fin n) y j)) ≤
      Height.logHeight x + U := by
  intro χ H g p A ρ hconst hu y φ
  have hh := logHeightAff_actual_full_chart_center_le I M i b hzero hsucc χ hconst hu
  have he : (fun a : α => χ (Ideal.Quotient.mk I.toIdeal (X a))) = x :=
    funext (coneRationalEvaluation_X I.toIdeal x hx)
  rw [he] at hh
  exact hh.trans (by simpa only [add_assoc,add_comm,add_left_comm] using add_le_add_left hU (Height.logHeight x))

#print axioms exists_uniform_selected_chart_center_loss
#print axioms exists_uniform_selected_chart_numeric_bounds
#print axioms logHeightAff_selected_chart_center_le

end GonalityDensity
