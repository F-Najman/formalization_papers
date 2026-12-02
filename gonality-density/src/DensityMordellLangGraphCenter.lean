import DensityMordellLangGraphFibreEliminant
import DensityMordellLangHomogeneousProjectionLayer

namespace GonalityDensity

open MvPolynomial

set_option maxHeartbeats 3000000

/-- Adding the graph equations for a linear normalization has the
same irrelevant-centre radical condition as imposing its linear forms
on the original cone. -/
theorem projectionGraphCut_center
    {k σ ι : Type*} [Field k] {r : ℕ}
    (F : ι → MvPolynomial σ k) (l : Fin r → MvPolynomial σ k) :
    Ideal.span (Set.range (fun j ↦ homogeneousProjectionCenterCut (projectionGraphCuts F l j))) =
      Ideal.span (Set.range F) ⊔ Ideal.span (Set.range l) := by
  have hRename (p : MvPolynomial σ k) :
      homogeneousProjectionCenterCut (rename (τ := σ ⊕ Fin r) Sum.inl p) = p := by
    unfold homogeneousProjectionCenterCut
    rw [show sumAlgEquiv k σ (Fin r) (rename Sum.inl p) = map C p from
      AlgHom.congr_fun (sumAlgEquiv_comp_rename_inl k σ (Fin r)) p]
    rw [MvPolynomial.map_map]
    simpa using MvPolynomial.map_id p
  have hGraph (i : ι ⊕ Fin r) :
      homogeneousProjectionCenterCut (projectionGraphCuts F l i) = i.elim F l := by
    cases i with
    | inl i => exact hRename (F i)
    | inr i =>
      simp only [projectionGraphCuts, Sum.elim_inr, homogeneousProjectionCenterCut, map_sub]
      have hzero : (MvPolynomial.map (MvPolynomial.constantCoeff (σ := Fin r) (R := k)))
          (sumAlgEquiv k σ (Fin r) (X (.inr i))) = (0 : MvPolynomial σ k) := by
        rw [sumAlgEquiv_X_inr, map_C, constantCoeff_X, map_zero]
      rw [hzero,sub_zero]
      exact hRename (l i)
  simp_rw [hGraph]
  have hRange : (Set.range fun j ↦ Sum.elim F l j) = Set.range F ∪ Set.range l := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      cases i with
      | inl i => exact Or.inl (Set.mem_range_self i)
      | inr i => exact Or.inr (Set.mem_range_self i)
    · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
      · exact ⟨Sum.inl i,rfl⟩
      · exact ⟨Sum.inr j,rfl⟩
  rw [hRange, Ideal.span_union]

/-- The actual graph cuts are homogeneous when the old cuts are and the
chosen normalization forms are linear. -/
theorem projectionGraphCuts_homogeneous
    {k σ ι : Type*} [Field k] {r : ℕ}
    (F : ι → MvPolynomial σ k) (l : Fin r → MvPolynomial σ k)
    (d : ι → ℕ) (hF : ∀ i, (F i).IsHomogeneous (d i)) (hl : ∀ j, (l j).IsHomogeneous 1) :
    ∀ j, (projectionGraphCuts F l j).IsHomogeneous (j.elim d (fun _ ↦ 1)) := by
  have hr {p : MvPolynomial σ k} {a : ℕ} (h : p.IsHomogeneous a) :
      (rename (τ := σ ⊕ Fin r) Sum.inl p).IsHomogeneous a := by
    exact h.rename_isHomogeneous
  intro j
  cases j with
  | inl i => exact hr (hF i)
  | inr i => exact (hr (hl i)).sub (isHomogeneous_X _ _)

end GonalityDensity

#print axioms GonalityDensity.projectionGraphCut_center
#print axioms GonalityDensity.projectionGraphCuts_homogeneous
