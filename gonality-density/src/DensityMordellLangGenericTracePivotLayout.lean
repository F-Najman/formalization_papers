import DensityMordellLangFibrePivotSelection
import Mathlib.LinearAlgebra.Pi

namespace GonalityDensity

open Matrix

/-- A complete relation pivot can be placed in the first block of a
finite coordinate list, with its size bounded by that list. -/
theorem exists_complete_relation_pivot_layout {K B J : Type*}
    [Field K] [Fintype B] [Fintype J] (Z : Matrix B J K) :
    ∃ n : Fin (Fintype.card B + 1),
      ∃ (e : Fin n.val ⊕ Fin (Fintype.card B - n.val) ≃ B) (c : Fin n.val ↪ J),
        (Z.submatrix (fun i ↦ e (.inl i)) c).det ≠ 0 ∧
        (Z.submatrix id c).mulVecLin.range = Z.mulVecLin.range := by
  classical
  obtain ⟨r,c,hd,hrange⟩ := exists_complete_fibre_relation_pivot Z
  let R := Set.range r
  let er : Fin Z.rank ≃ R := Equiv.ofInjective r r.injective
  let e₀ : Fin Z.rank ⊕ (Rᶜ : Set B) ≃ B :=
    (Equiv.sumCongr er (Equiv.refl _)).trans (Equiv.Set.sumCompl R)
  have he₀ (i : Fin Z.rank) : e₀ (.inl i) = r i := rfl
  have hc : Z.rank + Fintype.card (Rᶜ : Set B) = Fintype.card B := by
    simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr e₀
  let n : Fin (Fintype.card B + 1) := ⟨Z.rank,by omega⟩
  let ec : Fin (Fintype.card B - Z.rank) ≃ (Rᶜ : Set B) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
  let e := (Equiv.sumCongr (Equiv.refl (Fin Z.rank)) ec).trans e₀
  refine ⟨n,e,c,?_,hrange⟩
  have hh (i : Fin Z.rank) : e (.inl i) = r i := he₀ i
  have hh' : (fun i ↦ e (.inl i)) = r := funext hh
  rw [hh']
  exact hd

/-- Reindexing the rows of an exact relation matrix preserves its exact
kernel description. -/
theorem reindexed_relation_range_eq_ker {K A B I J : Type*}
    [Field K] [AddCommGroup A] [Module K A] [Fintype J]
    (e : I ≃ B) (Z : Matrix B J K) (q : (B → K) →ₗ[K] A)
    (hker : q.ker = Z.mulVecLin.range) :
    (q.comp (LinearEquiv.piCongrLeft' K (fun _ : I ↦ K) e).toLinearMap).ker =
      (Z.submatrix e id).mulVecLin.range := by
  ext v
  constructor
  · intro hv
    have h : v ∘ e.symm ∈ Z.mulVecLin.range := by
      rw [← hker]
      exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hv)
    obtain ⟨u,hu⟩ := h
    refine ⟨u,?_⟩
    change (Z.submatrix e id) *ᵥ u = v
    have hh : (Z.submatrix e id) *ᵥ u = (Z *ᵥ u) ∘ e :=
      Matrix.submatrix_mulVec_equiv Z u e (Equiv.refl J)
    rw [hh]
    change (Z *ᵥ u) ∘ e = v
    change Z *ᵥ u = v ∘ e.symm at hu
    rw [hu]
    funext j
    simp
  · rintro ⟨u,rfl⟩
    have h : Z *ᵥ u ∈ q.ker := by
      rw [hker]
      exact ⟨u,rfl⟩
    change q (((Z.submatrix e id) *ᵥ u) ∘ e.symm) = 0
    have hh : (Z.submatrix e id) *ᵥ u = (Z *ᵥ u) ∘ e :=
      Matrix.submatrix_mulVec_equiv Z u e (Equiv.refl J)
    rw [hh]
    change q (((Z *ᵥ u) ∘ e) ∘ e.symm) = 0
    have he : (((Z *ᵥ u) ∘ e) ∘ e.symm) = Z *ᵥ u := by
      funext j
      simp
    rw [he]
    exact LinearMap.mem_ker.mp h

/-- Reindexing the spanning family conjugates the lifted matrices. -/
theorem reindexed_multiplication_intertwines {K A B I : Type*}
    [Field K] [AddCommGroup A] [Module K A] [Fintype B] [Fintype I]
    (e : I ≃ B) (q : (B → K) →ₗ[K] A)
    (M : Matrix B B K) (T : Module.End K A)
    (h : T.comp q = q.comp M.mulVecLin) :
    let q' := q.comp (LinearEquiv.piCongrLeft' K (fun _ : I ↦ K) e).toLinearMap
    T.comp q' = q'.comp (M.submatrix e e).mulVecLin := by
  intro q'
  apply LinearMap.ext
  intro v
  change T (q (v ∘ e.symm)) = q (((M.submatrix e e) *ᵥ v) ∘ e.symm)
  rw [Matrix.submatrix_mulVec_equiv M v e e]
  have hf : ((M *ᵥ (v ∘ e.symm)) ∘ e) ∘ e.symm = M *ᵥ (v ∘ e.symm) := by
    funext j
    simp
  rw [hf]
  exact LinearMap.congr_fun h (v ∘ e.symm)

end GonalityDensity

#print axioms GonalityDensity.exists_complete_relation_pivot_layout
#print axioms GonalityDensity.reindexed_relation_range_eq_ker
