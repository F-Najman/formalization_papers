import DensityMordellLangPolynomialColumnTests

/-! # Siegel's lemma on a basis selected from the actual section columns -/

namespace GonalityDensity

open Matrix Finset Module Height TauCeti NumberField

universe u

variable {k α γ : Type u} [Field k] [NumberField k] [Fintype α] [Fintype γ]
variable {V : Type*} [AddCommGroup V] [Module k V]

/-- Selecting columns which form a basis removes all linear relations
among polynomial representatives before applying Siegel's lemma. The
number of coefficient variables becomes the dimension of the represented
space. Any integral combination produced is in the original columns. -/
theorem exists_small_section_in_spanning_columns
    (v : α → V) (hv : Submodule.span k (Set.range v) = ⊤)
    (test : V →ₗ[k] (γ → k)) (hr : 0 < finrank k (LinearMap.ker test))
    (H : ℝ) (hH : ∀ i, logHeight (fun t ↦ test (v t) i) ≤ H) :
    ∃ (κ : Type u) (_ : Fintype κ) (a : κ ↪ α) (z : κ → 𝓞 k),
      Nat.card κ = finrank k V ∧ LinearIndependent k (v ∘ a) ∧
        (∑ t, (z t : k) • v (a t)) ∈ LinearMap.ker test ∧
        (∑ t, (z t : k) • v (a t)) ≠ 0 ∧
        (finrank k (LinearMap.ker test) : ℝ) * logHeight (fun t ↦ (z t : k)) ≤
          finrank k (LinearMap.ker test) * siegelNumberFieldTerm k +
            (finrank k V - finrank k (LinearMap.ker test) : ℕ) *
              ((finrank ℚ k : ℝ)/2*Real.log (finrank k V) + H) := by
  classical
  obtain ⟨κ,a,ha,hspan,hli⟩ := exists_linearIndependent' k v
  let : Fintype κ := Fintype.ofInjective a ha
  let : LinearOrder κ := LinearOrder.lift' (Fintype.equivFin κ) (Fintype.equivFin κ).injective
  let b : Basis κ k V := Basis.mk hli ((hspan.trans hv).ge)
  let e := b.equivFun.symm
  have he (c : κ → k) : e c = ∑ t, c t • v (a t) := by simp [e,Basis.equivFun_symm_apply,b]
  let A : Matrix γ κ k := fun i t ↦ test (v (a t)) i
  have hea (c : κ → k) : A *ᵥ c = test (e c) := by
    funext i
    rw [he,map_sum]
    simp [A,Matrix.mulVec,dotProduct,mul_comm,Finset.sum_apply]
  have hmap : (LinearMap.ker (Matrix.mulVecLin A)).map e.toLinearMap = LinearMap.ker test := by
    ext x
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact (hea c).symm.trans hc
    · intro hx
      obtain ⟨c,rfl⟩ := e.surjective x
      exact ⟨c,(hea c).trans hx,rfl⟩
  have hcard : Fintype.card κ = finrank k V := (finrank_eq_card_basis b).symm
  have hrank := A.finrank_ker_mulVecLin
  have hdim := (Submodule.equivMapOfInjective e.toLinearMap e.injective (LinearMap.ker (Matrix.mulVecLin A))).finrank_eq
  rw [hmap] at hdim
  have hRankLe : A.rank ≤ Fintype.card κ := Matrix.rank_le_card_width _
  have rankEq : A.rank = finrank k V - finrank k (LinearMap.ker test) := by
    rw [← hcard, ← hdim, hrank, Nat.sub_sub_self hRankLe]
  have hr' : 0 < finrank k ((LinearMap.ker (Matrix.mulVecLin A)).map e.toLinearMap) := by rwa [hmap]
  have hAr (i : γ) : arakelovLogHeight (A.row i) ≤
      (finrank ℚ k : ℝ)/2*Real.log (finrank k V) + H := by
    apply (arakelovLogHeight_le_mul_log_natCard_add_logHeight _).trans
    rw [Nat.card_eq_fintype_card,hcard]
    exact add_le_add_right ((logHeight_comp_le a (fun t ↦ test (v t) i)).trans (hH i)) _
  obtain ⟨z,hz,hne,hheight⟩ := exists_small_nonzero_section_of_row_height A e.toLinearMap hr' _ hAr
  rw [hmap,← hrank,hdim,rankEq] at hheight
  refine ⟨κ,inferInstance,⟨a,ha⟩,z,(Nat.card_eq_fintype_card.trans hcard),hli,?_,?_,hheight⟩
  · change (∑ t, (z t : k) • v (a t)) ∈ LinearMap.ker test
    rw [← he (fun i ↦ (z i : k))]
    exact (hea _).symm.trans hz
  · change (∑ t, (z t : k) • v (a t)) ≠ 0
    rw [← he (fun i ↦ (z i : k))]
    exact hne

end GonalityDensity

#print axioms GonalityDensity.exists_small_section_in_spanning_columns
