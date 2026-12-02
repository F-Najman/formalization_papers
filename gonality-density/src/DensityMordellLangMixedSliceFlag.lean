import DensityMordellLangBlockWeightProduct
import DensityMordellLangMixedSliceForms

/-!
# Actual projection coordinates from a flag of blocks

The residue-coordinate matroid produces an independent projection
with the correct total dimension, compatible with every prefix
of the block order.
-/

namespace GonalityDensity

open MvPolynomial

/-- At the selected prime, independent projection coordinates can be
chosen for the full dimension and simultaneously for every block prefix. -/
theorem exists_mixedSlice_flagged_coordinates {k σ : Type*} [Field k] [Finite σ]
    (p : Ideal (MvPolynomial σ k)) [p.IsPrime] {m : ℕ} (b : σ → Fin m) :
    ∃ (d : ℕ) (pick : Fin d → σ),
      ringKrullDim (MvPolynomial σ k ⧸ p) = (d : WithBot ℕ∞) ∧
      Function.Injective pick ∧ AlgebraicIndependent k (residueCoordinates p ∘ pick) ∧
      ∀ n ≤ m, ∀ i ∈ coordinateBlockPrefix b n,
        IsAlgebraic (Algebra.adjoin k (residueCoordinates p ''
          (Set.range pick ∩ coordinateBlockPrefix b n))) (residueCoordinates p i) := by
  classical
  have hMono : Monotone (coordinateBlockPrefix b) :=
    fun _ _ h _ hi => lt_of_lt_of_le hi h
  have hAll : coordinateBlockPrefix b m = Set.univ := by
    ext i
    exact ⟨fun _ => Set.mem_univ _, fun _ => (b i).isLt⟩
  obtain ⟨S, hInd, hAlg, hFlag⟩ :=
    exists_residueCoordinates_of_flag p (coordinateBlockPrefix b) hMono m hAll
  let d := Nat.card S
  let e : S ≃ Fin d := Finite.equivFin S
  let pick : Fin d → σ := Subtype.val ∘ e.symm
  have hPick : Set.range pick = S := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).property
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp [pick]⟩
  have hDim : ringKrullDim (MvPolynomial σ k ⧸ p) = (d : WithBot ℕ∞) := by
    rw [p.ringKrullDim_quotient_eq_toNat_trdeg_residueField k]
    have h := congrArg Cardinal.toNat
      (isTranscendenceBasis_residueCoordinates p S hInd hAlg).lift_cardinalMk_eq_trdeg
    simpa only [Cardinal.toNat_lift, Nat.card, d] using congrArg (fun n : ℕ => (n : WithBot ℕ∞)) h.symm
  refine ⟨d, pick, hDim, Subtype.val_injective.comp e.symm.injective, ?_, ?_⟩
  · exact hInd.comp e.symm e.symm.injective
  · intro n hn i hi
    have h := congrArg (fun U : Set σ =>
      IsAlgebraic (Algebra.adjoin k (residueCoordinates p '' (U ∩ coordinateBlockPrefix b n)))
        (residueCoordinates p i)) hPick
    exact h.mpr (hFlag n hn i hi)

set_option linter.style.haveILetI false in
/-- The complementary block counts of the chosen projection give precisely
the contraction-height exponents in the weighted lower bound. -/
theorem exists_mixedSlice_weighted_coordinates {k σ : Type*} [Field k] [Finite σ]
    (p : Ideal (MvPolynomial σ k)) [p.IsPrime] {m : ℕ} (b : σ → Fin m) :
    ∃ (d : ℕ) (pick : Fin d → σ),
      ringKrullDim (MvPolynomial σ k ⧸ p) = (d : WithBot ℕ∞) ∧
      Function.Injective pick ∧ AlgebraicIndependent k (residueCoordinates p ∘ pick) ∧
      let S := Set.range pick
      letI : Fintype (Sᶜ : Set σ) := Fintype.ofFinite _
      ∀ w : Fin m → ℕ,
        (∏ i : (Sᶜ : Set σ), (w (b i) : ℝ)) =
          ∏ j : Fin m, (w j : ℝ) ^
            ((coordinateContraction p (coordinateBlockPrefix b ((j : ℕ) + 1))).height.toNat -
              (coordinateContraction p (coordinateBlockPrefix b (j : ℕ))).height.toNat) := by
  classical
  obtain ⟨d, pick, hDim, hInj, hInd, hFlag⟩ := exists_mixedSlice_flagged_coordinates p b
  let e : Fin d ≃ Set.range pick := Equiv.ofInjective pick hInj
  have hOn : AlgebraicIndepOn k (residueCoordinates p) (Set.range pick) := by
    change AlgebraicIndependent k (fun i : Set.range pick => residueCoordinates p i)
    convert hInd.comp e.symm e.symm.injective using 1
    funext i
    change residueCoordinates p i = residueCoordinates p (e (e.symm i) : Set.range pick)
    rw [e.apply_symm_apply]
  letI : Fintype ((Set.range pick)ᶜ : Set σ) := Fintype.ofFinite _
  exact ⟨d, pick, hDim, hInj, hInd,
    fun w => prod_transverse_blockWeights_eq_contractionHeight p (Set.range pick) b w hOn hFlag⟩

end GonalityDensity

#print axioms GonalityDensity.exists_mixedSlice_flagged_coordinates
#print axioms GonalityDensity.exists_mixedSlice_weighted_coordinates
