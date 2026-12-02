import DensityMordellLangScaledMultiplicationDeterminant
import DensityMordellLangWeightedAuxiliarySection

namespace GonalityDensity

open Matrix MvPolynomial Finset
open scoped Polynomial

private theorem degreeOf_zero_rename_succ {k : Type*} [CommRing k] {n : ℕ}
    (δ : MvPolynomial (Fin n) k) : (rename Fin.succ δ).degreeOf 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  intro d hd
  rw [support_rename_of_injective (Fin.succ_injective n)] at hd
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hd
  rw [Finsupp.mapDomain_of_notMem_range]
  simp

/-- Coordinate degree of an entry of a multiplication pencil. -/
theorem degreeOf_scaled_multiplication_pencil_entry_le
    {k I : Type*} [Field k] [Fintype I] [DecidableEq I] {n : ℕ}
    (δ : MvPolynomial (Fin n) k) (M : Matrix I I (MvPolynomial (Fin n) k))
    (D : Fin n → ℕ) (hδ : ∀ a, δ.degreeOf a ≤ D a)
    (hM : ∀ a i j, (M i j).degreeOf a ≤ D a) (i j : I) (a : Fin (n+1)) :
    (((diagonal (fun _ : I ↦ rename Fin.succ δ * X 0) -
      M.map (rename Fin.succ)) : Matrix I I (MvPolynomial (Fin (n+1)) k)) i j).degreeOf a ≤ Fin.cases 1 D a := by
  have hr (f : MvPolynomial (Fin n) k) (hf : ∀ a, f.degreeOf a ≤ D a) :
      (rename Fin.succ f).degreeOf a ≤ Fin.cases 1 D a := by
    cases a using Fin.cases with
    | zero => simp [degreeOf_zero_rename_succ]
    | succ a => simpa [degreeOf_rename_of_injective (Fin.succ_injective n)] using hf a
  refine (degreeOf_sub_le _ _ _).trans (max_le ?_ (hr (M i j) (fun a ↦ hM a i j)))
  by_cases hij : i = j
  · simp only [diagonal_apply, hij, ite_true]
    cases a using Fin.cases with
    | zero =>
      simpa [degreeOf_zero_rename_succ] using
        degreeOf_mul_le (0 : Fin (n+1)) (rename Fin.succ δ) (X 0)
    | succ a =>
      have ha : a.succ ≠ (0 : Fin (n+1)) := Fin.succ_ne_zero a
      apply (degreeOf_mul_le a.succ (rename Fin.succ δ) (X 0)).trans
      simpa [ha, degreeOf_X, degreeOf_rename_of_injective (Fin.succ_injective n)] using hδ a
  · simp [diagonal_apply,hij]

/-- Partial degrees of the actual finite-fibre multiplication eliminant
are bounded by the matrix size times the input entry degrees. -/
theorem scaled_multiplication_eliminant_degreeOf_le
    {k I : Type*} [Field k] [Fintype I] [DecidableEq I] {n : ℕ}
    (δ : MvPolynomial (Fin n) k) (M : Matrix I I (MvPolynomial (Fin n) k))
    (D : Fin n → ℕ) (hδ : ∀ a, δ.degreeOf a ≤ D a)
    (hM : ∀ a i j, (M i j).degreeOf a ≤ D a) :
    let P := (finSuccEquiv k n).symm (M.charpoly.comp (Polynomial.C δ * Polynomial.X))
    P.degreeOf 0 ≤ Fintype.card I ∧
      ∀ a : Fin n, P.degreeOf a.succ ≤ Fintype.card I * D a := by
  intro P
  change _ ∧ ∀ _, _
  unfold P
  rw [scaled_multiplication_eliminant_eq_det]
  have hentry := degreeOf_scaled_multiplication_pencil_entry_le δ M D hδ hM
  exact ⟨by simpa using degreeOf_det_le_card_mul_of_entries _ 0 1 (fun i j ↦ hentry i j 0),
    fun a ↦ degreeOf_det_le_card_mul_of_entries _ a.succ (D a) (fun i j ↦ hentry i j a.succ)⟩

/-- A common parameter degree cap gives a fixed support cap for every
entry in a multiplication pencil. -/
theorem support_card_scaled_multiplication_pencil_entry_le
    {k I : Type*} [Field k] [Fintype I] [DecidableEq I] {n : ℕ}
    (δ : MvPolynomial (Fin n) k) (M : Matrix I I (MvPolynomial (Fin n) k))
    (D : Fin n → ℕ) (hδ : ∀ a, δ.degreeOf a ≤ D a)
    (hM : ∀ a i j, (M i j).degreeOf a ≤ D a) (i j : I) :
    (((diagonal (fun _ : I ↦ rename Fin.succ δ * X 0) -
        M.map (rename Fin.succ)) : Matrix I I (MvPolynomial (Fin (n+1)) k)) i j).support.card ≤
      2 * ∏ a : Fin n, (D a + 1) := by
  let Z : Matrix I I (MvPolynomial (Fin (n+1)) k) :=
    diagonal (fun _ : I ↦ rename Fin.succ δ * X 0) - M.map (rename Fin.succ)
  have hsub : (Z i j).support ⊆ weightedAuxiliaryBox (Fin.cases 1 D) := by
    intro a ha
    apply (mem_weightedAuxiliaryBox _ _).mpr
    intro x
    exact (le_degreeOf_of_mem_support x ha).trans
      (degreeOf_scaled_multiplication_pencil_entry_le δ M D hδ hM i j x)
  exact (Finset.card_le_card hsub).trans_eq (by rw [card_weightedAuxiliaryBox, Fin.prod_univ_succ]; rfl)

end GonalityDensity

#print axioms GonalityDensity.scaled_multiplication_eliminant_degreeOf_le
