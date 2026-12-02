import DensityMordellLangBlockContractionHeight
import DensityMordellLangCommonIndexPrime

/-! # Block product of the multiplicity weights -/

namespace GonalityDensity

open Filter
open scoped ENNReal Nat

/-- The variables in the first `n` coordinate blocks. -/
def coordinateBlockPrefix {σ : Type*} {m : ℕ} (b : σ → Fin m) (n : ℕ) : Set σ :=
  {i | (b i : ℕ) < n}

/-- The number in one fibre is the difference of cumulative counts. -/
private theorem natCard_fiber_eq_sub_prefix {τ : Type*} [Finite τ] {m : ℕ}
    (b : τ → Fin m) (j : Fin m) :
    Nat.card {i // b i = j} =
      Nat.card {i // (b i : ℕ) < (j : ℕ) + 1} - Nat.card {i // (b i : ℕ) < (j : ℕ)} := by
  classical
  let C := {i : τ // (b i : ℕ) < (j : ℕ) + 1}
  let π (i : C) : Prop := (b i.1 : ℕ) < (j : ℕ)
  let e := Equiv.sumCompl π
  let eLeft : {i : C // π i} ≃ {i // (b i : ℕ) < (j : ℕ)} :=
    { toFun := fun i ↦ ⟨i.1.1, i.2⟩
      invFun := fun i ↦ ⟨⟨i.1, by have := i.2; omega⟩, i.2⟩
      left_inv := fun i ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun i ↦ Subtype.ext rfl }
  let eRight : {i : C // ¬ π i} ≃ {i // b i = j} :=
    { toFun := fun i ↦ ⟨i.1.1, Fin.ext (by
        have hi := i.1.2
        have hi' : ¬ (b i.1.1 : ℕ) < (j : ℕ) := i.2
        omega)⟩
      invFun := fun i ↦ ⟨⟨i.1, by rw [i.2]; omega⟩, by
        change ¬ (b i.1 : ℕ) < (j : ℕ)
        rw [i.2]; exact Nat.lt_irrefl _⟩
      left_inv := fun i ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun i ↦ Subtype.ext rfl }
  have h := Nat.card_congr (e.symm.trans (Equiv.sumCongr eLeft eRight))
  rw [Nat.card_sum] at h
  change Nat.card C = _ at h
  change _ = Nat.card C - _
  omega

/-- The weighted product on the complementary coordinates is the product of
the block weights raised to successive increases in contraction height. -/
theorem prod_transverse_blockWeights_eq_contractionHeight
    {k σ : Type*} [Field k] [Finite σ] {m : ℕ}
    (p : Ideal (MvPolynomial σ k)) [p.IsPrime] (B : Set σ)
    (b : σ → Fin m) (w : Fin m → ℕ)
    (hInd : AlgebraicIndepOn k (residueCoordinates p) B)
    (hFlag : ∀ n ≤ m, ∀ i ∈ coordinateBlockPrefix b n, IsAlgebraic
      (Algebra.adjoin k (residueCoordinates p '' (B ∩ coordinateBlockPrefix b n)))
      (residueCoordinates p i))
    [Fintype (Bᶜ : Set σ)] :
    (∏ i : (Bᶜ : Set σ), (w (b i) : ℝ)) =
      ∏ j : Fin m, (w j : ℝ) ^
        ((coordinateContraction p (coordinateBlockPrefix b ((j : ℕ) + 1))).height.toNat -
          (coordinateContraction p (coordinateBlockPrefix b (j : ℕ))).height.toNat) := by
  classical
  let g (i : (Bᶜ : Set σ)) := b i
  have hpre (n : ℕ) (hn : n ≤ m) :
      (coordinateContraction p (coordinateBlockPrefix b n)).height.toNat =
        Nat.card {i : (Bᶜ : Set σ) // (g i : ℕ) < n} := by
    rw [height_coordinateContraction_eq_natCard p B (coordinateBlockPrefix b n) hInd (hFlag n hn),
      ENat.toNat_natCast]
    exact Nat.card_congr
      { toFun := fun i ↦ ⟨⟨i.1.1, i.2⟩, i.1.2⟩
        invFun := fun i ↦ ⟨⟨i.1.1, i.2⟩, i.1.2⟩
        left_inv := fun i ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun i ↦ Subtype.ext (Subtype.ext rfl) }
  have hProd := Fintype.prod_fiberwise' g (fun j ↦ (w j : ℝ))
  rw [← hProd]
  apply Finset.prod_congr rfl
  intro j _
  rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    natCard_fiber_eq_sub_prefix g j, hpre ((j : ℕ) + 1) j.isLt,
    hpre (j : ℕ) j.isLt.le]

end GonalityDensity

#print axioms GonalityDensity.prod_transverse_blockWeights_eq_contractionHeight
