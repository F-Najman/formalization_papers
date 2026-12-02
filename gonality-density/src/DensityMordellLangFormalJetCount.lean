import DensityMordellLangGrowingSectionLocalBounds
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-! # Counting the terms in multivariate formal Leibniz expansions -/

open Finset MvPolynomial Finsupp
open Finset.HasAntidiagonal

namespace GonalityDensity

variable {α σ η : Type*} [Fintype σ]

/-- A multivariate Leibniz decomposition determines independently a
composition of each derivative coordinate among the factors. -/
theorem card_finsuppAntidiag_finsupp_le [DecidableEq α] [DecidableEq σ]
    (s : Finset α) (d : σ →₀ ℕ) :
    (finsuppAntidiag s d).card ≤ ∏ i : σ, s.card.multichoose (d i) := by
  classical
  let g (l : finsuppAntidiag s d) (i : σ) : α →₀ ℕ :=
    Finsupp.mapRange (fun q : σ →₀ ℕ => q i) rfl l.val
  have hg (l : finsuppAntidiag s d) (i : σ) : g l i ∈ finsuppAntidiag s (d i) := by
    obtain ⟨hl, hs⟩ := mem_finsuppAntidiag.mp l.property
    apply mem_finsuppAntidiag.mpr
    constructor
    · have h := congrArg (fun q : σ →₀ ℕ => q i) hl
      change (∑ j ∈ s, g l i j) = d i
      simpa only [Finset.sum_apply', g, Finsupp.mapRange_apply] using h
    · exact Finsupp.support_mapRange.trans hs
  let h (l : finsuppAntidiag s d) (i : σ) : finsuppAntidiag s (d i) := ⟨g l i, hg l i⟩
  have hinj : Function.Injective h := by
    intro l l' hll
    apply Subtype.ext
    ext j i
    exact DFunLike.congr_fun (congrArg Subtype.val (congrFun hll i)) j
  have H := Fintype.card_le_of_injective h hinj
  simpa only [Fintype.card_pi, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_multichoose] using H

/-- An arithmetic count of the possible terms in an order-`d`
coefficient of a monomial of a given degree. -/
theorem formalMonomialJetCount_le (m : η →₀ ℕ) (d : σ →₀ ℕ) :
    formalMonomialJetCount m d ≤ ∏ i : σ, m.degree.multichoose (d i) := by
  classical
  unfold formalMonomialJetCount
  have hcard : Fintype.card (FormalMonomialSlots m) = m.degree := by
    rw [Fintype.card_sigma, Finsupp.degree_apply]
    simp only [Fintype.card_fin]
    exact Finset.sum_attach m.support (fun j => m j)
  simpa only [Finset.card_univ, hcard] using
    card_finsuppAntidiag_finsupp_le (Finset.univ : Finset (FormalMonomialSlots m)) d

end GonalityDensity

#print axioms GonalityDensity.formalMonomialJetCount_le
