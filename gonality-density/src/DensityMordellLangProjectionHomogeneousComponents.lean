import DensityMordellLangFiniteLinearProjectionCut
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace GonalityDensity

open MvPolynomial Finset

/-- Linear substitution commutes with the decomposition by total degree. -/
theorem projectionPullback_homogeneousComponent
    {k σ ι : Type*} [Field k] [Fintype σ]
    (M : ι → σ → k) (p : MvPolynomial ι k) (d : ℕ) :
    projectionPullback M (homogeneousComponent d p) =
      homogeneousComponent d (projectionPullback M p) := by
  classical
  conv_rhs => rw [← sum_homogeneousComponent (φ := p)]
  rw [map_sum, map_sum]
  have h (i : ℕ) :
    homogeneousComponent d (projectionPullback M (homogeneousComponent i p)) =
      if d = i then projectionPullback M (homogeneousComponent i p) else 0 :=
    homogeneousComponent_of_mem
      (projectionPullback_homogeneous M (homogeneousComponent_isHomogeneous i p))
  simp_rw [h]
  by_cases hd : d ∈ range (p.totalDegree+1)
  · symm
    rw [Finset.sum_eq_single_of_mem d hd (fun i _ hi ↦ if_neg hi.symm), if_pos rfl]
  · have hlt : p.totalDegree < d := by
      simpa only [mem_range, not_lt, Nat.succ_le_iff] using hd
    rw [homogeneousComponent_eq_zero d p hlt, map_zero]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    exact ite_eq_right (show d ≠ i from fun h ↦ hd (h.symm ▸ hi))

end GonalityDensity

#print axioms GonalityDensity.projectionPullback_homogeneousComponent
