import DensityMordellLangProjectionHomogeneousComponents
import DensityMordellLangHomogeneousSeparatorPencil

namespace GonalityDensity

open MvPolynomial Finset

attribute [local instance] MvPolynomial.gradedAlgebra

/-- An inhomogeneous separator obtained by linear substitution can be made
homogeneous in the target variables before pullback. This keeps the original
linear frame and makes the homogeneous pullback height bound applicable. -/
theorem exists_homogeneous_separator_before_pullback
    {k σ ι J : Type*} [Field k] [CharZero k] [Fintype σ] [Fintype J]
    (M : ι → σ → k) (P : MvPolynomial ι k) (D : ℕ) (hD : P.totalDegree ≤ D)
    (j : ι) (p : Ideal (MvPolynomial σ k))
    (hp : p.IsHomogeneous (homogeneousSubmodule σ k))
    (hPp : projectionPullback M P ∈ p)
    (q : J → Ideal (MvPolynomial σ k)) [∀ t, (q t).IsPrime]
    (hPq : ∀ t, projectionPullback M P ∉ q t)
    (hLq : ∀ t, projectionLinearForm M j ∉ q t) :
    ∃ c : Fin (D+1) → ℕ, (∑ i, c i) ≤ Fintype.card J ∧
      let F := ∑ i : Fin (D+1), (c i : k) • ((X j)^(D-i.val) * homogeneousComponent i.val P)
      F.IsHomogeneous D ∧ projectionPullback M F ∈ p ∧ ∀ t, projectionPullback M F ∉ q t := by
  classical
  let T := projectionPullback M P
  let L := projectionLinearForm M j
  have hL (i : ι) : (projectionLinearForm M i).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro a _
    exact (isHomogeneous_X k a).C_mul _
  have hT : T.totalDegree ≤ D := by
    change (MvPolynomial.aeval (projectionLinearForm M) P).totalDegree ≤ D
    refine (totalDegree_aeval_le (D := 1) P (fun i _ ↦ ?_)).trans (by simpa using hD)
    by_cases hz : projectionLinearForm M i = 0
    · simp [hz]
    · exact ((hL i).totalDegree hz).le
  obtain ⟨c,hc,_,hF,hQ⟩ :=
    exists_homogeneous_separator_pencil T L D hT (hL j) p hp hPp q hPq hLq
  refine ⟨c,hc,?_⟩
  let F := ∑ i : Fin (D+1), (c i : k) • ((X j)^(D-i.val) * homogeneousComponent i.val P)
  have he : projectionPullback M F =
      ∑ i : Fin (D+1), (c i : k) • (L^(D-i.val) * homogeneousComponent i.val T) := by
    dsimp only [F]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul, map_mul, map_pow, projectionPullback_homogeneousComponent,T]
    rw [show projectionPullback M (X j) = L from MvPolynomial.aeval_X (R := k) (projectionLinearForm M) j]
  refine ⟨IsHomogeneous.sum _ _ _ (fun i _ ↦ ?_),he.symm ▸ hF,fun t ↦ he.symm ▸ hQ t⟩
  rw [smul_eq_C_mul]
  have hi := ((isHomogeneous_X k j).pow (D-i.val)).mul (homogeneousComponent_isHomogeneous i.val P)
  simpa only [one_mul, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)] using hi.C_mul (c i : k)

end GonalityDensity

#print axioms GonalityDensity.exists_homogeneous_separator_before_pullback
