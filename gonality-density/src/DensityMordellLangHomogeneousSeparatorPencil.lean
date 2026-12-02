import DensityMordellLangBoundedCuttingEquations
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace GonalityDensity

open MvPolynomial Finset

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Homogenize all components of an affine separator to a common degree
with a linear form nonzero on the other components. A bounded integer
pencil retains exactly the prescribed component avoidance conditions. -/
theorem exists_homogeneous_separator_pencil
    {k σ J : Type*} [Field k] [CharZero k] [Fintype J]
    (T L : MvPolynomial σ k) (D : ℕ) (hD : T.totalDegree ≤ D)
    (hL : L.IsHomogeneous 1)
    (p : Ideal (MvPolynomial σ k)) (hp : p.IsHomogeneous (homogeneousSubmodule σ k))
    (hTp : T ∈ p) (q : J → Ideal (MvPolynomial σ k)) [∀ j, (q j).IsPrime]
    (hTq : ∀ j, T ∉ q j) (hLq : ∀ j, L ∉ q j) :
    ∃ c : Fin (D+1) → ℕ, (∑ i, c i) ≤ Fintype.card J ∧
      let F := ∑ i : Fin (D+1), (c i : k) • (L^(D-i.val) * homogeneousComponent i.val T)
      F.IsHomogeneous D ∧ F ∈ p ∧ ∀ j, F ∉ q j := by
  classical
  let v (i : Fin (D+1)) := L^(D-i.val) * homogeneousComponent i.val T
  have hvp (i : Fin (D+1)) : v i ∈ p :=
    p.mul_mem_left _ (homogeneousComponent_mem_of_mem hp hTp i.val)
  have hvh (i : Fin (D+1)) : (v i).IsHomogeneous D := by
    have hh := (hL.pow (D-i.val)).mul (homogeneousComponent_isHomogeneous i.val T)
    simpa [Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)] using hh
  have hvq (j : J) : ∃ i : Fin (D+1), v i ∉ q j := by
    by_contra! h
    apply hTq j
    rw [← sum_homogeneousComponent (φ := T)]
    apply Ideal.sum_mem
    intro i hi
    let j' : Fin (D+1) := ⟨i, (mem_range.mp hi).trans_le (Nat.succ_le_succ hD)⟩
    have hh : L^(D-i) * homogeneousComponent i T ∈ q j := h j'
    have hprime := (inferInstance : (q j).IsPrime)
    exact (hprime.mem_or_mem hh).resolve_left (fun hn ↦ hLq j (hprime.mem_of_pow_mem _ hn))
  let Q (j : J) := (q j).restrictScalars k
  have hAvoid (j : J) : ∃ c : Fin (D+1) → k, (0 : MvPolynomial σ k) + ∑ i, c i • v i ∉ Q j := by
    obtain ⟨i,hi⟩ := hvq j
    refine ⟨Pi.single i 1,?_⟩
    change (0 : MvPolynomial σ k) + ∑ j, (Pi.single i (1:k) : Fin (D+1) → k) j • v j ∉ q j
    simpa [Pi.single_apply,ite_smul] using hi
  obtain ⟨c,hc,hAvoid⟩ :=
    exists_small_affine_combination_avoiding_submodules (0 : MvPolynomial σ k) v Q hAvoid
  refine ⟨c,hc,IsHomogeneous.sum _ _ _ (fun i _ ↦ by
    rw [smul_eq_C_mul]
    exact (hvh i).C_mul _),?_,?_⟩
  · exact p.sum_mem (fun i _ ↦ (p.restrictScalars k).smul_mem _ (hvp i))
  · intro j
    have hh := hAvoid j
    change (0 : MvPolynomial σ k) + ∑ i, (c i : k) • v i ∉ q j at hh
    simpa only [zero_add] using hh

end GonalityDensity

#print axioms GonalityDensity.exists_homogeneous_separator_pencil
