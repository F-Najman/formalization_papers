import SporadicLifts
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import Mathlib.Order.Lattice.Nat

/-! # The minimum density degree and sporadic closed points -/

open AlgebraicGeometry CategoryTheory SporadicLifts
namespace Paper63
noncomputable section
universe u

variable {k : Type u} [Field k] {C : Scheme.{u}} (f : C ⟶ Spec (.of k))

/-- The positive degrees occurring infinitely often among closed points. -/
def densityDegrees : Set ℕ := {d | 0 < d ∧ (pointsOfDegree f d).Infinite}

/-- The minimum density degree. The minimum is attained whenever the set is
nonempty, in particular on all curves over ℚ considered in the paper. -/
def minimumDensityDegree : ℕ := sInf (densityDegrees f)

theorem minimumDensityDegree_isLeast (h : (densityDegrees f).Nonempty) :
    IsLeast (densityDegrees f) (minimumDensityDegree f) :=
  ⟨Nat.sInf_mem h, fun _ hx ↦ Nat.sInf_le hx⟩

private theorem mem_densityDegrees [LocallyOfFiniteType f] {d : ℕ}
    (hd : (pointsOfDegree f d).Infinite) : d ∈ densityDegrees f := by
  obtain ⟨x, hx, hdeg⟩ := hd.nonempty
  exact ⟨hdeg ▸ Nat.pos_of_ne_zero (f.residueDegree_ne_zero_of_isClosed hx), hd⟩

/-- Conversion between the project's degreewise lower bounds and the numerical invariant. -/
theorem densityBound_iff_le_minimum [LocallyOfFiniteType f] (h : (densityDegrees f).Nonempty)
    (a c : ℕ) : DensityBound f a c ↔ a ≤ c * minimumDensityDegree f := by
  have hm := minimumDensityDegree_isLeast f h
  constructor
  · intro hb
    exact le_of_not_gt (fun hl ↦ hm.1.2 (hb _ hl))
  · intro hb d hd
    by_contra hi
    have hm' := hm.2 (mem_densityDegrees f hi)
    exact hd.not_ge (hb.trans (Nat.mul_le_mul_left c hm'))

/-- A closed point is sporadic precisely when its degree lies below the minimum. -/
theorem isSporadic_iff_degree_lt [LocallyOfFiniteType f] (h : (densityDegrees f).Nonempty)
    (x : C) (hx : IsClosed ({x} : Set C)) :
    IsSporadic f x ↔ f.residueDegree x < minimumDensityDegree f := by
  have hm := (minimumDensityDegree_isLeast f h).1.2
  constructor
  · intro hs
    by_contra! hle
    exact hm (hs.2.subset (fun y hy ↦ ⟨hy.1, hy.2.le.trans hle⟩))
  · intro hlt
    have hb := (densityBound_iff_le_minimum f h (minimumDensityDegree f) 1).2 (by simp)
    exact isSporadic_of_densityBound f hb hx (by simpa using hlt)

end
end Paper63

#print axioms Paper63.minimumDensityDegree_isLeast
#print axioms Paper63.densityBound_iff_le_minimum
#print axioms Paper63.isSporadic_iff_degree_lt
