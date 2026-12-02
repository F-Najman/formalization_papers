import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Degree
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.Tactic

/-!
# Sporadic lifts along finite maps of curves

This file proves the point-degree and finiteness implications of Proposition 5.1 and its
level-37 application in Filip Najman, *Lower bounds for the gonality and the minimum
density degree of modular curves*, <https://hexagonmath.org/2611.01082v1>.
The modular degree formula and the density estimate of Theorem 1.3(a) are inputs.

Check with `lake env lean /path/to/SporadicLifts.lean` in a built Tau Ceti checkout
at commit 0f7badd622bda95ada899548faae284fd15f0cde (Lean 4.37.0-rc1).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators

namespace SporadicLifts

universe u

variable {X Y : Scheme.{u}}

/-- A point contributes at least its residue degree to the rank of the finite flat fiber. -/
theorem residueDegree_le_fiberRank (f : X ⟶ Y) [IsFinite f] [Flat f] (x : X) :
    f.residueDegree x ≤ f.finrank (f x) := by
  let p := f.fiberToSpecResidueField (f x)
  let z := f.asFiber x
  let s := IsLocalRing.closedPoint (Y.residueField (f x))
  have hdeg : p.residueDegree z = f.residueDegree x := by
    have h := (f.fiberι (f x)).residueDegree_comp f z
    rw [f.fiber_fac, Scheme.Hom.residueDegree_comp] at h
    simpa [p, z] using h
  have hRank : p.finrank s = f.finrank (f x) :=
    (Scheme.Hom.finrank_pullback_snd f (Y.fromSpecResidueField (f x)) s).trans
      (congrArg f.finrank (Y.fromSpecResidueField_apply (f x) s))
  have hp : IsFinite (f.fiberToSpecResidueField (f x)) :=
    inferInstanceAs (IsFinite (pullback.snd f (Y.fromSpecResidueField (f x))))
  let weight (y : f.fiber (f x)) :=
    p.residueDegree y * (Module.length ((f.fiber (f x)).presheaf.stalk y)
      ((f.fiber (f x)).presheaf.stalk y)).toNat
  have hsum : p.finrank s = ∑ᶠ y, weight y :=
    @Scheme.Hom.finrank_eq_finsum_residueDegree_mul_length _ _ _
      (f.fiberToSpecResidueField (f x)) hp s
  have : IsLocallyArtinian (f.fiber (f x)) :=
    IsLocallyArtinian.of_locallyQuasiFinite (f.fiberToSpecResidueField (f x))
  have : IsArtinianRing ((f.fiber (f x)).presheaf.stalk z) := by
    obtain ⟨U, hU, hz, -⟩ := exists_isAffineOpen_mem_and_subset (X := f.fiber (f x))
      (TopologicalSpace.Opens.mem_top z)
    let := (f.fiber (f x)).presheaf.algebra_section_stalk ⟨z, hz⟩
    have := hU.isLocalization_stalk ⟨z, hz⟩
    have : IsArtinianRing Γ(f.fiber (f x), U) :=
      IsLocallyArtinian.isArtinianRing_presheaf_obj ⟨U, hU⟩
    exact IsArtinianRing.localization_artinian (hU.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl _
  have hpositive : 0 < (Module.length ((f.fiber (f x)).presheaf.stalk z)
      ((f.fiber (f x)).presheaf.stalk z)).toNat :=
    ENat.toNat_pos Module.length_pos.ne' Module.length_ne_top
  let := Fintype.ofFinite (f.fiber (f x))
  rw [← hdeg, ← hRank, hsum, finsum_eq_sum_of_fintype]
  exact le_trans (Nat.le_mul_of_pos_right _ hpositive)
    (Finset.single_le_sum (f := weight) (fun y _ ↦ Nat.zero_le (weight y)) (Finset.mem_univ z))

/-- A point lying above a point of degree `d` has degree at most the degree of the
map times `d`. -/
theorem lift_degree_le {k : Type u} [Field k] (g : Y ⟶ Spec (.of k))
    (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsFinite f] [Flat f] [IsDominant f]
    (x : X) :
    (f ≫ g).residueDegree x ≤
      Module.finrank f.functionFieldMap.hom.fieldRange X.functionField * g.residueDegree (f x) := by
  rw [Scheme.Hom.residueDegree_comp, mul_comm (g.residueDegree (f x))]
  exact Nat.mul_le_mul_right _ ((residueDegree_le_fiberRank f x).trans_eq
    (f.finrank_eq_finrank_fieldRange_functionFieldMap (f x)))

/-- The closed points of degree exactly `d`. -/
def pointsOfDegree {k : Type u} [Field k] (g : X ⟶ Spec (.of k)) (d : ℕ) : Set X :=
  {x | IsClosed ({x} : Set X) ∧ g.residueDegree x = d}

/-- A point is sporadic if the closed points of degree at most its own degree form a finite set. -/
def IsSporadic {k : Type u} [Field k] (g : X ⟶ Spec (.of k)) (x : X) : Prop :=
  IsClosed ({x} : Set X) ∧
    Set.Finite {y | IsClosed ({y} : Set X) ∧ g.residueDegree y ≤ g.residueDegree x}

/-- A lower bound `a/c` for the minimum density degree, expressed by finiteness for
each degree strictly below the bound. -/
def DensityBound {k : Type u} [Field k] (g : X ⟶ Spec (.of k)) (a c : ℕ) : Prop :=
  ∀ d, c * d < a → (pointsOfDegree g d).Finite

theorem isSporadic_of_densityBound {k : Type u} [Field k] (g : X ⟶ Spec (.of k))
    {a c : ℕ} (h : DensityBound g a c) {x : X} (hClosed : IsClosed ({x} : Set X))
    (hx : c * g.residueDegree x < a) :
    IsSporadic g x := by
  classical
  let n := g.residueDegree x
  have hfin : (⋃ d ∈ (↑(Finset.range (n + 1)) : Set ℕ), pointsOfDegree g d).Finite := by
    refine (Finset.range (n + 1)).finite_toSet.biUnion fun d hd ↦ h d ?_
    have hd' : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    exact (Nat.mul_le_mul_left c hd').trans_lt hx
  refine ⟨hClosed, hfin.subset fun y hy ↦ ?_⟩
  exact Set.mem_iUnion.mpr ⟨g.residueDegree y, Set.mem_iUnion.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hy.2), hy.1, rfl⟩⟩

/-- The sporadic-lift criterion of Proposition 5.1 given the degree of the map and the
density lower bound of Theorem 1.3(a). The indices `dSource` and `dTarget` are the
paper's `D_N` and `D_M`. -/
theorem proposition5_1 {k : Type u} [Field k] (g : Y ⟶ Spec (.of k))
    (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsFinite f] [Flat f] [IsDominant f]
    {ell dSource dTarget : ℕ} (hSource : 0 < dSource)
    (hDegree : Module.finrank f.functionFieldMap.hom.fieldRange X.functionField * dTarget =
      dSource)
    (hDensity : DensityBound (f ≫ g) ((ell - 1) * dSource) (12 * (ell + 1)^2))
    {x : X} (hClosed : IsClosed ({x} : Set X))
    (hx : (12 * (ell + 1)^2) * g.residueDegree (f x) < (ell - 1) * dTarget) :
    IsSporadic (f ≫ g) x := by
  let m := Module.finrank f.functionFieldMap.hom.fieldRange X.functionField
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h ↦ by simp [m, h] at hDegree; omega)
  apply isSporadic_of_densityBound _ hDensity hClosed
  calc
    _ ≤ (12 * (ell + 1)^2) * (m * g.residueDegree (f x)) :=
      Nat.mul_le_mul_left _ (lift_degree_le g f x)
    _ = m * ((12 * (ell + 1)^2) * g.residueDegree (f x)) := by ac_rfl
    _ < m * ((ell - 1) * dTarget) := Nat.mul_lt_mul_of_pos_left hx hm
    _ = (ell - 1) * dSource := by rw [← hDegree]; ac_rfl

/-- The level-37 arithmetic check used in Theorem 1.4. -/
theorem level37_degree_six (ell : ℕ) (h : ell ∈ ({2, 3, 5} : Finset ℕ)) :
    (12 * (ell + 1)^2) * 6 < (ell - 1) * 684 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> decide

/-- If the level is not divisible by 30, one of the three primes used in Theorem 1.4 is
prime to the level. -/
theorem exists_auxiliary_prime (N : ℕ) (hN : ¬ 30 ∣ N) :
    ∃ ell ∈ ({2, 3, 5} : Finset ℕ), ¬ ell ∣ N := by
  by_contra! h
  have h6 : 6 ∣ N := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
    (h 2 (by decide)) (h 3 (by decide))
  exact hN ((show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd h6 (h 5 (by decide)))

/-- The sporadic-lift part of Theorem 1.4, given the modular degree formula and density bounds. -/
theorem level37_sporadic_lift {k : Type u} [Field k] (g : Y ⟶ Spec (.of k))
    (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsFinite f] [Flat f] [IsDominant f]
    {N dSource : ℕ} (hN : ¬ 30 ∣ N) (hSource : 0 < dSource)
    (hDegree : Module.finrank f.functionFieldMap.hom.fieldRange X.functionField * 684 = dSource)
    (hDensity : ∀ ell ∈ ({2, 3, 5} : Finset ℕ), ¬ ell ∣ N →
      DensityBound (f ≫ g) ((ell - 1) * dSource) (12 * (ell + 1)^2))
    {x : X} (hClosed : IsClosed ({x} : Set X)) (hx : g.residueDegree (f x) = 6) :
    IsSporadic (f ≫ g) x := by
  obtain ⟨ell, hell, hndvd⟩ := exists_auxiliary_prime N hN
  apply proposition5_1 g f hSource hDegree (hDensity ell hell hndvd) hClosed
  rw [hx]
  exact level37_degree_six ell hell

#print axioms residueDegree_le_fiberRank
#print axioms proposition5_1
#print axioms level37_sporadic_lift

end SporadicLifts
