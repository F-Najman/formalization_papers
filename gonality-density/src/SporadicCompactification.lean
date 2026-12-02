import SporadicLifts
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.Topology.JacobsonSpace
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Sporadic points and a finite boundary

Closed-point degrees and density bounds on an open subscheme agree with those
on a Jacobson ambient scheme when the boundary is finite. In particular, the
sporadicity assertion obtained on a noncuspidal modular open transfers to a
compactification once the open immersion and finiteness of its boundary are given.

This file accompanies Filip Najman's Theorem 1.5 in
<https://hexagonmath.org/2611.01082v1>. Check with `lake env lean` in Tau Ceti at
`0f7badd622bda95ada899548faae284fd15f0cde` after building `SporadicLifts.lean`.
-/

open AlgebraicGeometry CategoryTheory

namespace SporadicCompactification

universe u

variable {U X : Scheme.{u}} {k : Type u} [Field k]
variable (g : X ⟶ Spec (.of k)) (i : U ⟶ X) [IsOpenImmersion i]

/-- A point in an open subscheme has the same degree in the ambient scheme. -/
theorem residueDegree_comp_openImmersion (x : U) :
    (i ≫ g).residueDegree x = g.residueDegree (i x) := by
  rw [Scheme.Hom.residueDegree_comp, i.residueDegree_eq_one_of_surjectiveOnStalks x, mul_one]

variable [JacobsonSpace X]

/-- Closed points of an open subscheme of a Jacobson scheme are closed in the ambient scheme. -/
theorem isClosed_singleton_openImmersion_iff (x : U) :
    IsClosed ({i x} : Set X) ↔ IsClosed ({x} : Set U) := by
  change i x ∈ closedPoints X ↔ x ∈ closedPoints U
  exact Set.ext_iff.mp i.isOpenEmbedding.preimage_closedPoints x

/-- Finiteness of closed points satisfying a degree condition is preserved by removing a
finite boundary. -/
theorem finite_closedPoints_degree_iff (hBoundary : (Set.range i)ᶜ.Finite) (P : ℕ → Prop) :
    Set.Finite {y : X | IsClosed ({y} : Set X) ∧ P (g.residueDegree y)} ↔
      Set.Finite {x : U | IsClosed ({x} : Set U) ∧ P ((i ≫ g).residueDegree x)} := by
  let s : Set X := {y | IsClosed ({y} : Set X) ∧ P (g.residueDegree y)}
  have hpre : i ⁻¹' s = {x : U | IsClosed ({x} : Set U) ∧ P ((i ≫ g).residueDegree x)} := by
    ext x
    change (IsClosed ({i x} : Set X) ∧ P (g.residueDegree (i x))) ↔
      IsClosed ({x} : Set U) ∧ P ((i ≫ g).residueDegree x)
    rw [isClosed_singleton_openImmersion_iff i x, residueDegree_comp_openImmersion g i x]
  change s.Finite ↔ _
  rw [← hpre]
  constructor
  · intro hs
    exact hs.preimage i.isOpenEmbedding.injective.injOn
  · intro hu
    refine ((hu.image i).union hBoundary).subset fun y hy ↦ ?_
    by_cases hi : y ∈ Set.range i
    · obtain ⟨x, rfl⟩ := hi
      exact Or.inl ⟨x, hy, rfl⟩
    · exact Or.inr hi

/-- A lower bound on minimum density degree holds on the full scheme exactly when it holds on
the open with finite boundary. -/
theorem densityBound_openImmersion_iff (hBoundary : (Set.range i)ᶜ.Finite) (a c : ℕ) :
    SporadicLifts.DensityBound (i ≫ g) a c ↔ SporadicLifts.DensityBound g a c := by
  constructor <;> intro h d hd
  · exact (finite_closedPoints_degree_iff g i hBoundary (· = d)).mpr (h d hd)
  · exact (finite_closedPoints_degree_iff g i hBoundary (· = d)).mp (h d hd)

/-- An open point is sporadic there exactly when its image is sporadic in the full scheme. -/
theorem isSporadic_openImmersion_iff (hBoundary : (Set.range i)ᶜ.Finite) (x : U) :
    SporadicLifts.IsSporadic (i ≫ g) x ↔ SporadicLifts.IsSporadic g (i x) := by
  unfold SporadicLifts.IsSporadic
  rw [isClosed_singleton_openImmersion_iff i x, residueDegree_comp_openImmersion g i x]
  exact and_congr_right fun _ ↦
    (finite_closedPoints_degree_iff g i hBoundary (· ≤ g.residueDegree (i x))).symm

omit [JacobsonSpace X] in
/-- A finite-boundary compactification that is locally of finite type over a field preserves
sporadicity, with the Jacobson property supplied by the base field. -/
theorem isSporadic_compactification [LocallyOfFiniteType g]
    (hBoundary : (Set.range i)ᶜ.Finite) {x : U}
    (hx : SporadicLifts.IsSporadic (i ≫ g) x) : SporadicLifts.IsSporadic g (i x) := by
  let := LocallyOfFiniteType.jacobsonSpace g
  exact (isSporadic_openImmersion_iff g i hBoundary x).mp hx

omit [JacobsonSpace X] in
/-- A dense open in a Noetherian irreducible curve has finite boundary. -/
theorem finite_boundary_of_dense_open_curve [TopologicalSpace.NoetherianSpace X]
    [IrreducibleSpace X] [IsDominant i] (hDim : topologicalKrullDim X ≤ 1) :
    (Set.range i)ᶜ.Finite := by
  have hd : Dense (Set.range i) := i.denseRange
  obtain ⟨y, hy⟩ := hd.nonempty
  have hgen := (genericPoint_specializes y).mem_open i.isOpenEmbedding.isOpen_range hy
  exact TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem hDim
    i.isOpenEmbedding.isOpen_range.isClosed_compl (not_not_intro hgen)

omit [JacobsonSpace X] in
/-- A sporadic point remains sporadic on a Noetherian irreducible curve containing its open
moduli scheme as a dense open. -/
theorem isSporadic_curveCompactification [LocallyOfFiniteType g]
    [TopologicalSpace.NoetherianSpace X] [IrreducibleSpace X] [IsDominant i]
    (hDim : topologicalKrullDim X ≤ 1) {x : U}
    (hx : SporadicLifts.IsSporadic (i ≫ g) x) : SporadicLifts.IsSporadic g (i x) :=
  isSporadic_compactification g i (finite_boundary_of_dense_open_curve i hDim) hx

#print axioms residueDegree_comp_openImmersion
#print axioms densityBound_openImmersion_iff
#print axioms isSporadic_compactification
#print axioms isSporadic_curveCompactification

end SporadicCompactification
