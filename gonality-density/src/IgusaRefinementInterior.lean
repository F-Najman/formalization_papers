import IgusaRefinementInteriorFinite
import IgusaTameCuspRefinement
import Mathlib.RingTheory.RamificationInertia.Ramification

/-! # The unramified finite-j part of the tame level refinement -/
open AlgebraicGeometry CategoryTheory TauCeti
open IgusaGonality IgusaMarkedTower IgusaFullLevelUniversal
open IgusaAuxiliaryDescent IgusaAuxiliaryModuli IgusaModularDegree IgusaRefinementInterior
open scoped IntermediateField

namespace IgusaAllTame
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {N M p : ℕ} [NeZero N] [NeZero M]
    [Fact p.Prime] [CharP K p] (T : Mark K p M)
    (hNM : N ∣ M) (hN : (N : K) ≠ 0) (h3 : 3 ≤ N)

local notation "φ" => tamePullback T hNM hN h3
local notation "L" => AlgHom.fieldRange (tamePullback T hNM hN h3)
local notation "U" => reduceMark T hNM hN h3

private local instance finiteRelative : FiniteDimensional (L) T.base.functionField := by
  rw [tamePullback_fieldRange]
  let ρ := T.tameFieldAction (Theorem12.tameComponent_stable T)
  let A := (tameReduction p 0 hNM).ker.map ρ
  let : Finite A := Finite.of_surjective _ (ρ.subgroupMap_surjective _)
  exact inferInstanceAs (FiniteDimensional (FixedPoints.subfield A T.base.functionField) T.base.functionField)

private local instance integralRelative : Algebra.IsIntegral (L) T.base.functionField :=
  Algebra.IsIntegral.of_finite (L) T.base.functionField

private local instance separableRelative : Algebra.IsSeparable (L) T.base.functionField := by
  rw [tamePullback_fieldRange]
  let ρ := T.tameFieldAction (Theorem12.tameComponent_stable T)
  let A := (tameReduction p 0 hNM).ker.map ρ
  let : Finite A := Finite.of_surjective _ (ρ.subgroupMap_surjective _)
  have hg : IsGalois (FixedPoints.subfield A T.base.functionField) T.base.functionField := inferInstance
  exact hg.to_isSeparable

/-- At every place of finite j, the actual fine-level refinement has ramification
index one, since forgetting part of the marking is étale there. -/
theorem refinement_ramificationIdx_at_j_regular (P : Place K T.base.functionField)
    (hP : 0 ≤ P.ord (tameJ T)) : Place.ramificationIdx (L) P = 1 := by
  let A := Γ((U).base, ⊤)
  let B := Γ(T.base, ⊤)
  let F := T.base.functionField
  let q : T.base ⟶ (U).base := forgetMarkedBase T hNM hN h3
  let e := AlgEquiv.ofInjectiveField (φ)
  let : IsAffine (U).base := component_affine K N (U).tame (U).fine (U).point
  let : IsAffine T.base := component_affine K M T.tame T.fine T.point
  let : IsDedekindDomain A := affineRing_dedekind (U)
  let : IsDedekindDomain B := affineRing_dedekind T
  have : IsFinite q := (finiteEtale_forgetMarkedBase T hNM hN h3).1
  have : Etale q := (finiteEtale_forgetMarkedBase T hNM hN h3).2
  have : Surjective q := surjective_forgetMarkedBase T hNM hN h3
  let : Algebra A B := q.appTop.hom.toAlgebra
  have : Module.Finite A B := q.finite_appTop
  have : Algebra.FormallyUnramified A B := by
    exact (HasRingHomProperty.iff_of_isAffine (P := @FormallyUnramified)).mp
      (inferInstance : FormallyUnramified q)
  let : Algebra A (L) := (e.toRingHom.comp (algebraMap A (U).base.functionField)).toAlgebra
  let : Algebra A F := ((algebraMap (L) F).comp (algebraMap A (L))).toAlgebra
  have : IsScalarTower A (L) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq fun r => by
    have H := congrArg (fun m : A ⟶ F => m r) (q.germToFunctionField_functionFieldMap ⊤)
    exact H
  have : IsFractionRing A (U).base.functionField :=
    functionField_isFractionRing_of_isAffineOpen (U).base ⊤ (isAffineOpen_top (U).base)
  have : IsFractionRing A (L) :=
    IsFractionRing.of_algEquiv (K := (U).base.functionField)
      { __ := e.toRingEquiv, commutes' := fun _ => rfl }
  have : IsFractionRing B F :=
    functionField_isFractionRing_of_isAffineOpen T.base ⊤ (isAffineOpen_top T.base)
  have hB (r : B) : algebraMap B F r ∈ P.integers := affineRing_mem_integers T P hP r
  let Q := (P.center hB).asIdeal
  let : Q.IsPrime := (P.center hB).isPrime
  have : Algebra.IsUnramifiedAt A Q :=
    Algebra.FormallyUnramified.comp A B (Localization.AtPrime Q)
  rw [P.ramificationIdx_eq_ramificationIdx_center (R := A) K (L) hB]
  exact Ideal.ramificationIdx_eq_one Q A

/-- The different vanishes at every finite-j place of the actual fine-level
refinement. Thus the different divisor is supported on the cusps. -/
theorem refinement_differentExponent_at_j_regular (P : Place K T.base.functionField)
    (hP : 0 ≤ P.ord (tameJ T)) : Place.differentExponent K (L) P = 0 := by
  have he := refinement_ramificationIdx_at_j_regular T hNM hN h3 P hP
  have hbase : IsFunctionField K (L) := T.base_oneVariable.of_isAlgebraic_top
  have ht := (Place.isTame_iff_not_dvd_ramificationIdx K (L) P hbase p).mpr (by
    rw [he]
    exact (Fact.out : p.Prime).not_dvd_one)
  have h := (Place.ramificationIdx_eq_differentExponent_add_one_iff K (L) P).mpr ht
  omega

#print axioms refinement_ramificationIdx_at_j_regular
#print axioms refinement_differentExponent_at_j_regular

end
end IgusaAllTame
