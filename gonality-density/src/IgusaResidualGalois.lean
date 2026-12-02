import IgusaGeneratorWitness
import IgusaChartActionFaithful

/-! # The Galois groups and invariant fields of the integral primitive covers -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaChartAction IgusaOrdinaryScheme IgusaPrimitiveChart IgusaPrimitiveDivisor
open IgusaFunctionFieldQuotient IgusaOrdinaryCongruence

namespace IgusaResidualGalois
noncomputable section
universe u

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

local instance unitsFinite (n : ℕ) : NeZero (p^(n+1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
local instance (n : ℕ) : IsFinite (structureMap E p hS n) := (finite_flat E p hS n).1
local instance (n : ℕ) : Flat (structureMap E p hS n) := (finite_flat E p hS n).2
local instance (n : ℕ) : IsFinite (primitiveForget E p hS n) := (primitiveForget_finite_flat_degree E p hS n).1
local instance (n : ℕ) : Flat (primitiveForget E p hS n) := (primitiveForget_finite_flat_degree E p hS n).2.1
local instance (n : ℕ) [IsIntegral (primitiveIdeal E p hS n).subscheme]
    [Nonempty (generators E p hS n)] : IsSchemeTheoreticallyDominant (fromGeneratorOpen E p hS n) :=
  IgusaIntegralCover.generator_dense E p hS n

section Absolute
variable [IsIntegral S] (n : ℕ) [IsIntegral (primitiveIdeal E p hS n).subscheme]
    [Nonempty (generators E p hS n)]

omit [IsIntegral S] [IsIntegral (primitiveIdeal E p hS n).subscheme] [Nonempty (generators E p hS n)] in
private theorem degree_units (x : S) :
    (structureMap E p hS n).finrank x = Nat.card (ZMod (p^(n+1)))ˣ := by
  rw [IgusaPrimitiveDivisor.finrank, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- Every automorphism of the primitive function field over the tame base is a unique unit. -/
def absoluteGroup : (ZMod (p^(n+1)))ˣ ≃*
    ((primitiveIdeal E p hS n).subscheme.functionField ≃ₐ[baseField (structureMap E p hS n)]
      (primitiveIdeal E p hS n).subscheme.functionField) :=
  galoisEquiv _ (residualUnits E p hS n) (residualUnits_injective_of_nonempty E p hS n)
    (genericPoint S) (degree_units E p hS n _)

theorem absoluteGalois : IsGalois (baseField (structureMap E p hS n))
    (primitiveIdeal E p hS n).subscheme.functionField :=
  isGalois _ (residualUnits E p hS n) (residualUnits_injective_of_nonempty E p hS n)
    (genericPoint S) (degree_units E p hS n _)

/-- The tame base field is exactly the invariant field of the geometric unit action. -/
theorem absoluteFixed (x : (primitiveIdeal E p hS n).subscheme.functionField) :
    (∀ a, absoluteGroup E p hS n a x = x) ↔
      ∃ z : S.functionField, (structureMap E p hS n).functionFieldMap.hom z = x :=
  fixed_iff_pullback _ (residualUnits E p hS n) (residualUnits_injective_of_nonempty E p hS n)
    (genericPoint S) (degree_units E p hS n _) x

end Absolute

section Relative
variable (n : ℕ) [IsIntegral (primitiveIdeal E p hS n).subscheme]
    [IsIntegral (primitiveIdeal E p hS (n+1)).subscheme] [Nonempty (generators E p hS (n+1))]

omit [IsIntegral (primitiveIdeal E p hS n).subscheme] [IsIntegral (primitiveIdeal E p hS (n+1)).subscheme]
  [Nonempty (generators E p hS (n+1))] in
private theorem degree_kernel (x : (primitiveIdeal E p hS n).subscheme) :
    (primitiveForget E p hS n).finrank x = Nat.card (transitionKernel p n) :=
  ((primitiveForget_finite_flat_degree E p hS n).2.2 x).trans (card_transitionKernel p n).symm

/-- The order-p congruence units give the full Galois group of a positive-level transition. -/
def relativeGroup : transitionKernel p n ≃*
    ((primitiveIdeal E p hS (n+1)).subscheme.functionField ≃ₐ[baseField (primitiveForget E p hS n)]
      (primitiveIdeal E p hS (n+1)).subscheme.functionField) :=
  galoisEquiv _ (residualTransitionUnits E p hS n) (residualTransitionUnits_injective_of_nonempty E p hS n)
    (genericPoint _) (degree_kernel E p hS n _)

theorem relativeGalois : IsGalois (baseField (primitiveForget E p hS n))
    (primitiveIdeal E p hS (n+1)).subscheme.functionField :=
  isGalois _ (residualTransitionUnits E p hS n) (residualTransitionUnits_injective_of_nonempty E p hS n)
    (genericPoint _) (degree_kernel E p hS n _)

/-- The invariant field of the transition action is the pullback of the preceding level. -/
theorem relativeFixed (x : (primitiveIdeal E p hS (n+1)).subscheme.functionField) :
    (∀ a, relativeGroup E p hS n a x = x) ↔
      ∃ z : (primitiveIdeal E p hS n).subscheme.functionField,
        (primitiveForget E p hS n).functionFieldMap.hom z = x :=
  fixed_iff_pullback _ (residualTransitionUnits E p hS n) (residualTransitionUnits_injective_of_nonempty E p hS n)
    (genericPoint _) (degree_kernel E p hS n _) x

end Relative

/-- The extension degree, Galois group and invariant rational functions for a named morphism. -/
def IsQuotient {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hX : IsIntegral X) (hY : IsIntegral Y) (hf : IsDominant f) (G : Type) [Group G] (d : ℕ) : Prop :=
  let F := baseField f
  Module.finrank F X.functionField = d ∧ IsGalois F X.functionField ∧
  ∃ e : G ≃* (X.functionField ≃ₐ[F] X.functionField), ∀ z : X.functionField,
    (∀ a, e a z = z) ↔ ∃ w : Y.functionField, f.functionFieldMap.hom w = z

/-- The extension degree and the Galois property over the abstract function field of
the lower level, with its algebra structure coming from pullback. -/
theorem IsQuotient.fieldExtension {X Y : Scheme.{u}} {f : X ⟶ Y} {G : Type} [Group G]
    {d : ℕ} {hX : IsIntegral X} {hY : IsIntegral Y} {hf : IsDominant f}
    (H : IsQuotient f hX hY hf G d) :
    let _ := f.functionFieldMap.hom.toAlgebra
    Module.finrank Y.functionField X.functionField = d ∧ IsGalois Y.functionField X.functionField := by
  let _ := f.functionFieldMap.hom.toAlgebra
  let e := f.functionFieldMap.hom.rangeRestrictFieldEquiv
  let id := RingEquiv.refl X.functionField
  have hh : (algebraMap Y.functionField X.functionField).comp e.symm.toRingHom =
      id.toRingHom.comp (algebraMap (baseField f) X.functionField) := by
    ext x
    exact f.functionFieldMap.hom.rangeRestrictFieldEquiv_apply_symm_apply x
  have := H.2.1
  exact ⟨(Algebra.finrank_eq_of_equiv_equiv e.symm id hh).symm.trans H.1, IsGalois.of_equiv_equiv (f := e.symm) (g := id) hh⟩

theorem isQuotient_forget (n : ℕ)
    (hX : IsIntegral (primitiveIdeal E p hS (n+1)).subscheme)
    (hY : IsIntegral (primitiveIdeal E p hS n).subscheme)
    (hne : Nonempty (generators E p hS (n+1))) :
    IsQuotient (primitiveForget E p hS n) hX hY (IgusaIntegralCover.forget_dominant E p hS n)
      (transitionKernel p n) p :=
  ⟨IgusaIntegralCover.forget_fieldDegree E p hS n, relativeGalois E p hS n,
    relativeGroup E p hS n, relativeFixed E p hS n⟩

end
end IgusaResidualGalois
