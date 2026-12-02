import IgusaFullLevelUniversalComponent
import IgusaPrimitiveChartSchemeTransition

/-! # Transport of primitive towers between marks on one component -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaFullLevelUniversal IgusaPrincipalMass IgusaPrimitiveDivisor IgusaPrimitiveChart

namespace IgusaFullLevelUniversal

noncomputable section

universe u

variable (K : Type u) [Field K] (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
variable {x y : fullLevelScheme K N}

/-- The chosen connected open is independent of the mark in the component. -/
theorem componentOpen_eq_of_mem (hy : y ∈ componentOpen K N hN hlevel x) :
    componentOpen K N hN hlevel x = componentOpen K N hN hlevel y := by
  apply SetLike.coe_injective
  simp only [componentOpen_coe] at hy ⊢
  exact connectedComponent_eq hy

private abbrev familyOn (U : (fullLevelScheme K N).Opens) : EllObj (Spec (.of K)) :=
  (universalFamily K N hN hlevel).baseChangeFunctor.obj (Over.mk U.ι)

private def openIso {U V : (fullLevelScheme K N).Opens} (h : U = V) : U.toScheme ≅ V.toScheme :=
  eqToIso (congrArg (fun U : (fullLevelScheme K N).Opens ↦ U.toScheme) h)

/-- The schemes of the same component, described using two marks. -/
def componentTransportIso (hy : y ∈ componentOpen K N hN hlevel x) :
    component K N hN hlevel x ≅ component K N hN hlevel y :=
  openIso K N (componentOpen_eq_of_mem K N hN hlevel hy)

private theorem openIso_over {U V : (fullLevelScheme K N).Opens} (h : U = V) :
    (openIso K N h).hom ≫ V.ι = U.ι := by
  subst V
  simp [openIso]

@[reassoc] theorem componentTransportIso_over (hy : y ∈ componentOpen K N hN hlevel x) :
    (componentTransportIso K N hN hlevel hy).hom ≫ componentInclusion K N hN hlevel y =
      componentInclusion K N hN hlevel x :=
  openIso_over K N (componentOpen_eq_of_mem K N hN hlevel hy)

private def familyIso {U V : (fullLevelScheme K N).Opens} (h : U = V) :
    familyOn K N hN hlevel U ≅ familyOn K N hN hlevel V :=
  eqToIso (congrArg (familyOn K N hN hlevel) h)

/-- The transport is also an isomorphism of the marked elliptic families. -/
def componentFamilyTransportIso (hy : y ∈ componentOpen K N hN hlevel x) :
    componentFamily K N hN hlevel x ≅ componentFamily K N hN hlevel y :=
  familyIso K N hN hlevel (componentOpen_eq_of_mem K N hN hlevel hy)

private theorem familyIso_base {U V : (fullLevelScheme K N).Opens} (h : U = V) :
    (familyIso K N hN hlevel h).hom.base = (openIso K N h).hom := by
  subst V
  simp [familyIso, openIso]
  rfl

theorem componentFamilyTransportIso_base (hy : y ∈ componentOpen K N hN hlevel x) :
    (componentFamilyTransportIso K N hN hlevel hy).hom.base =
      (componentTransportIso K N hN hlevel hy).hom :=
  familyIso_base K N hN hlevel (componentOpen_eq_of_mem K N hN hlevel hy)

private abbrev familyProjectionOn (U : (fullLevelScheme K N).Opens) :
    familyOn K N hN hlevel U ⟶ universalFamily K N hN hlevel :=
  (universalFamily K N hN hlevel).baseChangeFunctorHom (Over.mk U.ι)

private theorem familyIso_projection {U V : (fullLevelScheme K N).Opens} (h : U = V) :
    (familyIso K N hN hlevel h).hom ≫ familyProjectionOn K N hN hlevel V =
      familyProjectionOn K N hN hlevel U := by
  subst V
  simp [familyIso]

/-- The pointed comparison commutes with the maps to the universal full-level family. -/
theorem componentFamilyTransportIso_projection (hy : y ∈ componentOpen K N hN hlevel x) :
    (componentFamilyTransportIso K N hN hlevel hy).hom ≫
        (universalFamily K N hN hlevel).baseChangeFunctorHom
          (Over.mk (componentInclusion K N hN hlevel y)) =
      (universalFamily K N hN hlevel).baseChangeFunctorHom
        (Over.mk (componentInclusion K N hN hlevel x)) :=
  familyIso_projection K N hN hlevel (componentOpen_eq_of_mem K N hN hlevel hy)

variable (p : ℕ) [Fact p.Prime] [CharP K p]

private abbrev charOn (U : (fullLevelScheme K N).Opens) :
    (p : Γ(U.toScheme, ⊤)) = 0 :=
  Scheme.natCast_eq_zero_of_hom (familyOn K N hN hlevel U).structureMap
    (Scheme.natCast_spec_eq_zero (p := p) (.of K))

private abbrev primitiveOn (U : (fullLevelScheme K N).Opens) (n : ℕ) :=
  (primitiveIdeal (familyOn K N hN hlevel U).curve p (charOn K N hN hlevel p U) n).subscheme

private abbrev structureOn (U : (fullLevelScheme K N).Opens) (n : ℕ) :=
  structureMap (familyOn K N hN hlevel U).curve p (charOn K N hN hlevel p U) n

private abbrev forgetOn (U : (fullLevelScheme K N).Opens) (n : ℕ) :=
  primitiveForget (familyOn K N hN hlevel U).curve p (charOn K N hN hlevel p U) n

private def primitiveOnIso {U V : (fullLevelScheme K N).Opens} (h : U = V) (n : ℕ) :
    primitiveOn K N hN hlevel p U n ≅ primitiveOn K N hN hlevel p V n :=
  eqToIso (congrArg (fun U ↦ primitiveOn K N hN hlevel p U n) h)

/-- The same primitive level under a change of marked point on the base component. -/
def componentPrimitiveTransportIso (hy : y ∈ componentOpen K N hN hlevel x) (n : ℕ) :
    componentPrimitive K N hN hlevel x p n ≅ componentPrimitive K N hN hlevel y p n :=
  primitiveOnIso K N hN hlevel p (componentOpen_eq_of_mem K N hN hlevel hy) n

private theorem primitiveOnIso_over {U V : (fullLevelScheme K N).Opens} (h : U = V) (n : ℕ) :
    (primitiveOnIso K N hN hlevel p h n).hom ≫ structureOn K N hN hlevel p V n =
      structureOn K N hN hlevel p U n ≫ (openIso K N h).hom := by
  subst V
  simp [primitiveOnIso, openIso]
  exact (Category.comp_id _).symm

@[reassoc] theorem componentPrimitiveTransportIso_over
    (hy : y ∈ componentOpen K N hN hlevel x) (n : ℕ) :
    (componentPrimitiveTransportIso K N hN hlevel p hy n).hom ≫ componentPrimitiveMap K N hN hlevel y p n =
      componentPrimitiveMap K N hN hlevel x p n ≫ (componentTransportIso K N hN hlevel hy).hom :=
  primitiveOnIso_over K N hN hlevel p (componentOpen_eq_of_mem K N hN hlevel hy) n

private theorem primitiveOnIso_forget {U V : (fullLevelScheme K N).Opens} (h : U = V) (n : ℕ) :
    (primitiveOnIso K N hN hlevel p h (n + 1)).hom ≫ forgetOn K N hN hlevel p V n =
      forgetOn K N hN hlevel p U n ≫ (primitiveOnIso K N hN hlevel p h n).hom := by
  subst V
  simp [primitiveOnIso]

/-- Every forgetful morphism is compatible with transport between marks. -/
@[reassoc] theorem componentPrimitiveTransportIso_forget
    (hy : y ∈ componentOpen K N hN hlevel x) (n : ℕ) :
    (componentPrimitiveTransportIso K N hN hlevel p hy (n + 1)).hom ≫
        primitiveForget (componentFamily K N hN hlevel y).curve p (componentChar K N hN hlevel y p) n =
      primitiveForget (componentFamily K N hN hlevel x).curve p (componentChar K N hN hlevel x p) n ≫
        (componentPrimitiveTransportIso K N hN hlevel p hy n).hom :=
  primitiveOnIso_forget K N hN hlevel p (componentOpen_eq_of_mem K N hN hlevel hy) n

/-- Transport of a primitive point preserves its image in the full-level modular scheme. -/
theorem componentPrimitiveTransportIso_apply_base
    (hy : y ∈ componentOpen K N hN hlevel x) (n : ℕ)
    (z : componentPrimitive K N hN hlevel x p n) :
    componentInclusion K N hN hlevel y (componentPrimitiveMap K N hN hlevel y p n
      ((componentPrimitiveTransportIso K N hN hlevel p hy n).hom z)) =
    componentInclusion K N hN hlevel x (componentPrimitiveMap K N hN hlevel x p n z) := by
  have H := componentPrimitiveTransportIso_over_assoc K N hN hlevel p hy n
    (componentInclusion K N hN hlevel y)
  rw [componentTransportIso_over] at H
  exact congrArg (fun f : componentPrimitive K N hN hlevel x p n ⟶ fullLevelScheme K N ↦ f z) H

/-- The two descriptions have equivalent fibres over every point of the full-level base. -/
def componentPrimitiveTransportFibreEquiv
    (hy : y ∈ componentOpen K N hN hlevel x) (n : ℕ) (s : fullLevelScheme K N) :
    {z : componentPrimitive K N hN hlevel x p n //
      componentInclusion K N hN hlevel x (componentPrimitiveMap K N hN hlevel x p n z) = s} ≃
    {z : componentPrimitive K N hN hlevel y p n //
      componentInclusion K N hN hlevel y (componentPrimitiveMap K N hN hlevel y p n z) = s} :=
  (componentPrimitiveTransportIso K N hN hlevel p hy n).hom.homeomorph.toEquiv.subtypeEquiv
    (fun z ↦ by
      change _ ↔ componentInclusion K N hN hlevel y (componentPrimitiveMap K N hN hlevel y p n
        ((componentPrimitiveTransportIso K N hN hlevel p hy n).hom z)) = s
      rw [componentPrimitiveTransportIso_apply_base K N hN hlevel p hy n z])

/-- Every primitive level transport is a morphism over the constant field. -/
theorem componentPrimitiveTransportIso_spec (hy : y ∈ componentOpen K N hN hlevel x) (n : ℕ) :
    (componentPrimitiveTransportIso K N hN hlevel p hy n).hom ≫
        componentPrimitiveMap K N hN hlevel y p n ≫ componentInclusion K N hN hlevel y ≫
          (fullLevelSchemeOver K N hN hlevel).hom =
      componentPrimitiveMap K N hN hlevel x p n ≫ componentInclusion K N hN hlevel x ≫
        (fullLevelSchemeOver K N hN hlevel).hom := by
  rw [componentPrimitiveTransportIso_over_assoc]
  let m : fullLevelScheme K N ⟶ Spec (.of K) := (fullLevelSchemeOver K N hN hlevel).hom
  exact congrArg (fun q : component K N hN hlevel x ⟶ Spec (.of K) ↦
    componentPrimitiveMap K N hN hlevel x p n ≫ q)
    (componentTransportIso_over_assoc K N hN hlevel hy m)

/-- Integrality of a level is independent of the marking used to select the component. -/
theorem componentPrimitiveTransport_integral
    (hy : y ∈ componentOpen K N hN hlevel x) (n : ℕ)
    [IsIntegral (componentPrimitive K N hN hlevel x p n)] :
    IsIntegral (componentPrimitive K N hN hlevel y p n) :=
  IsIntegral.of_isIso (componentPrimitiveTransportIso K N hN hlevel p hy n).hom

/-- Pullback of rational functions along the isomorphism between the two descriptions. -/
def componentPrimitiveTransportFunctionFieldEquiv
    (hy : y ∈ componentOpen K N hN hlevel x) (n : ℕ)
    [IsIntegral (componentPrimitive K N hN hlevel x p n)]
    [IsIntegral (componentPrimitive K N hN hlevel y p n)] :
    (componentPrimitive K N hN hlevel y p n).functionField ≃+*
      (componentPrimitive K N hN hlevel x p n).functionField :=
  (componentPrimitiveTransportIso K N hN hlevel p hy n).hom.functionFieldEquiv

private theorem functionFieldMap_eq_of_eq {U V : Scheme.{u}} [IrreducibleSpace U]
    [IrreducibleSpace V] {f g : U ⟶ V} [IsDominant f] [IsDominant g] (h : f = g) :
    f.functionFieldMap = g.functionFieldMap := by
  subst g
  rfl

/-- Transport between marks respects the maps on rational function fields of the tower. -/
theorem componentPrimitiveTransport_functionField_forget
    (hy : y ∈ componentOpen K N hN hlevel x) (n : ℕ)
    [IsIntegral (componentPrimitive K N hN hlevel x p n)]
    [IsIntegral (componentPrimitive K N hN hlevel y p n)]
    [IsIntegral (componentPrimitive K N hN hlevel x p (n + 1))]
    [IsIntegral (componentPrimitive K N hN hlevel y p (n + 1))] :
    let f := primitiveForget (componentFamily K N hN hlevel x).curve p (componentChar K N hN hlevel x p) n
    let g := primitiveForget (componentFamily K N hN hlevel y).curve p (componentChar K N hN hlevel y p) n
    let _ : IsDominant f := IgusaIntegralCover.forget_dominant _ p _ n
    let _ : IsDominant g := IgusaIntegralCover.forget_dominant _ p _ n
    g.functionFieldMap ≫ (componentPrimitiveTransportIso K N hN hlevel p hy (n + 1)).hom.functionFieldMap =
      (componentPrimitiveTransportIso K N hN hlevel p hy n).hom.functionFieldMap ≫ f.functionFieldMap := by
  dsimp only
  have := IgusaIntegralCover.forget_dominant (componentFamily K N hN hlevel x).curve p
    (componentChar K N hN hlevel x p) n
  have := IgusaIntegralCover.forget_dominant (componentFamily K N hN hlevel y).curve p
    (componentChar K N hN hlevel y p) n
  rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]
  exact functionFieldMap_eq_of_eq (componentPrimitiveTransportIso_forget K N hN hlevel p hy n)

end
end IgusaFullLevelUniversal
