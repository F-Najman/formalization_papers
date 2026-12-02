import IgusaResidualGalois
import IgusaFullLevelUniversalComponent

/-! # Function fields of the actual Igusa levels on a marked full-level component -/
open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaPrincipalMass IgusaFullLevelUniversal IgusaPrimitiveChart IgusaFunctionFieldQuotient
namespace IgusaComponentFields
noncomputable section
universe u

variable {K : Type u} [Field K] [IsAlgClosed K] (N : ℕ) [NeZero N]
  (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) (p : ℕ) [Fact p.Prime] [CharP K p]
  (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
  (β : (ModuliProblem.gamma (Spec (.of K)) N).obj
    (op (EllObj.mk (Spec (.of K)) (𝟙 _) V.toEllipticCurveGeom)))

/-- The full unit quotient on the open-and-closed modular component through the marked point. -/
theorem absolute (n : ℕ) :
    let x := classifyFullLevel β (closedPoint K)
    let X := componentPrimitive K N hN hlevel x p n
    let S := component K N hN hlevel x
    let f := componentPrimitiveMap K N hN hlevel x p n
    letI := componentPrimitive_integral K N hN hlevel p V hss β n
    letI : IsDominant f := IgusaIntegralCover.dominant (componentFamily K N hN hlevel x).curve p (componentChar K N hN hlevel x p) n
    let F := baseField f
    Module.finrank F X.functionField = Nat.totient (p^(n+1)) ∧ IsGalois F X.functionField ∧
      ∃ e : (ZMod (p^(n+1)))ˣ ≃* (X.functionField ≃ₐ[F] X.functionField),
        ∀ z : X.functionField, (∀ a, e a z = z) ↔ ∃ w : S.functionField, f.functionFieldMap.hom w = z := by
  let x := classifyFullLevel β (closedPoint K)
  let E := (componentFamily K N hN hlevel x).curve
  let h := componentChar K N hN hlevel x p
  have : IsIntegral (IgusaPrimitiveDivisor.primitiveIdeal E p h n).subscheme := componentPrimitive_integral K N hN hlevel p V hss β n
  have : Nonempty (IgusaOrdinaryScheme.generators E p h n) := componentPrimitive_generatorNonempty K N hN hlevel p V hss β n
  have : IsIntegral (componentFamily K N hN hlevel x).base := component_integral K N hN hlevel x
  exact ⟨IgusaIntegralCover.fieldDegree E p h n, IgusaResidualGalois.absoluteGalois E p h n,
    IgusaResidualGalois.absoluteGroup E p h n, IgusaResidualGalois.absoluteFixed E p h n⟩

/-- On the same modular component, each positive-level transition is the order-p congruence
quotient. Its invariant rational functions descend to the preceding level. -/
theorem transition (n : ℕ) :
    let x := classifyFullLevel β (closedPoint K)
    let E := (componentFamily K N hN hlevel x).curve
    let h := componentChar K N hN hlevel x p
    IgusaResidualGalois.IsQuotient (primitiveForget E p h n)
      (componentPrimitive_integral K N hN hlevel p V hss β (n+1))
      (componentPrimitive_integral K N hN hlevel p V hss β n)
      (IgusaIntegralCover.forget_dominant E p h n) (IgusaOrdinaryCongruence.transitionKernel p n) p :=
  IgusaResidualGalois.isQuotient_forget _ p _ n
    (componentPrimitive_integral K N hN hlevel p V hss β (n+1))
    (componentPrimitive_integral K N hN hlevel p V hss β n)
    (componentPrimitive_generatorNonempty K N hN hlevel p V hss β (n+1))

end
end IgusaComponentFields
