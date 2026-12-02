import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.FieldTheory.FunctionField.Gonality.Basic

/-! Theorem 1.2, on the rational Tate normal form moduli scheme at level 191.
Its smooth integral compactification has the same function field. Global units
on the open are precisely the functions allowed to have zeros or poles at cusps.
We keep integrality explicit, including in the closed target below. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace X1191

noncomputable abbrev Y : Scheme.{0} := Spec (.of ℚ) ⨯ UniversalTate.yOne.{0} 191

noncomputable instance : Y.Over (Spec (.of ℚ)) := ⟨prod.fst⟩

section
-- The proof in X1191.Integrality supplies this instance for the specified open.
set_option linter.concreteInstances false
variable [IsIntegral Y]

noncomputable abbrev K := Y.functionField

/-- The degree of a rational function, using its simple rational subfield. -/
noncomputable def degree (f : K) : ℕ := Module.finrank ℚ⟮f⟯ K

/-- The function attached to an invertible global regular function on the open. -/
noncomputable def unitFunction (u : Γ(Y, ⊤)ˣ) : K := Y.germToFunctionField ⊤ (u : Γ(Y, ⊤))

def Nonconstant (f : K) : Prop := f ∉ Set.range (algebraMap ℚ K)

/-- The two assertions of Theorem 1.2 and the failure of attainment at this prime. -/
def BoundsAndNonattainment : Prop :=
  (∃ f : K, Nonconstant f ∧ degree f = 380) ∧
  TauCeti.gonality ℚ K ≤ 380 ∧
  (∀ u : Γ(Y, ⊤)ˣ, Nonconstant (unitFunction u) → 381 ≤ degree (unitFunction u)) ∧
  (∀ u : Γ(Y, ⊤)ˣ, degree (unitFunction u) ≠ TauCeti.gonality ℚ K)

end

/-- The closed formalization target. Existence of an integrality instance on this
specific modular open is part of the obligation. -/
def TheoremOneTwo : Prop := ∃ h : IsIntegral Y, @BoundsAndNonattainment h

end X1191
