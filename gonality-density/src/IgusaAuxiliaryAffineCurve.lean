import IgusaAuxiliaryAffineQuotientField
import IgusaAuxiliaryModuliCoarseTame
import IgusaAuxiliaryQuotientCurve

/-! # The affine quotient of a fine Igusa presentation by the preimage of a subgroup -/
open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaTameAction IgusaFullLevelUniversal IgusaPrincipalMass IgusaGonality IgusaMarkedTower
open scoped MatrixGroups
open IgusaAuxiliaryModuli
namespace IgusaAuxiliaryCurve
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {p M N : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero M] (T : Mark K p M)

local notation "hs" => Theorem12.tameComponent_stable T

/-- The noncuspidal fine tame component at zero and the primitive Igusa cover at
positive exponent. -/
def affineChart : ℕ → Scheme
  | 0 => T.base
  | n+1 => T.positive n

instance chartIntegral (e : ℕ) : IsIntegral (affineChart T e) := by
  cases e with
  | zero => exact T.base_integral
  | succ n => exact T.positive_integral n

instance chartAffine (e : ℕ) : IsAffine (affineChart T e) := by
  have hb : IsAffine T.base := component_affine K M T.tame T.fine T.point
  cases e with
  | zero => exact hb
  | succ n =>
    have : IsFinite (T.projection n) := (componentPrimitive_finite_flat K M T.tame T.fine T.point p n).1
    exact (show IsAffine (T.positive n) from isAffine_of_isAffineHom (T.projection n))

instance chartOver (e : ℕ) : (affineChart T e).Over (Spec (.of K)) := by
  cases e with
  | zero => exact T.base_over
  | succ n => exact T.positive_over n

def chartAction : (e : ℕ) → LevelGroup p e M →* Aut (affineChart T e)
  | 0 => {
    toFun := fun g => Aut.of (componentIso T.tame T.fine T.point hs g.2⁻¹)
    map_one' := Aut.ext (Iso.ext (by
      change componentMap T.tame T.fine T.point hs (1 : SL(2, ZMod M))⁻¹ = 𝟙 _
      rw [inv_one, componentMap_one]))
    map_mul' := fun g h => Aut.ext (Iso.ext (by
      change componentMap T.tame T.fine T.point hs (g.2 * h.2)⁻¹ = _
      rw [_root_.mul_inv_rev, componentMap_mul]
      rfl)) }
  | n+1 => {
    toFun := fun g => Aut.of (T.jointIso hs n g⁻¹)
    map_one' := Aut.ext (Iso.ext (by change T.jointMap hs n (1 : LevelGroup p (n+1) M)⁻¹ = _
                                     rw [inv_one, T.jointMap_one]; rfl))
    map_mul' := fun g h => Aut.ext (Iso.ext (by
      change T.jointMap hs n (g*h)⁻¹ = _
      rw [_root_.mul_inv_rev, T.jointMap_mul]
      rfl)) }

theorem chartAction_over (e : ℕ) (g : LevelGroup p e M) :
    (chartAction T e g).asIso.hom ≫ (affineChart T e ↘ Spec (.of K)) =
      (affineChart T e ↘ Spec (.of K)) := by
  cases e with
  | zero => exact componentMap_baseMap T hs g.2⁻¹
  | succ n =>
    change T.jointMap hs n g⁻¹ ≫ T.projection n ≫ T.baseMap = _
    rw [← Category.assoc, IgusaAuxiliaryOrdinary.projection_jointMap, Category.assoc,
      componentMap_baseMap]
    rfl

variable (hNM : N ∣ M) (e : ℕ) (H : Subgroup (LevelGroup p e N))

abbrev presentationAction := (chartAction T e).comp (H.comap (tameReduction p e hNM)).subtype

/-- The categorical quotient of the actual affine modular chart. -/
abbrev affineQuotient := affineSchemeQuotient (presentationAction T hNM e H)

abbrev affineProjection := affineSchemeQuotientπ (presentationAction T hNM e H)

/-- The categorical projection is finite, including at the supersingular points. -/
instance affineProjection_finite : IsFinite (affineProjection T hNM e H) := by
  have hb : LocallyOfFiniteType T.baseMap :=
    (component_finiteType_quasiSeparated K M T.tame T.fine T.point).1
  have : LocallyOfFiniteType (affineChart T e ↘ Spec (.of K)) := by
    cases e with
    | zero => exact hb
    | succ n =>
      have : IsFinite (T.projection n) :=
        (componentPrimitive_finite_flat K M T.tame T.fine T.point p n).1
      exact inferInstanceAs (LocallyOfFiniteType (T.projection n ≫ T.baseMap))
  exact affineSchemeQuotientπ_finite (presentationAction T hNM e H) _
    (fun g => chartAction_over T e g.1)

/-- Every geometric point of the affine quotient has a fine lift. -/
theorem affineProjection_lifts {L : Type} [Field L] [IsAlgClosed L]
    (z : Spec (.of L) ⟶ affineQuotient T hNM e H) :
    ∃ a : Spec (.of L) ⟶ affineChart T e, a ≫ affineProjection T hNM e H = z :=
  ((affineProjection T hNM e H).exists_comp_eq_iff_mem_range z).mpr
    ((affineProjection T hNM e H).surjective _)

instance quotientOver : (affineQuotient T hNM e H).Over (Spec (.of K)) :=
  ⟨(affineSchemeQuotient_universal (presentationAction T hNM e H) _
    (fun g => chartAction_over T e g.1)).exists.choose⟩

instance projectionOver : (affineProjection T hNM e H).IsOver (Spec (.of K)) :=
  ⟨(affineSchemeQuotient_universal (presentationAction T hNM e H) _
    (fun g => chartAction_over T e g.1)).exists.choose_spec⟩

private def chartFieldAction : (d : ℕ) → LevelGroup p d M →*
    ((affineChart T d).functionField ≃ₐ[K] (affineChart T d).functionField)
  | 0 => T.tameFieldAction hs
  | n+1 => T.jointFieldAction hs n

private theorem chartFieldAction_apply (d : ℕ) (g : LevelGroup p d M)
    (z : (affineChart T d).functionField) :
    chartFieldAction T d g z = (chartAction T d g⁻¹).asIso.hom.functionFieldMap z := by
  cases d with
  | zero =>
    change _ = (componentMap T.tame T.fine T.point hs g.2⁻¹⁻¹).functionFieldMap _
    simp only [inv_inv]; rfl
  | succ n =>
    change _ = (T.jointIso hs n g⁻¹⁻¹).hom.functionFieldMap _
    simp only [inv_inv]; rfl

/-- The categorical affine quotient and the proper quotient model have the
same function field over K. The comparison uses pullback along the affine
quotient projection. -/
def affineQuotientFieldEquiv :
    (affineQuotient T hNM e H).functionField ≃ₐ[K] (quotientField T hNM e H) := by
  let J := H.comap (tameReduction p e hNM)
  let ρ := chartFieldAction T e
  let a := affineSchemeQuotientFunctionFieldEquiv (presentationAction T hNM e H)
    (ρ.comp J.subtype) (fun g z => chartFieldAction_apply T e g.1 z)
  have he : (ρ.comp J.subtype).range = J.map ρ := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  let b := a.trans (IntermediateField.equivOfEq (congrArg IntermediateField.fixedField he))
  cases e with
  | zero => exact b
  | succ n => exact b

/-- Rational functions on the smooth proper model are the rational functions
on the categorical quotient of the noncuspidal modular chart. -/
def properAffineFunctionFieldEquiv :
    (quotientCurve T hNM e H).toScheme.functionField ≃ₐ[K]
      (affineQuotient T hNM e H).functionField :=
  (quotientCurveFunctionField T hNM e H).trans (affineQuotientFieldEquiv T hNM e H).symm

/-- The bound on any smooth proper model, specified by its birational
identification with the categorical affine modular quotient. -/
theorem theorem_7_5_of_model (C : RegularProperCurveCat K)
    (a : C.toScheme.functionField ≃ₐ[K] (affineQuotient T hNM e H).functionField)
    (hH : diagonalSign p e N ∈ H) :
    (p-1)*H.index ≤ 12*(p^2+1)*gonality K C.toScheme.functionField := by
  rw [a.gonality_eq, ← (properAffineFunctionFieldEquiv T hNM e H).gonality_eq]
  exact presentation_bound T hNM e H hH

#print axioms theorem_7_5_of_model
#print axioms properAffineFunctionFieldEquiv
end
end IgusaAuxiliaryCurve
