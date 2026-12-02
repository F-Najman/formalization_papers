import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# The upper bound at level 191

Proposition 3.1 uses the model
`y² + (x³ + x + 1)y = x² - 2x` of the Fricke quotient.
We prove that its function field has degree two over ℚ(x).
The proof uses the specialization at x = 1/2.
-/

namespace X1191.UpperBound

open Polynomial
open scoped IntermediateField

noncomputable section

/-- The monic equation in the variable y over ℚ[x]. -/
def integralEquation : (ℚ[X])[X] :=
  X ^ 2 + C (X ^ 3 + X + 1) * X + C (2 * X - X ^ 2)

theorem integralEquation_natDegree : integralEquation.natDegree = 2 := by
  simpa only [integralEquation, C_1, one_mul] using (natDegree_quadratic (a := (1 : ℚ[X]))
    (b := X ^ 3 + X + 1) (c := 2 * X - X ^ 2) one_ne_zero)

theorem integralEquation_monic : integralEquation.Monic := by
  simpa only [integralEquation, Monic, C_1, one_mul] using
    (leadingCoeff_quadratic (a := (1 : ℚ[X])) (b := X ^ 3 + X + 1)
      (c := 2 * X - X ^ 2) one_ne_zero)

/-- A polynomial root would specialize to a rational point at x = 1/2, where the
discriminant is -23/64. -/
theorem integralEquation_noRoot (g : ℚ[X]) : ¬ integralEquation.IsRoot g := by
  intro h
  have heq : g ^ 2 + (X ^ 3 + X + 1) * g + (2 * X - X ^ 2) = 0 := by
    simpa [Polynomial.IsRoot, integralEquation] using h
  have hs := congrArg (Polynomial.eval (1/2 : ℚ)) heq
  norm_num at hs
  nlinarith [sq_nonneg (16 * g.eval (1/2) + 13)]

/-- The defining equation as a polynomial in y over the rational function field. -/
def equation : (RatFunc ℚ)[X] :=
  integralEquation.map (algebraMap ℚ[X] (RatFunc ℚ))

theorem equation_irreducible : Irreducible equation := by
  apply integralEquation_monic.irreducible_iff_irreducible_map_fraction_map.mp
  apply (integralEquation_monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [integralEquation_natDegree]) (by rw [integralEquation_natDegree]; decide)).mpr
  exact (roots_eq_zero_iff_not_isRoot integralEquation_monic.ne_zero).mpr integralEquation_noRoot

instance : Fact (Irreducible equation) := ⟨equation_irreducible⟩

/-- The quadratic function field of the displayed affine equation. -/
abbrev ModelField := AdjoinRoot equation

/-- Degree of the x-coordinate on the displayed model. -/
theorem projectionDegree : Module.finrank (RatFunc ℚ) ModelField = 2 := by
  rw [(AdjoinRoot.powerBasis equation_irreducible.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, equation, integralEquation_monic.natDegree_map,
    integralEquation_natDegree]

/-- The diamond group indexing generators modulo sign at level 191. -/
abbrev DiamondGroup := (ZMod 191)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod 191)ˣ)

theorem diamondGroup_card : Nat.card DiamondGroup = 95 := by
  let : Fact (Nat.Prime 191) := ⟨by norm_num⟩
  have h := (Subgroup.zpowers (-1 : (ZMod 191)ˣ)).index_mul_card
  rw [Nat.card_zpowers, Units.orderOf_neg_one, Nat.card_units, Nat.card_zmod] at h
  norm_num [ringChar.eq (ZMod 191) 191] at h
  change (Subgroup.zpowers (-1 : (ZMod 191)ˣ)).index = 95
  omega

/-- The field degree of the composite assuming the two levels of the modular tower
have the indicated indices and the lower field is the displayed model field. -/
theorem towerDegree
    (K₀ K₁ : Type*) [Field K₀] [Field K₁]
    [Algebra ModelField K₀] [Algebra K₀ K₁]
    [Algebra (RatFunc ℚ) K₀] [Algebra (RatFunc ℚ) K₁]
    [IsScalarTower (RatFunc ℚ) ModelField K₀] [IsScalarTower (RatFunc ℚ) K₀ K₁]
    (fricke : Module.finrank ModelField K₀ = 2)
    (forget : Module.finrank K₀ K₁ = Nat.card DiamondGroup) :
    Module.finrank (RatFunc ℚ) K₁ = 380 := by
  rw [← Module.finrank_mul_finrank (RatFunc ℚ) K₀ K₁,
    ← Module.finrank_mul_finrank (RatFunc ℚ) ModelField K₀,
    projectionDegree, fricke, forget, diamondGroup_card]

private theorem exists_degree_of_ratFuncDegree
    (k F : Type*) [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] (d : ℕ) (h : Module.finrank (RatFunc k) F = d) :
    ∃ f : F, Transcendental k f ∧ Module.finrank k⟮f⟯ F = d := by
  refine ⟨algebraMap (RatFunc k) F RatFunc.X, ?_, ?_⟩
  · exact (transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective).mpr
      RatFunc.transcendental_X
  · rwa [TauCeti.finrank_adjoin_algebraMap_X]

/-- The degree-380 function is the pullback of x on the explicit model. -/
theorem exists_degree_380
    (K₀ K₁ : Type*) [Field K₀] [Field K₁]
    [Algebra ModelField K₀] [Algebra K₀ K₁]
    [Algebra (RatFunc ℚ) K₀] [Algebra (RatFunc ℚ) K₁]
    [IsScalarTower (RatFunc ℚ) ModelField K₀] [IsScalarTower (RatFunc ℚ) K₀ K₁]
    [Algebra ℚ K₁] [IsScalarTower ℚ (RatFunc ℚ) K₁]
    (fricke : Module.finrank ModelField K₀ = 2)
    (forget : Module.finrank K₀ K₁ = Nat.card DiamondGroup) :
    ∃ f : K₁, Transcendental ℚ f ∧ Module.finrank ℚ⟮f⟯ K₁ = 380 :=
  exists_degree_of_ratFuncDegree ℚ K₁ 380 (towerDegree K₀ K₁ fricke forget)

/-- A degree-190 map directly to the displayed quotient model suffices as well. -/
theorem exists_degree_380_of_model_degree (F : Type*) [Field F]
    [Algebra ModelField F] [Algebra (RatFunc ℚ) F] [IsScalarTower (RatFunc ℚ) ModelField F]
    [Algebra ℚ F] [IsScalarTower ℚ (RatFunc ℚ) F]
    (h : Module.finrank ModelField F = 190) :
    ∃ f : F, Transcendental ℚ f ∧ Module.finrank ℚ⟮f⟯ F = 380 := by
  apply exists_degree_of_ratFuncDegree
  rw [← Module.finrank_mul_finrank (RatFunc ℚ) ModelField F, projectionDegree, h]

end

end X1191.UpperBound
