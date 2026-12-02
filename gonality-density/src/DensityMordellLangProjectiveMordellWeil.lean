import DensityMordellLangGoodReduction
import DensityMordellLangProjectiveCoordinates
import DensityMordellLangProjectivePowerHeight
import Mathlib.NumberTheory.Height.NumberField

/-! # Mordell–Weil from a homogeneous formula on an actual projective model -/

open CategoryTheory Limits AlgebraicGeometry Height TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory

namespace GonalityDensity

universe u

noncomputable section

variable {K : Type u} [Field K] [NumberField K] {σ : Type u} [Fintype σ]

local notation "UnitK" => 𝟙_ (Over (Spec (CommRingCat.of K)))
local notation "PGrad" => MvPolynomial.homogeneousSubmodule σ K
local notation "PProj" => Proj PGrad

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A projective embedding yields actual coordinate representatives and a Northcott height on
any injective family of rational points. -/
theorem exists_northcott_polynomialProjectiveCoordinates_of_embedding
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) (i : X ⟶ PProj) [Mono i]
    (hi : i ≫ Proj.toSpecCoeff PGrad = f) {T : Type*}
    (p : T → (Spec (.of K) ⟶ X)) (hp : ∀ t, p t ≫ f = 𝟙 _)
    (hInjective : Function.Injective p) :
    ∃ (v : T → σ → K) (hv : ∀ t, v t ≠ 0),
      (∀ t, polynomialProjectivePoint (v t) (hv t) = p t ≫ i) ∧
        Function.Injective (fun t ↦ Projectivization.mk K (v t) (hv t)) ∧
        Northcott (fun t ↦ logHeight (v t)) := by
  obtain ⟨v, hv, he, hj⟩ := exists_polynomialProjectiveCoordinates_of_embedding f i hi p hp hInjective
  refine ⟨v, hv, he, hj, ⟨?_⟩⟩
  intro b
  have h := (Northcott.finite_le (h := Projectivization.logHeight (K := K) (ι := σ)) b).preimage
    hj.injOn
  simpa only [Set.preimage_ofPred_eq, Projectivization.logHeight_mk] using h

/-- The height of a projective scheme point is independent of the chosen nonzero coordinates. -/
theorem logHeight_eq_of_polynomialProjectivePoint_eq
    {v w : σ → K} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : polynomialProjectivePoint v hv = polynomialProjectivePoint w hw) :
    logHeight v = logHeight w := by
  simpa only [Projectivization.logHeight_mk] using
    congrArg Projectivization.logHeight ((polynomialProjectivePoint_eq_iff_projectivization_eq hv hw).mp h)

open MonObj

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Actual rational points form a finitely generated group once addition and subtraction are
given on the projective model by homogeneous forms of the required bidegree and with no base point. -/
theorem moduleFinite_rationalPointGroup_of_projectivePowerPairFormula
    (A : AbelianVariety K) (i : A.toOver.left ⟶ PProj) [Mono i]
    (m : ℕ) (hm : 0 < m)
    (v : Additive (UnitK ⟶ A.toOver) → σ → K) (hv : ∀ x, v x ≠ 0)
    (hCoordinates : ∀ x, polynomialProjectivePoint (v x) (hv x) =
      (Additive.toMul x).left ≫ i)
    (I : Ideal (MvPolynomial (σ × σ) K))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (σ × σ) K))
    (p : (Fin m → σ × σ) → MvPolynomial (σ × σ) K)
    (hp : ∀ j, (p j).IsHomogeneous (2 * m))
    (hNoBasepoint : ∀ a : σ × σ → AlgebraicClosure K,
      a ∈ MvPolynomial.zeroLocus (AlgebraicClosure K) I →
        (∀ j, MvPolynomial.aeval a (p j) = 0) → a = 0)
    (hInput : ∀ x y, segreCoordinates (v x) (v y) ∈ MvPolynomial.zeroLocus K I)
    (hFormula : ∀ x y, ∃ c : K, c ≠ 0 ∧
      (fun j ↦ MvPolynomial.eval (segreCoordinates (v x) (v y)) (p j)) =
        c • projectivePowerCoordinates m (segreCoordinates (v (x + y)) (v (x - y)))) :
    Module.Finite ℤ (Additive (UnitK ⟶ A.toOver)) := by
  have hInjective : Function.Injective (fun x ↦ Projectivization.mk K (v x) (hv x)) := by
    intro x y hxy
    have h := polynomialProjectivePoint_eq_of_projectivization_eq (hv x) (hv y) hxy
    rw [hCoordinates x, hCoordinates y] at h
    apply Additive.toMul.injective
    ext
    exact (cancel_mono i).mp h
  obtain ⟨Q, _, hN, hQ, _⟩ :=
    exists_quadraticHeight_of_projectivePowerPairFormula m hm v hv hInjective I hI p hp
      hNoBasepoint hInput hFormula
  exact moduleFinite_rationalPointGroup_of_quadraticNorthcott A Q hQ

#print axioms exists_northcott_polynomialProjectiveCoordinates_of_embedding
#print axioms logHeight_eq_of_polynomialProjectivePoint_eq
#print axioms moduleFinite_rationalPointGroup_of_projectivePowerPairFormula

end
end GonalityDensity
