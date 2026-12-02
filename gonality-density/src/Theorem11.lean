import Theorem11GoodReduction
import Theorem11Density
import Theorem11PencilProjective
import SectionFiveGoodPrimeModel
import Mathlib.FieldTheory.Finite.GaloisField

/-! # The agreement-point density bound over the localized integers -/

open AlgebraicGeometry CategoryTheory Limits
open IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry

namespace Theorem11

noncomputable section

variable (p : ℕ) [Fact p.Prime]

local notation "R" => SectionFive.GoodPrime.DVR p
local notation "κ" => ResidueField R
local notation "Ω" => AlgebraicClosure κ

/-- The residue field of the localized integers has `p` elements. -/
theorem primeResidue_card : Nat.card κ = p :=
  (Nat.card_congr (SectionFive.GoodPrime.residueFieldIso p).toEquiv).trans (Nat.card_zmod p)

local instance primeResidue_char : CharP κ p :=
  charP_of_injective_ringHom (f := (SectionFive.GoodPrime.residueFieldIso p).symm.toRingHom)
    (SectionFive.GoodPrime.residueFieldIso p).symm.injective p

local instance primeClosure_char : CharP Ω p :=
  charP_of_injective_algebraMap (algebraMap κ Ω).injective p

section ResidueExtension

variable (e : ℕ)

local notation "k" => GaloisField p e

variable {X : Scheme} (f : X ⟶ Spec (CommRingCat.of (SectionFive.GoodPrime.DVR p)))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]

/-- The special fibre of a model over the localized integers. -/
abbrev primeResidueStructure {X : Scheme} (f : X ⟶ Spec (.of R)) :
    pullback (SectionFive.residueExtensionBase («R» := R) («k» := κ)) f ⟶ Spec (.of κ) :=
  pullback.fst (SectionFive.residueExtensionBase («R» := R) («k» := κ)) f

/-- The geometric prime residue fibre of a model over the localized integers. -/
abbrev primeGeometricFibre {X : Scheme} (f : X ⟶ Spec (.of R)) : Scheme :=
  pullback (primeResidueStructure p f) (Spec.algebraMap κ Ω)

/-- The structure map of the geometric prime residue fibre. -/
abbrev primeGeometricStructure {X : Scheme} (f : X ⟶ Spec (.of R)) :
    primeGeometricFibre p f ⟶ Spec (.of Ω) :=
  pullback.snd (primeResidueStructure p f) (Spec.algebraMap κ Ω)

/-- The iterated prime residue Frobenius on the geometric special fibre. -/
def primeFrobenius {X : Scheme} (f : X ⟶ Spec (.of R)) :
    primeGeometricFibre p f ⟶ primeGeometricFibre p f :=
  SectionFive.primeGeometricFrobeniusIterate (p := p) («k» := κ)
    (primeResidueStructure p f) (Spec.algebraMap κ Ω) (primeResidue_card p) e

set_option maxHeartbeats 1300000 in
/-- Agreement with the `e`-fold prime Frobenius on the geometric special fibre of a
good model over `ℤ_(p)` with a finite pencil implies finiteness in each degree below
the bound of Theorem 1.1. -/
theorem pointsOfDegree_finite_of_agreement_at_prime
    (j : X ⟶ projectiveLine R) [IsFinite j]
    (hj : j ≫ (projectiveLine R ↘ Spec (.of R)) = f) (hpos : 0 < e)
    {ι : Type*} (S : Finset ι) (x : ι → (Spec (.of Ω) ⟶ primeGeometricFibre p f))
    (hx : ∀ l, x l ≫ primeGeometricStructure p f = 𝟙 _)
    (hDistinct : ∀ l ∈ S, ∀ t ∈ S, l ≠ t → x l (closedPoint Ω) ≠ x t (closedPoint Ω))
    (τ : primeGeometricFibre p f ⟶ primeGeometricFibre p f) [IsIso τ]
    (hτ : τ ≫ primeGeometricStructure p f = primeGeometricStructure p f)
    (hAgree : ∀ l ∈ S, x l ≫ τ = x l ≫ primeFrobenius p e f)
    (d : ℕ) (hd : (Real.sqrt (p ^ e : ℕ) + 1)^2 * (d : ℝ) < S.card) :
    (SporadicLifts.pointsOfDegree (pullback.fst (Spec.algebraMap R ℚ) f) d).Finite := by
  let : IsFractionRing R ℚ :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (SectionFive.GoodPrime.prime p).asIdeal.primeCompl R ℚ
  let : PerfectField κ := PerfectField.of_ringEquiv (SectionFive.GoodPrime.residueFieldIso p).symm
  let : Algebra κ k :=
    ((algebraMap (ZMod p) k).comp (SectionFive.GoodPrime.residueFieldIso p).toRingHom).toAlgebra
  let ρ : k →ₐ[κ] Ω := IsAlgClosed.lift
  let : Algebra k Ω := ρ.toRingHom.toAlgebra
  have : IsScalarTower κ k Ω := IsScalarTower.of_algebraMap_eq fun a ↦ (ρ.commutes a).symm
  have : IsGalois k Ω := by
    let : Algebra.IsAlgebraic k Ω := Algebra.IsAlgebraic.tower_top (K := κ) k (A := Ω)
    exact ⟨⟩
  exact pointsOfDegree_finite_of_agreement_of_finitePencil («k» := k) f j hj p e
    (GaloisField.card p e hpos.ne') (primeResidue_card p) hpos S x hx hDistinct τ hτ hAgree d hd

set_option maxHeartbeats 1300000 in
/-- Theorem 1.1 for a smooth proper projective model over the localized integers. -/
theorem theorem11_of_projective_model
    (hProj : letI : X.Over (Spec (.of R)) := ⟨f⟩
      X.IsProjectiveOver R)
    (hpos : 0 < e)
    {ι : Type*} (S : Finset ι) (x : ι → (Spec (.of Ω) ⟶ primeGeometricFibre p f))
    (hx : ∀ l, x l ≫ primeGeometricStructure p f = 𝟙 _)
    (hDistinct : ∀ l ∈ S, ∀ t ∈ S, l ≠ t → x l (closedPoint Ω) ≠ x t (closedPoint Ω))
    (τ : primeGeometricFibre p f ⟶ primeGeometricFibre p f) [IsIso τ]
    (hτ : τ ≫ primeGeometricStructure p f = primeGeometricStructure p f)
    (hAgree : ∀ l ∈ S, x l ≫ τ = x l ≫ primeFrobenius p e f)
    (d : ℕ) (hd : (Real.sqrt (p ^ e : ℕ) + 1)^2 * (d : ℝ) < S.card) :
    (SporadicLifts.pointsOfDegree (pullback.fst (Spec.algebraMap R ℚ) f) d).Finite := by
  let : X.Over (Spec (.of R)) := ⟨f⟩
  let : X.IsProjectiveOver R := hProj
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of R)) := ‹SmoothOfRelativeDimension 1 f›
  have : GeometricallyIntegral (X ↘ Spec (.of R)) := ‹GeometricallyIntegral f›
  obtain ⟨j, hFinite, hOver⟩ :=
    GonalityDensity.exists_finite_to_projectiveLine_of_smooth_of_isProjectiveOver
      («R» := R) (X := X)
  exact pointsOfDegree_finite_of_agreement_at_prime p e f j hOver.comp_over hpos
    S x hx hDistinct τ hτ hAgree d hd

set_option maxHeartbeats 1300000 in
/-- The agreement lower bound in division form for every degree with infinitely many points. -/
theorem agreement_bound_le_of_infinite_points_of_degree
    (hProj : letI : X.Over (Spec (.of R)) := ⟨f⟩
      X.IsProjectiveOver R)
    (hpos : 0 < e)
    {ι : Type*} (S : Finset ι) (x : ι → (Spec (.of Ω) ⟶ primeGeometricFibre p f))
    (hx : ∀ l, x l ≫ primeGeometricStructure p f = 𝟙 _)
    (hDistinct : ∀ l ∈ S, ∀ t ∈ S, l ≠ t → x l (closedPoint Ω) ≠ x t (closedPoint Ω))
    (τ : primeGeometricFibre p f ⟶ primeGeometricFibre p f) [IsIso τ]
    (hτ : τ ≫ primeGeometricStructure p f = primeGeometricStructure p f)
    (hAgree : ∀ l ∈ S, x l ≫ τ = x l ≫ primeFrobenius p e f)
    (d : ℕ)
    (hInf : (SporadicLifts.pointsOfDegree (pullback.fst (Spec.algebraMap R ℚ) f) d).Infinite) :
    (S.card : ℝ) / (Real.sqrt (p ^ e : ℕ) + 1)^2 ≤ d := by
  have hpos' : 0 < (Real.sqrt (p ^ e : ℕ) + 1)^2 := by positivity
  apply (div_le_iff₀ hpos').2
  rw [mul_comm]
  exact le_of_not_gt (fun hd ↦ hInf.not_finite
    (theorem11_of_projective_model p e f hProj hpos S x hx hDistinct τ hτ hAgree d hd))

/-- The projective-model bound with the agreement set given directly as a finite
set of geometric points over the algebraic closure. -/
theorem density_bound_of_projective_good_reduction
    (hProj : letI : X.Over (Spec (.of R)) := ⟨f⟩
      X.IsProjectiveOver R)
    (he : 0 < e)
    (T : Finset {x : Spec (.of Ω) ⟶ primeGeometricFibre p f //
      x ≫ primeGeometricStructure p f = 𝟙 _})
    (τ : primeGeometricFibre p f ≅ primeGeometricFibre p f)
    (hτ : τ.hom ≫ primeGeometricStructure p f = primeGeometricStructure p f)
    (hAgree : ∀ x ∈ T, x.val ≫ τ.hom = x.val ≫ primeFrobenius p e f)
    (d : ℕ) (hInf : (SporadicLifts.pointsOfDegree (pullback.fst (Spec.algebraMap R ℚ) f) d).Infinite) :
    (T.card : ℝ) / (Real.sqrt (p ^ e : ℕ) + 1)^2 ≤ d := by
  apply agreement_bound_le_of_infinite_points_of_degree p e f hProj he T Subtype.val
    Subtype.property _ τ.hom hτ hAgree d hInf
  intro x _ y _ hxy h
  exact hxy ((pointEquivClosedPoint (primeGeometricStructure p f)).injective (Subtype.ext h))

/-- Theorem 1.1. On a curve over ℚ with a smooth proper geometrically integral
model at p, each degree occurring infinitely often is at least the number of
geometric Frobenius-agreement points divided by (√(p^e) + 1)². -/
theorem theorem11
    (he : 0 < e)
    (T : Finset {x : Spec (.of Ω) ⟶ primeGeometricFibre p f //
      x ≫ primeGeometricStructure p f = 𝟙 _})
    (τ : primeGeometricFibre p f ≅ primeGeometricFibre p f)
    (hτ : τ.hom ≫ primeGeometricStructure p f = primeGeometricStructure p f)
    (hAgree : ∀ x ∈ T, x.val ≫ τ.hom = x.val ≫ primeFrobenius p e f)
    (d : ℕ) (hInf : (SporadicLifts.pointsOfDegree (pullback.fst (Spec.algebraMap R ℚ) f) d).Infinite) :
    (T.card : ℝ) / (Real.sqrt (p ^ e : ℕ) + 1)^2 ≤ d := by
  let _ : X.Over (Spec (.of R)) := ⟨f⟩
  have : IsProper (X ↘ Spec (.of R)) := ‹IsProper f›
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of R)) := ‹SmoothOfRelativeDimension 1 f›
  have : GeometricallyIntegral (X ↘ Spec (.of R)) := ‹GeometricallyIntegral f›
  exact density_bound_of_projective_good_reduction p e f isProjectiveOver_goodModel
    he T τ hτ hAgree d hInf

end ResidueExtension

#print axioms theorem11
#print axioms density_bound_of_projective_good_reduction
#print axioms pointsOfDegree_finite_of_agreement_at_prime
#print axioms theorem11_of_projective_model
#print axioms agreement_bound_le_of_infinite_points_of_degree

end
end Theorem11
