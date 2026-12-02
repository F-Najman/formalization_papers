import SectionFiveDVRArithmetic
import GeometricGonalitySpecialization
import Theorem12ConstantField

/-! # Arithmetic specialization of low-degree points at a prime of good reduction -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity GonalitySpecialization

namespace Theorem11

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

local notation "S" => Spec (CommRingCat.of R)
local notation "κ" => ResidueField R
local notation "Ω" => AlgebraicClosure κ

private theorem closedField_factors {K : Type} [Field K] [IsAlgClosed K]
    (g : Spec (.of K) ⟶ S) (hg : g default = closedPoint R) :
    ∃ a : Spec (.of K) ⟶ Spec (.of Ω),
      a ≫ SectionFive.residueExtensionBase (R := R) (k := Ω) = g := by
  obtain ⟨b, rfl⟩ := Spec.map_surjective g
  have hb : PrimeSpectrum.comap b.hom (default : Spec (.of K)) = closedPoint R :=
    (Spec.map_apply (f := b) _).symm.trans hg
  rw [show (default : Spec (.of K)) = (⊥ : PrimeSpectrum K) from Subsingleton.elim _ _] at hb
  have hker : RingHom.ker b.hom = maximalIdeal R := congrArg PrimeSpectrum.asIdeal hb
  let c : κ →+* K := Ideal.Quotient.lift (maximalIdeal R) b.hom hker.ge
  let : Algebra κ K := c.toAlgebra
  let : Module.IsTorsionFree κ K := Module.IsTorsionFree.of_smul_eq_zero (by
    intro a b hab
    exact mul_eq_zero.mp hab |>.imp (fun h ↦ (algebraMap κ K).injective (h.trans (map_zero _).symm)) id)
  let e : Ω →ₐ[κ] K := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom e.toRingHom), ?_⟩
  change Spec.map _ ≫ (Spec.map _ ≫ Spec.map _) = Spec.map b
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext x
  exact e.commutes (algebraMap R κ x)

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]

set_option maxHeartbeats 1300000 in
/-- For a good model finite over the projective line, a gonality bound on the geometric
closed fibre applies to every field-valued fibre. -/
theorem degree_lt_gonality_of_geometricSpecial
    (j : X ⟶ projectiveLine R) [IsFinite j] (hj : j ≫ (projectiveLine R ↘ S) = f)
    (d : ℕ)
    (hd : d < fieldMorphismGonality
      (pullback.fst (SectionFive.residueExtensionBase (R := R) (k := Ω)) f))
    {K : Type} [Field K] (g : Spec (.of K) ⟶ S) :
    d < fieldMorphismGonality (pullback.fst g f) := by
  let : X.Over S := ⟨f⟩
  have : j.IsOver S := ⟨hj⟩
  have : IsProper (X ↘ S) := inferInstanceAs (IsProper f)
  have : SmoothOfRelativeDimension 1 (X ↘ S) := inferInstanceAs (SmoothOfRelativeDimension 1 f)
  have : GeometricallyIntegral (X ↘ S) := inferInstanceAs (GeometricallyIntegral f)
  change d < fieldMorphismGonality (pullback.fst g (X ↘ S))
  apply degree_lt_gonality_of_properDivisors_of_closedPoint j d _ _ g
  · intro n _
    clear hd g
    subst f
    exact ⟨finiteToProjectiveDegreeDivisorScheme R j n, inferInstance,
      ⟨finiteToProjectiveDegreeDivisorSchemeRepresentableBy R j n⟩⟩
  · intro L _ _ w hw
    obtain ⟨a, ha⟩ := closedField_factors w hw
    let s := SectionFive.residueExtensionBase (R := R) (k := Ω)
    let Y := pullback s f
    let q := pullback.fst s f
    let : Y.Over (Spec (.of Ω)) := ⟨q⟩
    have : IsProper (Y ↘ Spec (.of Ω)) := inferInstanceAs (IsProper q)
    have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of Ω)) :=
      inferInstanceAs (SmoothOfRelativeDimension 1 q)
    have : GeometricallyIntegral (Y ↘ Spec (.of Ω)) :=
      inferInstanceAs (GeometricallyIntegral q)
    change d < fieldMorphismGonality (pullback.fst w f)
    rw [← ha, ← fieldMorphismGonality_eq_of_isoOver (pullbackRightPullbackFstIso s f a)
      (pullbackRightPullbackFstIso_hom_fst s f a)]
    exact (Theorem12.gonality_constant_extension_of_smoothProper (C := Y) a).symm ▸ hd

variable [Algebra R ℚ] [IsFractionRing R ℚ] [PerfectField (ResidueField R)]

set_option maxHeartbeats 950000 in
/-- An infinity of fixed-degree points on the rational fibre of a pointed good model
produces a varying family over every residue field extension, provided the degree is
below the gonality of the geometric closed fibre. -/
theorem varyingResidueDivisorFamily_of_infinite
    (j : X ⟶ projectiveLine R) [IsFinite j] (hj : j ≫ (projectiveLine R ↘ S) = f)
    (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S)
    (d : ℕ)
    (hd : d < fieldMorphismGonality
      (pullback.fst (SectionFive.residueExtensionBase (R := R) (k := Ω)) f))
    (hInf : (SporadicLifts.pointsOfDegree (pullback.fst (Spec.algebraMap R ℚ) f) d).Infinite)
    {k : Type} [Field k] [Algebra κ k] :
    SectionFive.HasVaryingResidueDivisorFamily
      (pullback.fst (SectionFive.residueExtensionBase (R := R) (k := k)) f) d :=
  SectionFive.hasVaryingResidueDivisorFamily_of_infinite f j hj σ hσ d
    (fun g ↦ degree_lt_gonality_of_geometricSpecial f j hj d hd g) hInf

#print axioms degree_lt_gonality_of_geometricSpecial
#print axioms varyingResidueDivisorFamily_of_infinite

end
end Theorem11
