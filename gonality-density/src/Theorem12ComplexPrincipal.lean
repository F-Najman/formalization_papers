import Theorem12Statements
import Theorem12WittComplex
import Theorem12HenselianComponent
import Theorem12ArithmeticComplexComparison
import Theorem12RamifiedBound

/-! The complex principal-level bound at every good prime. -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open GonalityDensity IgusaPrincipalMass IgusaMarkedTower
open TheoremTwelve.ArithmeticFull Theorem12.OpenSpecialization

namespace Theorem12
noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem complexPrincipal_of_model
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [IsAlgClosed (ResidueField R)] {p : ℕ} [Fact p.Prime] [CharP (ResidueField R) p]
    [CharZero (FractionRing R)] [Algebra (FractionRing R) ℂ]
    [Algebra.IsAlgebraic (FractionRing R) ℂ]
    (N : ℕ) [NeZero N] (hu : IsUnit (N : R)) (h4 : 4 ≤ N) (z : fullLevelScheme ℂ N) :
    (p - 1) * modularIndex (CongruenceSubgroup.Gamma N) ≤
      12 * (p^2 + 1) * gonality ℂ (complexPrincipalComponent h4 z).functionField := by
  let Kg := FractionRing R
  let _ : Algebra R ℂ := Algebra.compHom ℂ (algebraMap R Kg)
  let _ : IsScalarTower R Kg ℂ := .of_algebraMap_eq fun _ ↦ rfl
  let X := arithmeticFamily R N hu h4
  let f := X.structureMap
  let _ : Smooth f := arithmeticFamily_smooth R N hu h4
  obtain ⟨T⟩ := arithmeticMark_nonempty R N hu h4 (p := p)
  let y : T.base := genericPoint T.base
  let x := arithmeticCenter R N hu h4 T y
  let a := totalStructure f x
  let _ : Nonempty (↑(pullback a (Spec.algebraMap R (ResidueField R)) : Scheme) : Type) :=
    arithmeticPrincipal_special_nonempty R N hu h4 T y
  obtain ⟨s, hs⟩ := section_of_component_meeting_special f x
  let C := genericFiber R Kg a
  let _ : C.left.Over (Spec (.of Kg)) := ⟨C.hom⟩
  let _ : IsIntegral C.left := genericTotalComponent_integral f x
  have hgi : GeometricallyIntegral C.hom := genericComponent_geometricallyIntegral f x
  let _ : GeometricallyIntegral C.hom := hgi
  let _ : GeometricallyIntegral (C.left ↘ Spec (.of Kg)) := hgi
  let _ : SmoothOfRelativeDimension 1 a := arithmeticPrincipal_relativeDimension R N hu h4 T y
  let _ : SmoothOfRelativeDimension 1 C.hom :=
    MorphismProperty.of_isPullback (isPullback_genericFiber R Kg a)
      (inferInstanceAs (SmoothOfRelativeDimension 1 a))
  let _ : LocallyOfFiniteType (C.left ↘ Spec (.of Kg)) :=
    inferInstanceAs (LocallyOfFiniteType C.hom)
  have hfun : IsFunctionField Kg C.left.functionField :=
    (isFunctionField_functionField_iff Kg).mpr
      (by exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension C.hom)
  let B : IntermediateField Kg ℂ := ⊥
  let eB : B ≃ₐ[Kg] Kg := IntermediateField.botEquiv Kg ℂ
  let _ : FiniteDimensional Kg B := FiniteDimensional.of_injective eB.toLinearMap eB.injective
  obtain ⟨L, _, hL, hgon⟩ := exists_finite_extendConstants_gonality_eq C.left ℂ hfun B
  let _ : FiniteDimensional Kg L := hL
  let _ : Algebra R L := Algebra.compHom L (algebraMap R Kg)
  let _ : IsScalarTower R Kg L := .of_algebraMap_eq fun _ ↦ rfl
  have hfin := gonality_finite_principal_bound R L (p := p) N hu h4 x s hs hgi
  have hc := arithmeticGeneric_extendConstants_complex_gonality_eq R N hu h4 x hgi z
  have he : gonality L (extendConstants (k := Kg) C.left L).functionField =
      gonality ℂ (complexPrincipalComponent h4 z).functionField := hgon.trans hc
  change _ ≤ 12 * (p^2 + 1) * gonality L (extendConstants (k := Kg) C.left L).functionField at hfin
  exact hfin.trans_eq (congrArg (12 * (p^2 + 1) * ·) he)

/-- The supersingular gonality estimate holds on every complex principal component
at every prime away from its level. -/
theorem complexPrincipalBound (p : ℕ) [Fact p.Prime] : ComplexPrincipalBound p := by
  intro N _ h4 hpN z
  let W := geometricWittDVR p
  let Kg := FractionRing W
  let _ : HenselianLocalRing W := henselianLocalRing_wittVector p (AlgebraicClosure (ZMod p))
  let e := wittVectorResidueFieldRingEquiv p (AlgebraicClosure (ZMod p))
  let _ : IsAlgClosed (ResidueField W) := IsAlgClosed.of_ringEquiv _ _ e.symm
  let _ : CharP (ResidueField W) p := charP_of_injective_ringHom e.symm.toRingHom.injective p
  let _ : CharZero W := geometricWitt_charZero p
  let _ : CharZero Kg := charZero_of_injective_algebraMap (IsFractionRing.injective W Kg)
  obtain ⟨A, hA⟩ := exists_geometricWitt_complexAlgebra p
  let _ : Algebra Kg ℂ := A
  let _ : Algebra.IsAlgebraic Kg ℂ := hA
  have hu : IsUnit (N : W) :=
    isUnit_natCast_geometricWittDVR p N ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpN)
  exact complexPrincipal_of_model W (p := p) N hu h4 z

#print axioms complexPrincipalBound

end
end Theorem12
