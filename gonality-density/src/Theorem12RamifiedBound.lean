import Theorem12RamifiedSpecialChart
import Theorem12ClopenSpecialization
import Theorem12GenericTower

/-! # The principal-level estimate after finite extension of the generic coefficients -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry TheoremTwelve.ArithmeticFull
open Theorem12.OpenSpecialization
namespace Theorem12
noncomputable section

variable (R L : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [IsAlgClosed (ResidueField R)] {p : ℕ} [Fact p.Prime]
  [CharP (ResidueField R) p] [Field L] [Algebra (FractionRing R) L] [Algebra R L]
  [IsScalarTower R (FractionRing R) L] [FiniteDimensional (FractionRing R) L]
  (N : ℕ) [NeZero N] (hu : IsUnit (N : R)) (h4 : 4 ≤ N)

local notation "Kg" => FractionRing R
local notation "f" => EllObj.structureMap (arithmeticFamily R N hu h4)
variable (x : (arithmeticFamily R N hu h4).base)
local notation "a" => totalStructure f x
local notation "C" => genericFiber R Kg a

omit [HenselianLocalRing R] [IsAlgClosed (ResidueField R)] [CharP (ResidueField R) p]
  [FiniteDimensional (FractionRing R) L] in
private theorem principal_bound_over_trait
    (S : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R S] [Algebra S L] [IsFractionRing S L] [IsScalarTower R S L]
    [IsAlgClosed (ResidueField S)] [CharP (ResidueField S) p]
    (s : Spec (.of R) ⟶ totalComponent f x) (hs : s ≫ a = 𝟙 _)
    (hgi : GeometricallyIntegral (C).hom) :
    letI : (C).left.Over (Spec (.of Kg)) := ⟨(C).hom⟩
    letI : GeometricallyIntegral ((C).left ↘ Spec (.of Kg)) := hgi
    (p-1)*modularIndex (CongruenceSubgroup.Gamma N) ≤
      12*(p^2+1)*gonality L (extendConstants (k := Kg) (C).left L).functionField := by
  let _ : (C).left.Over (Spec (.of Kg)) := ⟨(C).hom⟩
  let _ : GeometricallyIntegral ((C).left ↘ Spec (.of Kg)) := hgi
  let g := ramifiedComponentStructure R S N hu h4 x
  have ha : SmoothOfRelativeDimension 1 a :=
    inferInstanceAs (SmoothOfRelativeDimension (0+1) (totalInclusion f x ≫ f))
  have hg : SmoothOfRelativeDimension 1 g :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd a (Spec.algebraMap R S)))
  have : IsAffine (genericFiber R S a).left :=
    inferInstanceAs (IsAffine (pullback a (Spec.algebraMap R S)))
  have hi : IsIntegral (genericFiber Kg L (C).hom).left :=
    extendConstants_isIntegral (k := Kg) (C).left L
  let e := genericComparisonIso (S := S) (K := Kg) (L := L) a
  have hL : IsIntegral (genericFiber S L g).left := IsIntegral.of_isIso e.inv
  obtain ⟨hQ,hEq⟩ := fibreGonality_fractionRing L g
  let _ : IsIntegral (pullback g (Spec.algebraMap S (FractionRing S))) := hQ
  let j := ramifiedSpecialInclusion R S N hu h4 x
  have hsp := principal_bound_of_clopen_special (p := p) g h4 (ramifiedResidueLevel_ne_zero R S N hu)
    j (ramifiedSpecialInclusion_over R S N hu h4 x)
    (ramifiedSpecial_nonempty_of_section R S N hu h4 x s hs).some
  change _ ≤ 12*(p^2+1)*fibreGonality (FractionRing S) g at hsp
  change _ ≤ 12*(p^2+1)*fibreGonality L (C).hom
  rw [hEq] at hsp
  exact hsp.trans_eq (congrArg (12*(p^2+1)* ·)
    (fibreGonality_genericComparison (S := S) (K := Kg) (L := L) a).symm)

/-- The supersingular bound holds over every finite extension of the generic constants of
the chosen henselian arithmetic component. -/
theorem gonality_finite_principal_bound
    (s : Spec (.of R) ⟶ totalComponent f x) (hs : s ≫ a = 𝟙 _)
    (hgi : GeometricallyIntegral (C).hom) :
    letI : (C).left.Over (Spec (.of Kg)) := ⟨(C).hom⟩
    letI : GeometricallyIntegral ((C).left ↘ Spec (.of Kg)) := hgi
    (p-1)*modularIndex (CongruenceSubgroup.Gamma N) ≤
      12*(p^2+1)*gonality L (extendConstants (k := Kg) (C).left L).functionField :=
  principal_bound_over_trait R L N hu h4 x (ExtensionDVR R L) s hs hgi

#print axioms gonality_finite_principal_bound
end
end Theorem12
