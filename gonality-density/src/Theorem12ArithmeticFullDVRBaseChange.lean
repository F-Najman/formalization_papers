import Theorem12ArithmeticFullStrictHensel
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic

/-! Full level over a finite extension of the arithmetic fraction field. -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open IgusaPrincipalMass

namespace TheoremTwelve.ArithmeticFull
noncomputable section

universe u

variable (R L : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianRing R (maximalIdeal R)] [Field L] [Algebra (FractionRing R) L] [Algebra R L]
  [IsScalarTower R (FractionRing R) L] [FiniteDimensional (FractionRing R) L]

abbrev ExtensionDVR := integralClosure R L

instance extensionDVR_isDVR : IsDiscreteValuationRing (ExtensionDVR R L) :=
  TauCeti.integralClosure.isDiscreteValuationRing_fractionRing R L

instance extensionDVR_isFractionRing : IsFractionRing (ExtensionDVR R L) L :=
  IsIntegralClosure.isFractionRing_of_finite_extension R (FractionRing R) L _

instance extensionDVR_isLocalHom : IsLocalHom (algebraMap R (ExtensionDVR R L)) :=
  (show (algebraMap R (ExtensionDVR R L)).IsIntegral from
    fun s ↦ Algebra.IsIntegral.isIntegral s).isLocalHom
      (algebraMap_injective_of_field_isFractionRing R (ExtensionDVR R L) (FractionRing R) L)

instance extensionResidue_isIntegral :
    Algebra.IsIntegral (ResidueField R) (ResidueField (ExtensionDVR R L)) := by
  let S := ExtensionDVR R L
  let _ : IsScalarTower R (ResidueField R) (ResidueField S) := .of_algebraMap_eq fun r ↦ by
    change residue S (algebraMap R S r) = algebraMap (ResidueField R) (ResidueField S) (residue R r)
    rfl
  let _ : Algebra.IsIntegral R (ResidueField S) :=
    .of_surjective (IsScalarTower.toAlgHom R S (ResidueField S)) residue_surjective
  exact Algebra.IsIntegral.tower_top (R := R)

variable [IsAlgClosed (ResidueField R)]

/-- Finite extensions of the arithmetic generic field keep the same residue field. -/
def extensionResidueIso : ResidueField R ≃+* ResidueField (ExtensionDVR R L) :=
  RingEquiv.ofBijective (algebraMap (ResidueField R) (ResidueField (ExtensionDVR R L)))
    IsAlgClosed.algebraMap_bijective_of_isIntegral

instance extensionResidue_algClosed : IsAlgClosed (ResidueField (ExtensionDVR R L)) :=
  IsAlgClosed.of_ringEquiv _ _ (extensionResidueIso R L)

instance extensionResidue_charP (p : ℕ) [CharP (ResidueField R) p] :
    CharP (ResidueField (ExtensionDVR R L)) p :=
  charP_of_injective_ringHom (extensionResidueIso R L).toRingHom.injective p

variable (N : ℕ) [NeZero N] (hN : IsUnit (N : R))

abbrev extensionLevel := affineLevel_nonzero N (by
  simpa only [map_natCast] using hN.map (algebraMap R (ExtensionDVR R L)))

abbrev extensionFamily (h4 : 4 ≤ N) : EllObj (Spec (.of (ExtensionDVR R L))) :=
  family N (extensionLevel R L N hN) ((by decide : 3 ≤ 4).trans h4)

instance extensionFamily_smooth (h4 : 4 ≤ N) :
    SmoothOfRelativeDimension 1 (extensionFamily R L N hN h4).structureMap :=
  smooth_family N (extensionLevel R L N hN) h4

instance extensionFamily_affine (h4 : 4 ≤ N) :
    IsAffine (extensionFamily R L N hN h4).base :=
  affine_family N (extensionLevel R L N hN) h4

def extensionGenericIso (h4 : 4 ≤ N) :
    pullback (extensionFamily R L N hN h4).structureMap
      (Spec.algebraMap (ExtensionDVR R L) L) ≅
      fullLevelScheme L N :=
  fieldIso N (extensionLevel R L N hN) _
    ((show IsUnit (N : L) by simpa only [map_natCast] using hN.map (algebraMap R L)).ne_zero)
    ((by decide : 3 ≤ 4).trans h4)

def extensionSpecialIso (h4 : 4 ≤ N) :
    pullback (extensionFamily R L N hN h4).structureMap
      (Spec.map (CommRingCat.ofHom (residue (ExtensionDVR R L)))) ≅
      fullLevelScheme (ResidueField (ExtensionDVR R L)) N :=
  fieldIso N (extensionLevel R L N hN) _
    ((show IsUnit (N : ResidueField (ExtensionDVR R L)) by
      simpa only [map_natCast] using hN.map (algebraMap R (ResidueField (ExtensionDVR R L)))).ne_zero)
    ((by decide : 3 ≤ 4).trans h4)

#print axioms extensionDVR_isDVR
#print axioms extensionDVR_isFractionRing
#print axioms extensionResidueIso
#print axioms extensionGenericIso
#print axioms extensionSpecialIso

end
end TheoremTwelve.ArithmeticFull
