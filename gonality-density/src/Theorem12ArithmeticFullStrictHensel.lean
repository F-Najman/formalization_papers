import Theorem12ArithmeticFullFamily
import TauCeti.RingTheory.StrictHenselization.DiscreteValuationRing
import TauCeti.RingTheory.StrictHenselization.ResidueField

/-! A good-prime arithmetic base with algebraically closed residue field. -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open SectionFive.GoodPrime IgusaPrincipalMass

namespace TheoremTwelve.ArithmeticFull
noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev geometricResidue := AlgebraicClosure (ResidueField (DVR p))

instance geometricResidue_charP : CharP (geometricResidue p) p :=
  charP_of_injective_ringHom
    (((algebraMap (ResidueField (DVR p)) (geometricResidue p)).comp
      (residueFieldIso p).symm.toRingHom).injective) p

private instance localResidueAlgebra :
    IsLocalHom (algebraMap (DVR p) (geometricResidue p)) := by
  rw [IsScalarTower.algebraMap_eq (DVR p) (ResidueField (DVR p)) (geometricResidue p)]
  infer_instance

abbrev StrictDVR : Type := ↑(StrictHenselization.algebra (DVR p) (geometricResidue p))

instance strictDVR_dvr : IsDiscreteValuationRing (StrictDVR p) := inferInstance

/-- The residue field of the strict henselization gives the geometric special fibre. -/
def geometricResidueIso : ResidueField (StrictDVR p) ≃+* geometricResidue p :=
  (StrictHenselization.residueFieldEquiv (DVR p) (geometricResidue p)).toRingEquiv

instance strictDVR_charZero : CharZero (StrictDVR p) :=
  charZero_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective (DVR p) (StrictDVR p))

/-- The exact residue field of the arithmetic base is algebraically closed. -/
instance strictDVR_residue_algClosed : IsAlgClosed (ResidueField (StrictDVR p)) :=
  IsAlgClosed.of_ringEquiv _ _ (geometricResidueIso p).symm

instance strictDVR_residue_charP : CharP (ResidueField (StrictDVR p)) p :=
  charP_of_injective_ringHom (geometricResidueIso p).symm.toRingHom.injective p

variable (N : ℕ) [NeZero N] (hp : ¬ p ∣ N)

include hp in
omit [NeZero N] in
theorem strictDVR_levelUnit : IsUnit (N : StrictDVR p) := by
  apply (residue_ne_zero_iff_isUnit (N : StrictDVR p)).mp
  rw [map_natCast]
  exact (not_congr (CharP.cast_eq_zero_iff (ResidueField (StrictDVR p)) p N)).mpr hp

abbrev strictLevel := affineLevel_nonzero N (strictDVR_levelUnit p N hp)

/-- The tame fine full-level family over the strictly henselian arithmetic base. -/
abbrev strictFamily (h4 : 4 ≤ N) : EllObj (Spec (.of (StrictDVR p))) :=
  family N (strictLevel p N hp) ((by decide : 3 ≤ 4).trans h4)

instance strictFamily_smooth (h4 : 4 ≤ N) :
    SmoothOfRelativeDimension 1 (strictFamily p N hp h4).structureMap :=
  smooth_family N (strictLevel p N hp) h4

instance strictFamily_affine (h4 : 4 ≤ N) : IsAffine (strictFamily p N hp h4).base :=
  affine_family N (strictLevel p N hp) h4

/-- The exact closed fibre of the strict arithmetic trait is the geometric full-level scheme. -/
def strictSpecialIso (h4 : 4 ≤ N) :
    pullback (strictFamily p N hp h4).structureMap
      (Spec.map (CommRingCat.ofHom (residue (StrictDVR p)))) ≅
      fullLevelScheme (ResidueField (StrictDVR p)) N :=
  fieldIso N (strictLevel p N hp) _ ((not_congr (CharP.cast_eq_zero_iff
    (ResidueField (StrictDVR p)) p N)).mpr hp) ((by decide : 3 ≤ 4).trans h4)

@[reassoc]
theorem strictSpecialIso_over (h4 : 4 ≤ N) :
    (strictSpecialIso p N hp h4).hom ≫ (fullLevelSchemeOver (ResidueField (StrictDVR p)) N
      ((not_congr (CharP.cast_eq_zero_iff (ResidueField (StrictDVR p)) p N)).mpr hp)
      ((by decide : 3 ≤ 4).trans h4)).hom = pullback.snd _ _ :=
  fieldIso_over N (strictLevel p N hp) _ _ _

#print axioms strictDVR_dvr
#print axioms strictDVR_charZero
#print axioms strictDVR_residue_algClosed
#print axioms strictSpecialIso
#print axioms strictSpecialIso_over

end
end TheoremTwelve.ArithmeticFull
