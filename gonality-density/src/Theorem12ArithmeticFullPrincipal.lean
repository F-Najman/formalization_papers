import Theorem12ArithmeticFullOpenSpecialization
import Theorem12GeometricReduction

/-! The principal-level gonality bound for the arithmetic generic component. -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open IgusaMarkedTower IgusaFullLevelUniversal IgusaPrincipalMass

namespace TheoremTwelve.ArithmeticFull
noncomputable section

variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (N : ℕ) [NeZero N] (hu : IsUnit (N : R)) (h4 : 4 ≤ N)

abbrev residueConstants := (maximalIdeal R).ResidueField

instance residueConstants_algClosed [IsAlgClosed (ResidueField R)] :
    IsAlgClosed (residueConstants R) :=
  IsAlgClosed.of_ringEquiv _ _
    (TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv R).symm.toRingEquiv

instance residueConstants_charP (p : ℕ) [CharP (ResidueField R) p] :
    CharP (residueConstants R) p :=
  charP_of_injective_ringHom
    (TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv R).symm.toRingHom.injective p

abbrev arithmeticFamily :=
  family N (affineLevel_nonzero N hu) ((by decide : 3 ≤ 4).trans h4)

instance arithmeticFamily_affine : IsAffine (arithmeticFamily R N hu h4).base :=
  affine_family N (affineLevel_nonzero N hu) h4

instance arithmeticFamily_relativeDimension :
    SmoothOfRelativeDimension 1 (arithmeticFamily R N hu h4).structureMap :=
  smooth_family N (affineLevel_nonzero N hu) h4

instance arithmeticFamily_smooth : Smooth (arithmeticFamily R N hu h4).structureMap :=
  SmoothOfRelativeDimension.smooth 1 _

variable {p : ℕ} [Fact p.Prime] [IsAlgClosed (ResidueField R)] [CharP (ResidueField R) p]

local notation "k" => residueConstants R
local notation "t" => Spec.algebraMap R k
local notation "f" => EllObj.structureMap (arithmeticFamily R N hu h4)

include hu h4 in
/-- The arithmetic special fibre has a supersingular marking. -/
theorem arithmeticMark_nonempty : Nonempty (Mark k p N) := by
  have hn : (N : k) ≠ 0 :=
    (show IsUnit (N : k) by simpa only [map_natCast] using hu.map (algebraMap R k)).ne_zero
  obtain ⟨x, _⟩ := IgusaAllTame.exists_diagonalOrbit (p := p) hn h4
  obtain ⟨T, _⟩ := IgusaAllTame.exists_mark_on_component (p := p) hn
    ((by decide : 3 ≤ 4).trans h4) x
  exact ⟨T⟩

variable (T : Mark (residueConstants R) p N)

private abbrev specialIso :=
  fieldIso N (affineLevel_nonzero N hu) t T.tame T.fine

/-- The arithmetic special fibre contains each supplied geometric principal component. -/
abbrev specialOpen : T.base ⟶ pullback f t :=
  T.inclusion ≫ (specialIso R N hu T).inv

set_option maxHeartbeats 800000 in
theorem specialOpen_over :
    specialOpen R N hu h4 T ≫ pullback.snd f t = T.baseMap := by
  let e := specialIso R N hu T
  let m : fullLevelScheme k N ⟶ Spec (.of k) := (fullLevelSchemeOver k N T.tame T.fine).hom
  have he : e.hom ≫ m = pullback.snd f t :=
    fieldIso_over N (affineLevel_nonzero N hu) t T.tame T.fine
  have hinv : e.inv ≫ pullback.snd f t = m :=
    (congrArg (e.inv ≫ ·) he.symm).trans (e.inv_hom_id_assoc m)
  exact (Category.assoc T.inclusion e.inv _).trans (congrArg (T.inclusion ≫ ·) hinv)

variable (y : T.base)

abbrev arithmeticCenter :=
  componentCenter f t (specialOpen R N hu h4 T) y

abbrev arithmeticPrincipalStructure :=
  totalStructure f (arithmeticCenter R N hu h4 T y)

instance arithmeticPrincipal_relativeDimension :
    SmoothOfRelativeDimension 1 (arithmeticPrincipalStructure R N hu h4 T y) :=
  inferInstanceAs (SmoothOfRelativeDimension (0 + 1)
    (totalInclusion f (arithmeticCenter R N hu h4 T y) ≫ f))

omit [Fact p.Prime] [IsAlgClosed (ResidueField R)] [CharP (ResidueField R) p] in
/-- The selected arithmetic component meets the exact special fibre over the local residue field. -/
theorem arithmeticPrincipal_special_nonempty :
    Nonempty (↑(pullback (arithmeticPrincipalStructure R N hu h4 T y)
      (Spec.algebraMap R (ResidueField R)) : Scheme) : Type) := by
  let g := arithmeticPrincipalStructure R N hu h4 T y
  let j := specialOpen R N hu h4 T
  let q := liftIntoChangedComponent f t j y
  let u := Spec.map (CommRingCat.ofHom
    (TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv R).symm.toRingHom)
  have hu' : u ≫ Spec.algebraMap R (ResidueField R) = t := by
    unfold u Spec.algebraMap
    rw [← Spec.map_comp, Spec.map_inj]
    ext a
    exact (TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv R).symm.commutes a
  let l : pullback g t ⟶ pullback g (Spec.algebraMap R (ResidueField R)) :=
    pullback.lift (pullback.fst g t) (pullback.snd g t ≫ u)
      (by rw [Category.assoc, hu']; exact pullback.condition)
  exact ⟨l (q y)⟩

/-- The fraction field of the connected arithmetic component through the reduction marking
satisfies the supersingular principal-level bound. -/
theorem arithmeticPrincipal_generic_bound :
    let S := genericFiber R (FractionRing R) (arithmeticPrincipalStructure R N hu h4 T y)
    letI : S.left.Over (Spec (.of (FractionRing R))) := ⟨S.hom⟩
    (p - 1) * Theorem12.modularIndex (CongruenceSubgroup.Gamma N) ≤
      12 * (p^2 + 1) * gonality (FractionRing R) S.left.functionField := by
  let j := specialOpen R N hu h4 T
  let i := liftIntoChangedComponent f t j y
  have hi : i ≫ pullback.snd _ _ = T.baseMap :=
    (liftIntoChangedComponent_over f t j y).trans (specialOpen_over R N hu h4 T)
  let g := arithmeticPrincipalStructure R N hu h4 T y
  let _ : IsIntegral (pullback g (Spec.algebraMap R (FractionRing R))) :=
    genericTotalComponent_integral f (arithmeticCenter R N hu h4 T y)
  have hg := smoothAffine_generic_gonality_ge g
    i hi T.base_oneVariable
  exact (Theorem12.principal_geometric_gonality T).trans (Nat.mul_le_mul_left _ hg)

#print axioms arithmeticMark_nonempty
#print axioms arithmeticPrincipal_special_nonempty
#print axioms arithmeticPrincipal_generic_bound

end
end TheoremTwelve.ArithmeticFull
