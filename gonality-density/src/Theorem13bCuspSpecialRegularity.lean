import Theorem13bCuspCompletedArithmetic
import Theorem13bCuspFormalReduction
import Theorem13bCuspInfinityNormal
import Theorem13bCuspStrictCoefficients
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent

/-! Regularity of the arithmetic full-level special fibre at points above j-infinity. -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry Polynomial SectionFive.GoodPrime
open NajmanSupersingular.YOneModel TheoremTwelve.ArithmeticFull
open scoped PowerSeries TensorProduct

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (hg : ¬ p ∣ N) (hl : 4 ≤ N)

local notation "R" => DVR p
local notation "C" => StrictDVR p
local notation "k" => IsLocalRing.ResidueField C
local notation "κ" => IsLocalRing.ResidueField R
local notation "A" => C⟦X⟧

local instance : Algebra κ k :=
  (IsLocalRing.ResidueField.map (algebraMap R C)).toAlgebra
local instance : IsScalarTower R κ k :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    change IsLocalRing.residue C (algebraMap R C x) =
      IsLocalRing.ResidueField.map (algebraMap R C) (IsLocalRing.residue R x)
    rw [IsLocalRing.ResidueField.map_residue]

private def reducedFormalReciprocalJ : κ[X] →+* k⟦X⟧ :=
  ((tateReciprocalJCoordinate k).substAlgEquiv.toRingHom.comp
    Polynomial.coeToPowerSeries.ringHom).comp (Polynomial.mapRingHom (algebraMap κ k))

private abbrev residueCoefficients : Spec (.of κ[X]) ⟶ Spec (.of R[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (IsLocalRing.residue R)))

private abbrev specialFormalJ : Spec (.of k⟦X⟧) ⟶ Spec (.of κ[X]) :=
  Spec.map (CommRingCat.ofHom (reducedFormalReciprocalJ p))

private abbrev reduceDisk : Spec (.of k⟦X⟧) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (cuspCoefficientReduction C))

private theorem substReciprocal_constant (L : Type) [CommRing L] (a : L) :
    (tateReciprocalJCoordinate L).substAlgEquiv (PowerSeries.C a) = PowerSeries.C a := by
  rw [PowerSeries.C_eq_algebraMap, AlgEquiv.commutes]

private theorem specialFormalJ_comm :
    specialFormalJ p ≫ residueCoefficients p =
      reduceDisk p ≫ Spec.map (CommRingCat.ofHom (arithmeticTateReciprocalJ p C)) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro x
    change reducedFormalReciprocalJ p
      (Polynomial.mapRingHom (IsLocalRing.residue R) (Polynomial.C x)) =
        cuspCoefficientReduction C (arithmeticTateReciprocalJ p C (Polynomial.C x))
    rw [Polynomial.coe_mapRingHom, Polynomial.map_C]
    unfold reducedFormalReciprocalJ arithmeticTateReciprocalJ
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
    change (tateReciprocalJCoordinate k).substAlgEquiv
        (PowerSeries.C (algebraMap κ k (IsLocalRing.residue R x))) =
      PowerSeries.map (IsLocalRing.residue C)
        ((tateReciprocalJCoordinate C).substAlgEquiv (PowerSeries.C (algebraMap R C x)))
    rw [substReciprocal_constant, substReciprocal_constant, PowerSeries.map_C]
    exact congrArg PowerSeries.C (IsLocalRing.ResidueField.map_residue (algebraMap R C) x)
  · change reducedFormalReciprocalJ p (Polynomial.mapRingHom (IsLocalRing.residue R) Polynomial.X) =
      cuspCoefficientReduction C (arithmeticTateReciprocalJ p C Polynomial.X)
    rw [Polynomial.coe_mapRingHom, Polynomial.map_X]
    unfold reducedFormalReciprocalJ arithmeticTateReciprocalJ
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    change (tateReciprocalJCoordinate k).substAlgEquiv PowerSeries.X =
      PowerSeries.map (IsLocalRing.residue C)
        ((tateReciprocalJCoordinate C).substAlgEquiv PowerSeries.X)
    rw [map_tateReciprocalJCoordinate, PowerSeries.map_X]

/-- The arithmetic full-level special fibre restricted to the inverse-j affine chart. -/
abbrev arithmeticFullSpecialInfinity :=
  pullback (arithmeticFullInfinityStructure N p hg hl) (residueCoefficients p)

/-- The map to the inverse-j line of the actual arithmetic special fibre. -/
abbrev arithmeticFullSpecialInfinityStructure :
    arithmeticFullSpecialInfinity N p hg hl ⟶ Spec (.of κ[X]) := pullback.snd _ _

local notation "X" => arithmeticFullSpecialInfinity N p hg hl
local notation "v" => arithmeticFullSpecialInfinityStructure N p hg hl
local notation "F" => arithmeticFullTateFormal N p hg hl C
local notation "f" => arithmeticFullTateFormalStructure N p hg hl C
local notation "B" => ArithmeticFullTateFormalRing N p hg hl C
local notation "q" => arithmeticFullTateFormalParameter N p hg hl C
local notation "Q" => Localization.Away q
local notation "T" => pullback f (reduceDisk p)

attribute [local instance] arithmeticFullTateFormalBaseAlgebra
attribute [local instance] arithmeticFullTateFormalPunctureAlgebra
local instance : Algebra A k⟦X⟧ := (cuspCoefficientReduction C).toAlgebra

private theorem arithmeticFullFormalSpecial_regular
    (hClosed : IsIntegralClosure B A Q) : IsRegular T := by
  have : IsFinite f := arithmeticFullTateFormalStructure_finite N p hg hl C
  have : IsAffine F := isAffine_of_isAffineHom f
  have hf : f = (F).isoSpec.hom ≫ Spec.algebraMap A B := by
    change f = (F).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))
    have ha : CommRingCat.ofHom (algebraMap A B) = (Scheme.ΓSpecIso (.of A)).inv ≫ (f).appTop := rfl
    rw [Scheme.isoSpec_hom, ha, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  obtain ⟨e, _, _⟩ := Scheme.Hom.exists_pullback_isoSpec_tensorProduct f (reduceDisk p)
    (.of A) (.of k⟦X⟧) (.of B) (Iso.refl _) (F).isoSpec (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id] using hf)
    (by simp only [Iso.refl_hom, Category.comp_id]; rfl)
  let : Algebra (PrimeToLevelRing N) C := strictTateCoefficientAlgebra p N hg
  obtain ⟨ζ, hζ⟩ := strictDVR_exists_cyclotomic_root p N hg
  have hr : IsRegularRing (k⟦X⟧ ⊗[A] B) :=
    arithmeticFullTateFormal_specialRing_regular_of_integralClosure N p hg hl C hClosed rfl ζ hζ
  exact IsRegular.of_isOpenImmersion e.hom

private theorem arithmeticFullSpecialInfinity_formal_isPullback :
    ∃ a : T ⟶ X,
      IsPullback a (pullback.snd f (reduceDisk p)) v (specialFormalJ p) := by
  let h := (arithmeticFullInfinityStructure N p hg hl)
  let r := Spec.map (CommRingCat.ofHom (arithmeticTateReciprocalJ p C))
  let z := (fullProjectiveJ N p hg hl).fromNormalization
  let i := projectiveLine.polynomialChartι R 1
  have H := (IsPullback.of_hasPullback h r).paste_horiz (IsPullback.of_hasPullback z i)
  change IsPullback _ _ z (arithmeticTateFormalJ p C) at H
  let e := H.isoPullback
  let m := e.inv ≫ pullback.fst h r
  have K : IsPullback m f h r := by
    refine (IsPullback.of_hasPullback h r).of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ (by simp) (by simp)
    · simp [m]
    · simpa only [Iso.refl_hom, Category.comp_id] using H.isoPullback_hom_snd.symm
  have H' := (IsPullback.of_hasPullback f (reduceDisk p)).paste_horiz K
  rw [← specialFormalJ_comm p] at H'
  let H₀ := H'.of_right' (IsPullback.of_hasPullback h (residueCoefficients p))
  exact ⟨_, H₀⟩

private theorem specialFormalJ_flat : Flat (specialFormalJ p) :=
  Flat.SpecMap_iff.mpr (tateReciprocalPolynomial_flat κ k)

/-- The zero section of the inverse-j affine line in the special fibre. -/
def arithmeticSpecialInfinityPoint : Spec (.of κ) ⟶ Spec (.of κ[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : κ)))

private abbrev zeroFormalDisk : Spec (.of k) ⟶ Spec (.of k⟦X⟧) :=
  Spec.map (CommRingCat.ofHom PowerSeries.constantCoeff)

private theorem zeroFormalDisk_specialFormalJ :
    zeroFormalDisk p ≫ specialFormalJ p =
      Spec.algebraMap κ k ≫ arithmeticSpecialInfinityPoint p := by
  unfold zeroFormalDisk specialFormalJ arithmeticSpecialInfinityPoint
  change Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : k⟦X⟧ →+* k)) ≫
    Spec.map (CommRingCat.ofHom (reducedFormalReciprocalJ p)) =
    Spec.map (CommRingCat.ofHom (algebraMap κ k)) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change (PowerSeries.constantCoeff : k⟦X⟧ →+* k).comp (reducedFormalReciprocalJ p) =
    (algebraMap κ k).comp (Polynomial.evalRingHom 0)
  apply Polynomial.ringHom_ext' 
  · apply RingHom.ext
    intro x
    unfold reducedFormalReciprocalJ
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
    change PowerSeries.constantCoeff ((tateReciprocalJCoordinate k).substAlgEquiv
        (PowerSeries.C (algebraMap κ k x))) =
      algebraMap κ k (Polynomial.evalRingHom 0 (Polynomial.C x))
    rw [substReciprocal_constant, PowerSeries.constantCoeff_C]
    simp
  · unfold reducedFormalReciprocalJ
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    change PowerSeries.constantCoeff ((tateReciprocalJCoordinate k).substAlgEquiv PowerSeries.X) =
      algebraMap κ k (Polynomial.evalRingHom 0 Polynomial.X)
    rw [show (tateReciprocalJCoordinate k).substAlgEquiv PowerSeries.X =
      (tateReciprocalJCoordinate k).toPowerSeries from
        (tateReciprocalJCoordinate k).substAlgEquiv_X,
      (tateReciprocalJCoordinate k).constantCoeff_toPowerSeries]
    simp

/-- The special fibre of the actual arithmetic full-level compactification has regular stalks
at the points lying above j-infinity on its affine inverse-j chart. -/
theorem arithmeticFullSpecialInfinity_regular_stalk_of_integralClosure
    (hClosed : IsIntegralClosure B A Q) (y : X)
    (hy : v y ∈ Set.range (arithmeticSpecialInfinityPoint p)) :
    IsRegularLocalRing ((X).presheaf.stalk y) := by
  obtain ⟨a, pb⟩ := arithmeticFullSpecialInfinity_formal_isPullback N p hg hl
  have : Flat a := MorphismProperty.of_isPullback pb.flip (specialFormalJ_flat p)
  have : IsRegular T := arithmeticFullFormalSpecial_regular N p hg hl hClosed
  obtain ⟨y₀, hy₀⟩ := hy
  obtain ⟨x₀⟩ : Nonempty (Spec (.of k)) := inferInstance
  have h : specialFormalJ p (zeroFormalDisk p x₀) = v y := by
    rw [← Scheme.Hom.comp_apply, zeroFormalDisk_specialFormalJ, Scheme.Hom.comp_apply]
    exact (congrArg (arithmeticSpecialInfinityPoint p) (Subsingleton.elim _ y₀)).trans hy₀
  obtain ⟨x, hx, _⟩ := Scheme.exists_preimage_of_isPullback pb y (zeroFormalDisk p x₀) h.symm
  exact hx ▸ a.isRegularLocalRing_stalk_of_flat x

/-- The arithmetic full-level special-fibre stalk above inverse-j zero is regular. -/
theorem arithmeticFullSpecialInfinity_regular_stalk
    (y : arithmeticFullSpecialInfinity N p hg hl)
    (hy : arithmeticFullSpecialInfinityStructure N p hg hl y ∈
      Set.range (arithmeticSpecialInfinityPoint p)) :
    IsRegularLocalRing ((arithmeticFullSpecialInfinity N p hg hl).presheaf.stalk y) := by
  exact arithmeticFullSpecialInfinity_regular_stalk_of_integralClosure N p hg hl
    (arithmeticFullTateFormalRing_isIntegralClosure N p hg hl (StrictDVR p)) y hy

#print axioms arithmeticFullSpecialInfinity_regular_stalk
#print axioms arithmeticFullSpecialInfinity_regular_stalk_of_integralClosure
#print axioms arithmeticFullFormalSpecial_regular

end
end Theorem13
