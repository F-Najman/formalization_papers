import DensityYOneProperFamily
import TameCuspAtThree
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Normalization of the common prime-to-level modular family

This file works with the fine modular open from `DensityYOneLocalization` and its
common proper closure from `DensityYOneProperFamily`. The closure is flat over
`ℤ[1/N]`, and its normalization relative to the whole modular open is normal and
flat. Finiteness of the arithmetic normalization gives properness. The tame cusp
calculation suffices for smoothness of the characteristic-three fibre if its
completed boundary stalks have the stated charts.
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N] (hN : 4 ≤ N)

abbrev PrimeToLevelRing := Localization.Away (N : ℤ)

private instance levelRing_principalIdeal : IsPrincipalIdealRing (PrimeToLevelRing N) where
  principal I := by
    have h := IsLocalization.map_under (Submonoid.powers (N : ℤ)) (PrimeToLevelRing N) I
    obtain ⟨x, hx⟩ := IsPrincipalIdealRing.principal
      (I.comap (algebraMap ℤ (PrimeToLevelRing N)))
    exact ⟨algebraMap ℤ (PrimeToLevelRing N) x, by
      rw [← h, Ideal.under_def, hx, Ideal.map_span, Set.image_singleton]⟩

private instance levelRing_domain : IsDomain (PrimeToLevelRing N) :=
  IsLocalization.Away.isDomain (S := PrimeToLevelRing N) (by exact_mod_cast NeZero.ne N : (N : ℤ) ≠ 0)

abbrev commonYOne := (levelFamily N (levelInvertBase N)).base

abbrev commonProperScheme := (primeToLevelProperClosure N hN).obj.Xbar

abbrev commonProperStructure : commonProperScheme N hN ⟶ levelInvertBase N :=
  (primeToLevelProperClosure N hN).obj.p

abbrev commonProperOpen : commonYOne N ⟶ commonProperScheme N hN :=
  (primeToLevelProperClosure N hN).obj.j

theorem commonProperOpen_comp :
    commonProperOpen N hN ≫ commonProperStructure N hN = levelStructure N (levelInvertBase N) :=
  (primeToLevelProperClosure N hN).obj.obj.ι_π

private theorem commonYOne_smooth (hN : 4 ≤ N) : Smooth (levelStructure N (levelInvertBase N)) := by
  have := smoothOfRelativeDimension_one_levelInvertBase N hN
  exact SmoothOfRelativeDimension.smooth 1 _

instance commonProperStructure_flat : Flat (commonProperStructure N hN) := by
  have : Flat (commonProperOpen N hN ≫ commonProperStructure N hN) := by
    rw [commonProperOpen_comp]
    have := commonYOne_smooth N hN
    infer_instance
  exact (commonProperOpen N hN).flat_of_isSchemeTheoreticallyDominant_of_flat_comp _

instance commonProperOpen_affine : IsAffineHom (commonProperOpen N hN) := by
  have hlevel (x : levelInvertBase N) : (N : (levelInvertBase N).residueField x) ≠ 0 := by
    have := x.isPrime
    have h : IsUnit (N : PrimeToLevelRing N) := by
      simpa only [map_natCast] using
        (IsLocalization.Away.algebraMap_isUnit (S := PrimeToLevelRing N) (N : ℤ))
    let f := (Scheme.Spec.residueFieldIso (.of (PrimeToLevelRing N)) x).inv
    exact (show IsUnit (N : (levelInvertBase N).residueField x) by
      simpa only [map_natCast] using
        (h.map (algebraMap (PrimeToLevelRing N) x.asIdeal.ResidueField)).map f.hom).ne_zero
  have : IsAffine (commonYOne N) := EllObj.isAffine_yOne_base (levelInvertBase N) N hlevel
  have : IsAffineHom (commonProperOpen N hN ≫ commonProperStructure N hN) := by
    rw [commonProperOpen_comp]
    infer_instance
  exact IsAffineHom.of_comp (commonProperOpen N hN) (commonProperStructure N hN)

abbrev commonNormalizedScheme := (commonProperOpen N hN).normalization

abbrev commonNormalizationMap : commonNormalizedScheme N hN ⟶ commonProperScheme N hN :=
  (commonProperOpen N hN).fromNormalization

abbrev commonNormalizedStructure : commonNormalizedScheme N hN ⟶ levelInvertBase N :=
  commonNormalizationMap N hN ≫ commonProperStructure N hN

abbrev commonNormalizedOpen : commonYOne N ⟶ commonNormalizedScheme N hN :=
  (commonProperOpen N hN).toNormalization

instance commonNormalizedOpen_isOpenImmersion : IsOpenImmersion (commonNormalizedOpen N hN) :=
  MorphismProperty.of_isPullback (commonProperOpen N hN).isPullback_toNormalization.flip
    (show IsOpenImmersion (commonProperOpen N hN) from inferInstance)

instance commonNormalizedOpen_affine : IsAffineHom (commonNormalizedOpen N hN) := by
  have : IsAffineHom (commonNormalizedOpen N hN ≫ commonNormalizationMap N hN) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    infer_instance
  exact IsAffineHom.of_comp (commonNormalizedOpen N hN) (commonNormalizationMap N hN)

theorem commonNormalizedOpen_comp :
    commonNormalizedOpen N hN ≫ commonNormalizedStructure N hN =
      levelStructure N (levelInvertBase N) := by
  rw [← Category.assoc, Scheme.Hom.toNormalization_fromNormalization, commonProperOpen_comp]

instance commonNormalizedScheme_normal : IsNormalScheme (commonNormalizedScheme N hN) := by
  have := commonYOne_smooth N hN
  have : IsRegular (levelInvertBase N) := inferInstance
  have : IsRegular (commonYOne N) := IsRegular.of_smooth (levelStructure N (levelInvertBase N))
  infer_instance

instance commonNormalizedStructure_flat : Flat (commonNormalizedStructure N hN) := by
  have : Flat (commonNormalizedOpen N hN ≫ commonNormalizedStructure N hN) := by
    rw [commonNormalizedOpen_comp]
    have := commonYOne_smooth N hN
    infer_instance
  exact (commonNormalizedOpen N hN).flat_of_isSchemeTheoreticallyDominant_of_flat_comp _

/-- The finite-normalization criterion applies to the actual affine open over any prime-to-level
base for which its proper closure has Nagata affine charts. -/
theorem commonNormalizationMap_finite_of_nagata
    (hNagata : ∀ V : (commonProperScheme N hN).Opens, IsAffineOpen V →
      TauCeti.Ring.IsNagata Γ(commonProperScheme N hN, V)) :
    IsFinite (commonNormalizationMap N hN) := by
  let j := commonProperOpen N hN
  have := commonYOne_smooth N hN
  have : IsRegular (levelInvertBase N) := inferInstance
  have : IsRegular (commonYOne N) := IsRegular.of_smooth (levelStructure N (levelInvertBase N))
  refine j.isFinite_fromNormalization_iff.mpr fun V hV ↦ ?_
  let := (j.app V).hom.toAlgebra
  have := hNagata V hV
  have : Algebra.FiniteType Γ(commonProperScheme N hN, V) Γ(commonYOne N, j ⁻¹ᵁ V) := by
    apply RingHom.finiteType_algebraMap.mp
    change (j.app V).hom.FiniteType
    rw [j.app_eq_appLE]
    exact j.finiteType_appLE hV (hV.preimage j) le_rfl
  exact TauCeti.Ring.IsNagata.finite_integralClosure _

instance commonNormalizedStructure_isProper [IsFinite (commonNormalizationMap N hN)] :
    IsProper (commonNormalizedStructure N hN) := inferInstance

/-- The base change of the normalized model, with its actual modular open. -/
abbrev commonNormalizedFiber (K : Type) [Field K] (h : (N : K) ≠ 0) :=
  pullback (commonNormalizedStructure N hN) (toLevelInvertBase N K h)

abbrev commonNormalizedFiberStructure (K : Type) [Field K] (h : (N : K) ≠ 0) :
    commonNormalizedFiber N hN K h ⟶ baseField K := pullback.snd _ _

private def commonNormalizedOverMap :
    Over.mk (levelStructure N (levelInvertBase N)) ⟶
      Over.mk (commonNormalizedStructure N hN) :=
  Over.homMk (commonNormalizedOpen N hN) (commonNormalizedOpen_comp N hN)

def openToCommonNormalizedFiber (K : Type) [Field K] (h : (N : K) ≠ 0) :
    geometricCurve N K ⟶ commonNormalizedFiber N hN K h :=
  (isPullback_levelInvertBase N K h).isoPullback.hom ≫
    ((Over.pullback (toLevelInvertBase N K h)).map (commonNormalizedOverMap N hN)).left

instance openToCommonNormalizedFiber_isOpenImmersion (K : Type) [Field K] (h : (N : K) ≠ 0) :
    IsOpenImmersion (openToCommonNormalizedFiber N hN K h) := by
  have hj : IsOpenImmersion ((commonNormalizedOverMap N hN).left) := by
    change IsOpenImmersion (commonNormalizedOpen N hN)
    infer_instance
  have : IsOpenImmersion
      ((Over.pullback (toLevelInvertBase N K h)).map (commonNormalizedOverMap N hN)).left :=
    MorphismProperty.of_isPullback
      (Over.isPullback_pullback_map_left (toLevelInvertBase N K h) (commonNormalizedOverMap N hN)).flip
      hj
  unfold openToCommonNormalizedFiber
  infer_instance

theorem openToCommonNormalizedFiber_comp (K : Type) [Field K] (h : (N : K) ≠ 0) :
    openToCommonNormalizedFiber N hN K h ≫ commonNormalizedFiberStructure N hN K h =
      structureMap N K := by
  simp [openToCommonNormalizedFiber, Category.assoc]

/-- Schematic density of the normalized open is preserved by every flat field base change. -/
instance openToCommonNormalizedFiber_isSchemeTheoreticallyDominant_of_flat (K : Type) [Field K]
    (h : (N : K) ≠ 0) [Flat (toLevelInvertBase N K h)] :
    IsSchemeTheoreticallyDominant (openToCommonNormalizedFiber N hN K h) := by
  have hSquare :=
    (Over.isPullback_pullback_map_left (toLevelInvertBase N K h) (commonNormalizedOverMap N hN)).flip
  have : IsSchemeTheoreticallyDominant ((commonNormalizedOverMap N hN).left) := by
    change IsSchemeTheoreticallyDominant (commonNormalizedOpen N hN)
    infer_instance
  have : QuasiCompact ((commonNormalizedOverMap N hN).left) := by
    change QuasiCompact (commonNormalizedOpen N hN)
    infer_instance
  have := IsSchemeTheoreticallyDominant.of_isPullback hSquare
  unfold openToCommonNormalizedFiber
  infer_instance

instance toLevelInvertBase_rational_flat (h : (N : ℚ) ≠ 0) :
    Flat (toLevelInvertBase N ℚ h) := by
  let g : PrimeToLevelRing N →+* ℚ := IsLocalization.Away.lift (N : ℤ)
    (g := Int.castRingHom ℚ) (by simpa using isUnit_iff_ne_zero.mpr h)
  let : Algebra (PrimeToLevelRing N) ℚ := g.toAlgebra
  let : Algebra ℤ (PrimeToLevelRing N) := inferInstance
  let : Algebra ℤ ℚ := inferInstance
  have : @IsScalarTower ℤ (PrimeToLevelRing N) ℚ
      (Algebra.toSMul) (Algebra.toSMul) (Algebra.toSMul) :=
    IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := PrimeToLevelRing N) (A := ℚ) (by ext; simp)
  have : IsFractionRing (PrimeToLevelRing N) ℚ :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers (N : ℤ)) _ _
  change Flat (Spec.map (CommRingCat.ofHom g))
  apply (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
  exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat ℚ (nonZeroDivisors (PrimeToLevelRing N)))

theorem commonNormalizedFiber_smooth_iff_boundary [IsFinite (commonNormalizationMap N hN)]
    (K : Type) [Field K] (h : (N : K) ≠ 0) :
    Smooth (commonNormalizedFiberStructure N hN K h) ↔
      ∀ x, x ∉ Set.range (openToCommonNormalizedFiber N hN K h) →
        ((commonNormalizedFiberStructure N hN K h).stalkMap x).hom.FormallySmooth := by
  let f := commonNormalizedFiberStructure N hN K h
  let i := openToCommonNormalizedFiber N hN K h
  have : IsProper f := inferInstance
  have hbase := smoothOfRelativeDimension_one_levelInvertBase N hN
  have : SmoothOfRelativeDimension 1 (structureMap N K) :=
    MorphismProperty.of_isPullback (isPullback_levelInvertBase N K h) hbase
  have : Smooth (i ≫ f) := by
    rw [openToCommonNormalizedFiber_comp]
    exact SmoothOfRelativeDimension.smooth 1 _
  constructor
  · intro hs x _
    have : Smooth f := hs
    exact f.mem_smoothLocus.mp (f.smoothLocus_eq_top.symm ▸ Set.mem_univ x)
  · intro hb
    refine f.smoothLocus_eq_top_iff.mp (top_unique fun x _ ↦ ?_)
    by_cases hx : x ∈ Set.range i
    · obtain ⟨y, rfl⟩ := hx
      change y ∈ i ⁻¹ᵁ f.smoothLocus
      rw [i.preimage_smoothLocus_eq f, (i ≫ f).smoothLocus_eq_top]
      trivial
    · exact f.mem_smoothLocus.mpr (hb x hx)

/-- Over a perfect residue field, smoothness of the proper fibre is equivalent to regularity of
the local rings at the boundary. The actual noncuspidal moduli open is already smooth. -/
theorem commonNormalizedFiber_smooth_iff_regular_boundary
    [IsFinite (commonNormalizationMap N hN)] (K : Type) [Field K] [PerfectField K]
    (h : (N : K) ≠ 0) :
    Smooth (commonNormalizedFiberStructure N hN K h) ↔
      ∀ x, x ∉ Set.range (openToCommonNormalizedFiber N hN K h) →
        IsRegularLocalRing ((commonNormalizedFiber N hN K h).presheaf.stalk x) := by
  let f := commonNormalizedFiberStructure N hN K h
  have : IsProper f := inferInstance
  constructor
  · intro hs x _
    have : Smooth f := hs
    exact isRegularLocalRing_stalk_of_smooth f x
  · intro hreg
    apply (commonNormalizedFiber_smooth_iff_boundary N hN K h).mpr
    intro x hx
    have := hreg x hx
    exact f.mem_smoothLocus.mp f.mem_smoothLocus_of_isRegularLocalRing_stalk

section AtThree

abbrev primeThreeLevel (k : ℕ) := 37 * 2 ^ (k + 1)

private instance primeThreeLevel_neZero (k : ℕ) : NeZero (primeThreeLevel k) :=
  ⟨Nat.mul_ne_zero (by decide) (pow_ne_zero _ (by decide))⟩

theorem four_le_primeThreeLevel (k : ℕ) : 4 ≤ primeThreeLevel k :=
  (show 4 ≤ 37 by decide).trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))

theorem primeThreeLevel_nonzero (k : ℕ) : (primeThreeLevel k : ZMod 3) ≠ 0 := by
  change ((37 * 2 ^ (k + 1) : ℕ) : ZMod 3) ≠ 0
  push_cast
  exact mul_ne_zero (by decide) (pow_ne_zero _ (by decide))

abbrev commonNormalizedAtThree (k : ℕ) :=
  commonNormalizedFiber (primeThreeLevel k) (four_le_primeThreeLevel k) (ZMod 3) (primeThreeLevel_nonzero k)

abbrev commonNormalizedAtThreeStructure (k : ℕ) : commonNormalizedAtThree k ⟶ baseField (ZMod 3) :=
  commonNormalizedFiberStructure (primeThreeLevel k) (four_le_primeThreeLevel k) _ (primeThreeLevel_nonzero k)

abbrev openToCommonNormalizedAtThree (k : ℕ) :
    geometricCurve (primeThreeLevel k) (ZMod 3) ⟶ commonNormalizedAtThree k :=
  openToCommonNormalizedFiber (primeThreeLevel k) (four_le_primeThreeLevel k) _ (primeThreeLevel_nonzero k)

/-- Standard completed root charts at all boundary points of the characteristic-three
fibre give smoothness of that fibre. Finiteness of the arithmetic normalization is assumed. -/
theorem commonNormalizedAtThree_smooth_of_completed_cusp_charts (k : ℕ)
    [IsFinite (commonNormalizationMap (primeThreeLevel k) (four_le_primeThreeLevel k))]
    (hCharts : ∀ x : commonNormalizedAtThree k, x ∉ Set.range (openToCommonNormalizedAtThree k) →
      ∃ (K : Type) (_ : Field K) (e : ℕ), e ≠ 0 ∧
        Nonempty (AdicCompletion (IsLocalRing.maximalIdeal ((commonNormalizedAtThree k).presheaf.stalk x))
          ((commonNormalizedAtThree k).presheaf.stalk x) ≃+* cuspRootCover K e)) :
    Smooth (commonNormalizedAtThreeStructure k) := by
  apply (commonNormalizedFiber_smooth_iff_regular_boundary (primeThreeLevel k)
    (four_le_primeThreeLevel k) (ZMod 3) (primeThreeLevel_nonzero k)).mpr
  intro x hx
  obtain ⟨K, _, e, he, ⟨chart⟩⟩ := hCharts x hx
  have : IsProper (commonNormalizedAtThreeStructure k) := inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian (commonNormalizedAtThreeStructure k)
  exact regular_of_completed_specialCusp he chart

end AtThree

#print axioms commonProperStructure_flat
#print axioms commonNormalizedScheme_normal
#print axioms commonNormalizedStructure_flat
#print axioms commonNormalizationMap_finite_of_nagata
#print axioms openToCommonNormalizedFiber_comp
#print axioms commonNormalizedFiber_smooth_iff_boundary
#print axioms commonNormalizedFiber_smooth_iff_regular_boundary
#print axioms toLevelInvertBase_rational_flat
#print axioms openToCommonNormalizedFiber_isSchemeTheoreticallyDominant_of_flat
#print axioms commonNormalizedAtThree_smooth_of_completed_cusp_charts

end
end NajmanSupersingular.YOneModel
