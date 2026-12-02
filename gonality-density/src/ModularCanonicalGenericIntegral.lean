import ModularCanonicalRelativeCurve
import ModularComplexParametrization
import DensityYOneNormalizedFamily

/-!
# Geometric integrality of the generic canonical modular curve
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]

/-- Schematic density of the canonical fine open is preserved by flat change of
coefficients. -/
theorem openToModularJLineFiber_isSchemeTheoreticallyDominant_of_flat (K : Type)
    [Field K] (hK : (N : K) ≠ 0) [Flat (toLevelInvertBase N K hK)] :
    IsSchemeTheoreticallyDominant (openToModularJLineFiber N K hK) := by
  let j : Over.mk (levelStructure N (levelInvertBase N)) ⟶
      Over.mk (modularNormalizationStructure N) :=
    Over.homMk (modularToJLineNormalization N) (modularToJLineNormalization_comp N)
  have : IsSchemeTheoreticallyDominant j.left :=
    inferInstanceAs (IsSchemeTheoreticallyDominant (modularToJLineNormalization N))
  have : QuasiCompact j.left :=
    inferInstanceAs (QuasiCompact (modularToJLineNormalization N))
  have := IsSchemeTheoreticallyDominant.of_isPullback
    (Over.isPullback_pullback_map_left (toLevelInvertBase N K hK) j).flip
  change IsSchemeTheoreticallyDominant ((isPullback_levelInvertBase N K hK).isoPullback.hom ≫
    ((Over.pullback (toLevelInvertBase N K hK)).map j).left)
  infer_instance

omit [NeZero N] in
private theorem fieldSpecMap_comp_toLevelInvertBase' {K L : Type} [Field K] [Field L]
    (a : K →+* L) (hK : (N : K) ≠ 0) (hL : (N : L) ≠ 0) :
    Spec.map (CommRingCat.ofHom a) ≫ toLevelInvertBase N K hK = toLevelInvertBase N L hL := by
  unfold toLevelInvertBase
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun b : PrimeToLevelRing N →+* L ↦ Spec.map (CommRingCat.ofHom b))
  apply IsLocalization.ringHom_ext (Submonoid.powers (N : ℤ))
  exact Subsingleton.elim _ _

omit [NeZero N] in
private theorem toLevelInvertBase_flat_of_ratAlgebra (K : Type) [Field K] [Algebra ℚ K]
    (hK : (N : K) ≠ 0) (hQ : (N : ℚ) ≠ 0) : Flat (toLevelInvertBase N K hK) := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap ℚ K))
  have : Flat b := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  rw [← fieldSpecMap_comp_toLevelInvertBase' N (algebraMap ℚ K) hQ hK]
  infer_instance

/-- The rational fibre of the actual canonical compactification is geometrically integral. -/
theorem modularJLineFiber_rat_geometricallyIntegral (hN : 4 ≤ N) (hEven : 2 ∣ N)
    (hQ : (N : ℚ) ≠ 0) :
    GeometricallyIntegral (modularJLineFiberStructure N ℚ hQ) := by
  refine ⟨geometrically_iff_of_commRing.mpr ?_⟩
  intro K _ _ Z p s hz
  have hK : (N : K) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ K)]
    exact (map_ne_zero (algebraMap ℚ K)).mpr hQ
  let b := Spec.map (CommRingCat.ofHom (algebraMap ℚ K))
  have hSquare := modularJLineFiberMapOfField_isPullback N (algebraMap ℚ K) hQ hK
  have hCanon : IsIntegral (modularJLineFiber N K hK) := by
    let i := openToModularJLineFiber N K hK
    have : Flat (toLevelInvertBase N K hK) := toLevelInvertBase_flat_of_ratAlgebra N K hK hQ
    have : IsSchemeTheoreticallyDominant i :=
      openToModularJLineFiber_isSchemeTheoreticallyDominant_of_flat N K hK
    have : Smooth (modularJLineFiberStructure N K hK) := modularJLineFiber_smooth N hN hEven K hK
    have : QuasiCompact i := by
      have : IsOpenImmersion i := openToModularJLineFiber_isOpenImmersion N hN K hK
      have : IsLocallyNoetherian (modularJLineFiber N K hK) :=
        LocallyOfFiniteType.isLocallyNoetherian (modularJLineFiberStructure N K hK)
      infer_instance
    have hY₀ : GeometricallyIntegral (structureMap N ℚ) :=
      geometricCurve_rat_geometricallyIntegral N hN
    have hY : GeometricallyIntegral (structureMap N K) :=
      MorphismProperty.of_isPullback (isPullback_levelProjection N b) hY₀
    have : IsIntegral (geometricCurve N K) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (structureMap N K)
    have : IrreducibleSpace (modularJLineFiber N K hK) := by
      rw [irreducibleSpace_def]
      have hr := ((IrreducibleSpace.isIrreducible_univ _).image i i.continuous.continuousOn).closure
      rwa [Set.image_univ, i.denseRange.closure_eq] at hr
    have : IsReduced (modularJLineFiber N K hK) :=
      GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (modularJLineFiberStructure N K hK)
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  exact IsIntegral.of_isIso (hSquare.isoPullback.hom ≫ hz.isoPullback.inv)

/-- Any coefficient field of characteristic zero has a geometrically integral canonical
modular curve. -/
theorem modularJLineFiber_geometricallyIntegral_of_ratAlgebra (hN : 4 ≤ N) (hEven : 2 ∣ N)
    (K : Type) [Field K] [Algebra ℚ K] (hK : (N : K) ≠ 0) :
    GeometricallyIntegral (modularJLineFiberStructure N K hK) :=
  MorphismProperty.of_isPullback
    (modularJLineFiberMapOfField_isPullback N (algebraMap ℚ K)
      (Nat.cast_ne_zero.mpr (NeZero.ne _)) hK)
    (modularJLineFiber_rat_geometricallyIntegral N hN hEven _)

#print axioms openToModularJLineFiber_isSchemeTheoreticallyDominant_of_flat
#print axioms modularJLineFiber_rat_geometricallyIntegral
#print axioms modularJLineFiber_geometricallyIntegral_of_ratAlgebra

end
end NajmanSupersingular.YOneModel
