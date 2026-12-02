import Theorem13bOpenFibres
import ModularCanonicalGenericIntegral

/-! # Geometric integrality of the rational fibre of the arithmetic quotient -/
open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open SectionFive.GoodPrime NajmanSupersingular.YOneModel
open scoped MatrixGroups
namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
  (hg : ¬ p ∣ N) (hl : 4 ≤ N) (hd : G.map Matrix.GeneralLinearGroup.det = ⊤)
local notation "R" => DVR p
local notation "f" => arithmeticXGStructure N p G hg hl
local notation "ι" => Scheme.Hom.toNormalization (coarseProjectiveJ N p G hg hl)
local notation "η" => Spec.algebraMap R ℚ

include hd in
private theorem geomField_irreducible {L : Type} [Field L] [IsAlgClosed L] [Algebra ℚ L]
    (t : Spec (.of L) ⟶ Spec (.of (DVR p))) [Flat t] :
    IrreducibleSpace (pullback f t : Scheme) := by
  let b := Spec.algebraMap ℚ L
  have h₁ : GeometricallyIntegral (structureMap N ℚ) := geometricCurve_rat_geometricallyIntegral N hl
  have : GeometricallyIntegral (structureMap N L) :=
    MorphismProperty.of_isPullback (isPullback_levelProjection N b) h₁
  have : IsIntegral (geometricCurve N L) := GeometricallyIntegral.isIntegral_of_subsingleton (structureMap N L)
  have hn : (N : L) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ L)]
    exact (map_ne_zero (algebraMap ℚ L)).mpr (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have := arithmeticOpenFibre_irreducible N p G hg hl t hn hd
  let u := arithmeticOpenStructure N p G hg hl
  have hi : ι ≫ f = u := by
    change ι ≫ (coarseProjectiveJ N p G hg hl).fromNormalization ≫ _ = _
    rw [Scheme.Hom.toNormalization_fromNormalization_assoc, coarseProjectiveJ, Category.assoc, projectiveLine.polynomialChartι_over]
  let a : Over.mk u ⟶ Over.mk f := Over.homMk ι hi
  have : IsSchemeTheoreticallyDominant a.left :=
    inferInstanceAs (IsSchemeTheoreticallyDominant (coarseProjectiveJ N p G hg hl).toNormalization)
  have : QuasiCompact a.left := by
    have := arithmeticXG_openImmersion N p G hg hl
    have := arithmeticXG_proper N p G hg hl
    have := LocallyOfFiniteType.isLocallyNoetherian f
    change QuasiCompact ι
    infer_instance
  let i := ((Over.pullback t).map a).left
  have : IsSchemeTheoreticallyDominant i :=
    IsSchemeTheoreticallyDominant.of_isPullback (Over.isPullback_pullback_map_left t a).flip
  have : IrreducibleSpace ((Over.pullback t).obj (Over.mk u)).left := arithmeticOpenFibre_irreducible N p G hg hl t hn hd
  have : QuasiCompact i := MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left t a).flip (inferInstance : QuasiCompact a.left)
  exact i.irreducibleSpace_of_isDominant

include hd in
/-- The arithmetic normalization has geometrically integral generic fibre. -/
theorem arithmeticXG_generic_geometricallyIntegral : GeometricallyIntegral (pullback.fst η f) := by
  have : IsOpenImmersion η := isOpenImmersion_Spec_map_fractionRing R ℚ
  have := coarseOpen_reduced N p G hg hl
  have : AlgebraicGeometry.IsReduced (arithmeticXG N p G hg hl) := IsSchemeTheoreticallyDominant.isReduced ι
  have : AlgebraicGeometry.IsReduced (pullback η f) := isReduced_of_isOpenImmersion (pullback.snd η f)
  have : GeometricallyReduced (pullback.fst η f) := inferInstance
  suffices GeometricallyIrreducible (pullback.fst η f) by exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ _
  let b := Spec.algebraMap ℚ K
  let L := AlgebraicClosure K
  let _ : Algebra ℚ L := ((algebraMap K L).comp (algebraMap ℚ K)).toAlgebra
  let c := Spec.algebraMap K L
  have : Flat b := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Flat c := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Surjective c := inferInstanceAs (Surjective (Spec.algebraMap K L))
  let t := b ≫ η
  have : Flat (c ≫ t) := inferInstanceAs (Flat (c ≫ b ≫ η))
  have := geomField_irreducible N p G hg hl hd (c ≫ t)
  let e := pullbackLeftPullbackSndIso f t c
  have : IrreducibleSpace (pullback (pullback.snd f t) c : Scheme) := e.hom.homeomorph.irreducibleSpace_iff.mpr ‹_›
  let j := pullback.fst (pullback.snd f t) c
  have : IrreducibleSpace (pullback f t : Scheme) := j.surjective.irreducibleSpace j.continuous
  let e' := pullbackSymmetry (pullback.fst η f) b ≪≫ pullbackRightPullbackFstIso η f b ≪≫ pullbackSymmetry t f
  exact e'.hom.homeomorph.irreducibleSpace_iff.mpr ‹_›

#print axioms arithmeticXG_generic_geometricallyIntegral
end
end Theorem13
