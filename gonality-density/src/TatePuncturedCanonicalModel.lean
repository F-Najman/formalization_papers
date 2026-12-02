import TatePuncturedModularAlgebra
import ModularJLineFinite

/-!
# The punctured restriction of the canonical modular normalization
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

universe u

private theorem isIso_of_finite_of_openImmersion_of_schematicDensity
    {X Y : Scheme.{u}} (i : X ⟶ Y) [IsFinite i] [IsOpenImmersion i]
    [IsSchemeTheoreticallyDominant i] : IsIso i := by
  have hi : DenseRange i := i.denseRange
  have hc : IsClosed (Set.range i) := by simpa only [Set.image_univ] using i.isClosedMap Set.univ isClosed_univ
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  exact SetLike.coe_injective (hc.closure_eq.symm.trans hi.closure_range)

private def modularNormalizationOverMap (N : ℕ) [NeZero N] :
    Over.mk (primeToLevelModularJMap N) ⟶ Over.mk (modularNormalizationToJLine N) :=
  Over.homMk (modularToJLineNormalization N)
    (Scheme.Hom.toNormalization_fromNormalization (primeToLevelModularJMap N))

variable (N : ℕ) [NeZero N]
variable (R : Type) [CommRing R] [Algebra (PrimeToLevelRing N) R]

private abbrev g := ellipticFamilyJMap N (puncturedTateFamily N R)

/-- The inverse-image map from the actual modular open to the canonical arithmetic
normalization over the punctured Tate disk. -/
def puncturedTateModularToCanonical :
    puncturedTateModularScheme N R ⟶ pullback (modularNormalizationToJLine N) (g N R) :=
  ((Over.pullback (g N R)).map (modularNormalizationOverMap N)).left

/-- Over a flat punctured Tate disk the canonical normalization restricts to the actual
punctured modular scheme. This comparison concerns the punctured locus of the already
defined canonical model. -/
theorem puncturedTateModularToCanonical_isIso_of_flat_of_signComparison (hN : 4 ≤ N) (hSign : HasPuncturedSignComparison N)
    [Flat (ellipticFamilyJMap N (puncturedTateFamily N R))] :
    IsIso (puncturedTateModularToCanonical N R) := by
  let i := modularNormalizationOverMap N
  let j := puncturedTateModularToCanonical N R
  have : IsOpenImmersion i.left := modularToJLineNormalization_isOpenImmersion N hN
  have : IsSchemeTheoreticallyDominant i.left :=
    inferInstanceAs (IsSchemeTheoreticallyDominant (modularToJLineNormalization N))
  have : IsAffineHom (i.left ≫ modularNormalizationToJLine N) := by
    change IsAffineHom (modularToJLineNormalization N ≫ modularNormalizationToJLine N)
    rw [Scheme.Hom.toNormalization_fromNormalization]
    infer_instance
  have : IsAffineHom i.left := IsAffineHom.of_comp _ (modularNormalizationToJLine N)
  have hp := Over.isPullback_pullback_map_left (g N R) i
  have : IsOpenImmersion j := MorphismProperty.of_isPullback hp.flip inferInstance
  have : IsSchemeTheoreticallyDominant j := IsSchemeTheoreticallyDominant.of_isPullback hp.flip
  let p := pullback.snd (modularNormalizationToJLine N) (g N R)
  have : IsFinite (j ≫ p) := by
    have hw := Over.w ((Over.pullback (g N R)).map i)
    change j ≫ p = puncturedTateModularStructure N R at hw
    rw [hw]
    exact (puncturedTateModularPullback_finite_etale_of_signComparison N R hN hSign).1
  have : IsFinite (modularNormalizationToJLine N) := modularNormalizationToJLine_isFinite N hN
  have : IsFinite p := inferInstanceAs (IsFinite (pullback.snd _ _))
  have : IsFinite j := IsFinite.of_comp j p
  exact isIso_of_finite_of_openImmersion_of_schematicDensity j

/-- The even-level form of the punctured sign comparison result. -/
theorem puncturedTateModularToCanonical_isIso_of_flat (hN : 4 ≤ N) (hEven : 2 ∣ N)
    [Flat (ellipticFamilyJMap N (puncturedTateFamily N R))] :
    IsIso (puncturedTateModularToCanonical N R) :=
  puncturedTateModularToCanonical_isIso_of_flat_of_signComparison N R hN (hasPuncturedSignComparison_of_even_level N hEven)

#print axioms puncturedTateModularToCanonical_isIso_of_flat
#print axioms puncturedTateModularToCanonical_isIso_of_flat_of_signComparison

end
end NajmanSupersingular.YOneModel
