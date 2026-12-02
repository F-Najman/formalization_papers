import DensityYOneNormalizedFamily
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.JInvariant
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# The modular j-line map and the canonical relative normalization

The universal elliptic curve on the actual prime-to-level fine moduli scheme has a
global j-invariant. Its projective j-line map defines a relative normalization over
the two canonical polynomial charts of `ℙ¹`.
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]

abbrev primeToLevelModularJ : Γ(commonYOne N, ⊤) := (levelFamily N (levelInvertBase N)).curve.j

private abbrev structureSectionsAlgebra : Algebra (PrimeToLevelRing N) Γ(commonYOne N, ⊤) :=
  (levelStructure N (levelInvertBase N)).sectionsAlgebra ⊤

/-- The actual fine modular j-map to the compactified j-line over the prime-to-level base. -/
def primeToLevelModularJMap : commonYOne N ⟶ projectiveLine (PrimeToLevelRing N) :=
  let := structureSectionsAlgebra N
  (commonYOne N).toSpecΓ ≫ projectiveLine.polynomialPoint _ (algebraMap _ _) 0 (primeToLevelModularJ N)

private theorem commonYOne_affine : IsAffine (commonYOne N) := by
  refine EllObj.isAffine_yOne_base (levelInvertBase N) N fun x ↦ ?_
  have := x.isPrime
  have h : IsUnit (N : PrimeToLevelRing N) := by
    simpa only [map_natCast] using
      (IsLocalization.Away.algebraMap_isUnit (S := PrimeToLevelRing N) (N : ℤ))
  let f := (Scheme.Spec.residueFieldIso (.of (PrimeToLevelRing N)) x).inv
  exact (show IsUnit (N : (levelInvertBase N).residueField x) by
    simpa only [map_natCast] using
      (h.map (algebraMap (PrimeToLevelRing N) x.asIdeal.ResidueField)).map f.hom).ne_zero

theorem primeToLevelModularJMap_comp :
    primeToLevelModularJMap N ≫ (projectiveLine (PrimeToLevelRing N) ↘ levelInvertBase N) =
      levelStructure N (levelInvertBase N) := by
  have := commonYOne_affine N
  let := structureSectionsAlgebra N
  let g := levelStructure N (levelInvertBase N)
  have hc := g.fromSpec_toSpec (isAffineOpen_top (commonYOne N))
  rw [IsAffineOpen.fromSpec_top] at hc
  unfold primeToLevelModularJMap
  rw [Category.assoc, projectiveLine.polynomialPoint_over, ← hc, ← Category.assoc,
    Scheme.toSpecΓ_isoSpec_inv, Category.id_comp]

instance primeToLevelModularJMap_affine : IsAffineHom (primeToLevelModularJMap N) := by
  have := commonYOne_affine N
  have : IsAffineHom (primeToLevelModularJMap N ≫ (projectiveLine (PrimeToLevelRing N) ↘ levelInvertBase N)) := by
    rw [primeToLevelModularJMap_comp]
    infer_instance
  exact IsAffineHom.of_comp (primeToLevelModularJMap N) (projectiveLine (PrimeToLevelRing N) ↘ levelInvertBase N)

/-- The relative normalization of the projective j-line in the actual fine modular open. -/
abbrev normalizedModularJLine := (primeToLevelModularJMap N).normalization

abbrev modularNormalizationToJLine : normalizedModularJLine N ⟶ projectiveLine (PrimeToLevelRing N) :=
  (primeToLevelModularJMap N).fromNormalization

abbrev modularNormalizationStructure : normalizedModularJLine N ⟶ levelInvertBase N :=
  modularNormalizationToJLine N ≫ (projectiveLine (PrimeToLevelRing N) ↘ levelInvertBase N)

abbrev modularToJLineNormalization : commonYOne N ⟶ normalizedModularJLine N :=
  (primeToLevelModularJMap N).toNormalization

theorem modularToJLineNormalization_comp :
    modularToJLineNormalization N ≫ modularNormalizationStructure N = levelStructure N (levelInvertBase N) := by
  rw [← Category.assoc, Scheme.Hom.toNormalization_fromNormalization, primeToLevelModularJMap_comp]

private instance jLineRing_principalIdeal : IsPrincipalIdealRing (PrimeToLevelRing N) where
  principal I := by
    have h := IsLocalization.map_under (Submonoid.powers (N : ℤ)) (PrimeToLevelRing N) I
    obtain ⟨x, hx⟩ := IsPrincipalIdealRing.principal (I.comap (algebraMap ℤ (PrimeToLevelRing N)))
    exact ⟨algebraMap ℤ (PrimeToLevelRing N) x, by
      rw [← h, Ideal.under_def, hx, Ideal.map_span, Set.image_singleton]⟩

private instance jLineRing_domain : IsDomain (PrimeToLevelRing N) :=
  IsLocalization.Away.isDomain (S := PrimeToLevelRing N) (by exact_mod_cast NeZero.ne N : (N : ℤ) ≠ 0)

theorem normalizedModularJLine_normal (hN : 4 ≤ N) : IsNormalScheme (normalizedModularJLine N) := by
  have := smoothOfRelativeDimension_one_levelInvertBase N hN
  have : Smooth (levelStructure N (levelInvertBase N)) := SmoothOfRelativeDimension.smooth 1 _
  have : IsRegular (levelInvertBase N) := inferInstance
  have : IsRegular (commonYOne N) := IsRegular.of_smooth (levelStructure N (levelInvertBase N))
  infer_instance

theorem normalizedModularJLine_flat (hN : 4 ≤ N) : Flat (modularNormalizationStructure N) := by
  have : Flat (modularToJLineNormalization N ≫ modularNormalizationStructure N) := by
    rw [modularToJLineNormalization_comp]
    have := smoothOfRelativeDimension_one_levelInvertBase N hN
    have : Smooth (levelStructure N (levelInvertBase N)) := SmoothOfRelativeDimension.smooth 1 _
    infer_instance
  exact (modularToJLineNormalization N).flat_of_isSchemeTheoreticallyDominant_of_flat_comp _

theorem modularToJLineNormalization_openImmersion [LocallyQuasiFinite (primeToLevelModularJMap N)]
    (hN : 4 ≤ N) : IsOpenImmersion (modularToJLineNormalization N) := by
  have := smoothOfRelativeDimension_one_levelInvertBase N hN
  have : Smooth (levelStructure N (levelInvertBase N)) := SmoothOfRelativeDimension.smooth 1 _
  have : LocallyOfFiniteType (primeToLevelModularJMap N ≫
      (projectiveLine (PrimeToLevelRing N) ↘ levelInvertBase N)) := by
    rw [primeToLevelModularJMap_comp]
    infer_instance
  have : LocallyOfFiniteType (primeToLevelModularJMap N) := locallyOfFiniteType_of_comp _
    (projectiveLine (PrimeToLevelRing N) ↘ levelInvertBase N)
  infer_instance

instance [IsFinite (modularNormalizationToJLine N)] : IsProper (modularNormalizationStructure N) :=
  inferInstance

#print axioms primeToLevelModularJMap_comp
#print axioms modularToJLineNormalization_comp
#print axioms normalizedModularJLine_normal
#print axioms normalizedModularJLine_flat
#print axioms modularToJLineNormalization_openImmersion

end
end NajmanSupersingular.YOneModel
