import SupersingularGonality
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The common fine open modular curve over the prime-to-level base
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

universe u

variable (N : ℕ) [NeZero N] {B B₀ : Scheme.{u}}

abbrev levelStructure (B : Scheme.{u}) := (levelFamily N B).structureMap

/-- The based fine open modular curve's map induced by a map of arbitrary base schemes. -/
def levelProjection (g : B ⟶ B₀) : (levelFamily N B).base ⟶ (levelFamily N B₀).base :=
  (productIso N B).hom ≫ prod.map g (𝟙 _) ≫ (productIso N B₀).inv

/-- The fine open modular curve commutes with base change. -/
theorem isPullback_levelProjection (g : B ⟶ B₀) :
    IsPullback (levelProjection N g) (levelStructure N B) (levelStructure N B₀) g := by
  apply (IsPullback.of_prod_fst_with_id g (universalY.{u} N)).flip.of_iso'
    (productIso N B) (productIso N B₀) (Iso.refl _) (Iso.refl _)
  · simp [levelProjection]
  · simp [productIso, levelStructure]
  · simp [productIso, levelStructure]
  · simp

/-- The base `Spec ℤ[1/N]` of the prime-to-level family. -/
abbrev levelInvertBase := Spec (.of (Localization.Away (N : ℤ)))

omit [NeZero N] in
private theorem natCast_ne_zero_levelInvertBase (s : levelInvertBase N) :
    (N : (levelInvertBase N).residueField s) ≠ 0 := by
  have := s.isPrime
  have h : IsUnit (N : Localization.Away (N : ℤ)) := by
    simpa only [map_natCast] using
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (N : ℤ)) (N : ℤ))
  let f := (Scheme.Spec.residueFieldIso (.of (Localization.Away (N : ℤ))) s).inv
  exact (show IsUnit (N : (levelInvertBase N).residueField s) by
    simpa only [map_natCast] using
      (h.map (algebraMap (Localization.Away (N : ℤ)) s.asIdeal.ResidueField)).map f.hom).ne_zero

/-- The actual prime-to-level fine open moduli family is smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_one_levelInvertBase (h4 : 4 ≤ N) :
    SmoothOfRelativeDimension 1 (levelStructure N (levelInvertBase N)) :=
  EllObj.smoothOfRelativeDimension_one_yOne_structureMap _ _
    (natCast_ne_zero_levelInvertBase N) h4

/-- A field in which the level is invertible maps into the prime-to-level base. -/
def toLevelInvertBase (K : Type) [Field K] (hN : (N : K) ≠ 0) :
    baseField K ⟶ levelInvertBase N :=
  Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift (N : ℤ)
    (g := Int.castRingHom K) (by simpa using isUnit_iff_ne_zero.mpr hN)))

/-- The fine open over any field prime to the level is the indicated fibre of the same
smooth family over `ℤ[1/N]`. -/
theorem isPullback_levelInvertBase (K : Type) [Field K] (hN : (N : K) ≠ 0) :
    IsPullback (levelProjection N (toLevelInvertBase N K hN)) (structureMap N K)
      (levelStructure N (levelInvertBase N)) (toLevelInvertBase N K hN) :=
  isPullback_levelProjection N _

#print axioms isPullback_levelProjection
#print axioms smoothOfRelativeDimension_one_levelInvertBase
#print axioms isPullback_levelInvertBase

end

end NajmanSupersingular.YOneModel
