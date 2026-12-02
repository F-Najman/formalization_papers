import Theorem13bCuspTateBasis
import TauCeti.AlgebraicGeometry.ModularCurve.Comparison

/-! The finite étale full-level cover on the punctured Tate disk and its splitting field. -/

open AlgebraicGeometry CategoryTheory Limits Polynomial
open TauCeti TauCeti.AlgebraicGeometry ModuliProblem
open scoped PowerSeries

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N] (R : Type) [CommRing R] [Algebra (PrimeToLevelRing N) R]

private theorem levelInvertBase_level_ne_zero (x : levelInvertBase N) :
    (N : (levelInvertBase N).residueField x) ≠ 0 := by
  have h : IsUnit (N : PrimeToLevelRing N) := by
    simpa only [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := PrimeToLevelRing N) (N : ℤ)
  have := x.isPrime
  let r := (Scheme.Spec.residueFieldIso (.of (PrimeToLevelRing N)) x).inv
  have hx : IsUnit (N : (levelInvertBase N).residueField x) := by
    simpa only [map_natCast] using
      (h.map (algebraMap (PrimeToLevelRing N) x.asIdeal.ResidueField)).map r.hom
  exact hx.ne_zero

/-- The relative Drinfeld full-level cover of the elliptic Tate family. -/
abbrev puncturedTateBasisCover : Over (puncturedTateFamily N R).base :=
  (gammaRelRepData (levelInvertBase N) N).rep (puncturedTateFamily N R)

theorem puncturedTateBasisCover_finite_etale :
    IsFinite (puncturedTateBasisCover N R).hom ∧ Etale (puncturedTateBasisCover N R).hom :=
  ⟨hasProperty_isFinite_gammaRelRepData _ _ _,
    hasProperty_etale_gammaRelRepData _ _ (levelInvertBase_level_ne_zero N) _⟩

variable [IsDomain R]

local notation "K" => FractionRing R⟦X⟧
local notation "E" => puncturedTateFamily N R
local notation "D" => gammaRelRepData (levelInvertBase N) N

/-- The spectrum map of the Kummer period root used for the Tate level cover. -/
abbrev tateBasisKummerMap : Spec (.of K) ⟶ (E).base :=
  Spec.map (CommRingCat.ofHom (tateKummerPuncturedFractionRingHom R N (NeZero.ne N)))

private def kummerFamily : EllObj (levelInvertBase N) :=
  ⟨Spec (.of K), tateBasisKummerMap N R ≫ (E).structureMap,
    (tateKummerFractionCurve R N (NeZero.ne N)).toEllipticCurveGeom⟩

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
private def kummerFamilyHom : kummerFamily N R ⟶ E where
  base := tateBasisKummerMap N R
  base_structureMap := rfl
  total :=
    (WeierstrassCurve.toEllipticCurveGeomIso (tateKummerFractionCurve R N (NeZero.ne N))).hom ≫
      (puncturedTateCurve R).projModelBaseChange
        (tateKummerPuncturedFractionRingHom R N (NeZero.ne N)) ≫
      (WeierstrassCurve.toEllipticCurveGeomIso (puncturedTateCurve R)).inv
  isPullback := (puncturedTateCurve R).isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange _
  zero_total := (puncturedTateCurve R).zero_toEllipticCurveGeomIso_hom_projModelBaseChange _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The finite étale Drinfeld full-level cover over the punctured disk splits after
base change to the actual Kummer fraction field. -/
theorem puncturedTateBasisCover_kummer_isFiniteSplit {F : Type} [Field F]
    (f : R →+* F) (hf : Function.Injective f) (ζ : Rˣ) (hζ : (cyclotomic N R).IsRoot (ζ : R)) :
    let T := (Over.pullback (tateBasisKummerMap N R)).obj (puncturedTateBasisCover N R)
    let := tateFieldSectionsAlgebra T.hom
    Algebra.IsFiniteSplit K Γ(T.left, ⊤) := by
  let W := kummerFamily N R
  let hN := levelInvertBase_level_ne_zero N
  let DNaive := gammaNaiveRelRepData (B := levelInvertBase N) (N := N)
  let D' := (D).ofIso (gammaIsoGammaNaive (levelInvertBase N) N hN)
  let e : (D).rep W ≅ DNaive.rep W :=
    (D'.representableBy W).uniqueUpToIso (DNaive.representableBy W)
  let e' := ((D).repIsoPullback (kummerFamilyHom N R)).symm ≪≫ e
  exact tateFieldSections_isFiniteSplit_of_iso _ _
    ((Over.forget _).mapIso e') (Over.w e'.hom)
    (tateKummerFraction_naiveBasis_isFiniteSplit N R f hf ζ hζ)

#print axioms puncturedTateBasisCover_finite_etale
#print axioms puncturedTateBasisCover_kummer_isFiniteSplit

end
end NajmanSupersingular.YOneModel
