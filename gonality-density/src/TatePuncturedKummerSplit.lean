import TateKummerFractionTorsion
import TateSplitFiniteSchemes
import TatePuncturedModularAlgebra
import TauCeti.AlgebraicGeometry.Pullback.SpecMap

/-!
# Splitting the punctured modular algebra over the actual Kummer fraction field
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry EllipticCurveGeom ModuliProblem Polynomial
open scoped PowerSeries TensorProduct

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]
variable (R : Type) [CommRing R] [IsDomain R] [Algebra (PrimeToLevelRing N) R]

local notation "A" => R⟦X⟧
local notation "K" => FractionRing R⟦X⟧
local notation "D" => PuncturedTateDisk R
local notation "E" => puncturedTateFamily N R
local notation "Z" => naiveLevelCover N (puncturedTateFamily N R)
local notation "M" => puncturedTateModularScheme N R
local notation "p" => puncturedTateModularStructure N R

private abbrev kMap : D →+* K :=
  tateKummerPuncturedFractionRingHom R N (NeZero.ne N)

private abbrev kSpec : Spec (.of K) ⟶ Spec (.of D) := Spec.map (CommRingCat.ofHom (kMap N R))

omit [NeZero N] [IsDomain R] in
private theorem levelUnit : IsUnit (N : R) := by
  have h : IsUnit (N : PrimeToLevelRing N) := by
    simpa only [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := PrimeToLevelRing N) (N : ℤ)
  simpa only [map_natCast] using h.map (algebraMap (PrimeToLevelRing N) R)

private theorem kTorsion_isFiniteSplit {F : Type} [Field F] (f : R →+* F) (hf : Function.Injective f)
    (ζ : Rˣ) (hζ : (cyclotomic N R).IsRoot (ζ : R)) :
    let W := tateKummerFractionCurve R N (NeZero.ne N)
    let g := (W.toEllipticCurveGeom.torsion (N : ℤ)).X.hom
    let := tateFieldSectionsAlgebra g
    Algebra.IsFiniteSplit K Γ((W.toEllipticCurveGeom.torsion (N : ℤ)).X.left, ⊤) := by
  classical
  let W := tateKummerFractionCurve R N (NeZero.ne N)
  let g := (W.toEllipticCurveGeom.torsion (N : ℤ)).X.hom
  let := tateFieldSectionsAlgebra g
  have hNint : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have : IsFinite g := W.toEllipticCurveGeom.isFinite_torsion_hom hNint
  obtain ⟨s⟩ : Nonempty (Spec (.of K)) := inferInstance
  apply tateFieldSections_isFiniteSplit_of_card g s
  rw [W.toEllipticCurveGeom.finrank_torsion_hom hNint s, Int.natAbs_natCast]
  change N ^ 2 ≤ Nat.card (𝟙_ (Over (Spec (.of K))) ⟶ (W.toEllipticCurveGeom.torsion (N : ℤ)).X)
  rw [Nat.card_congr (W.toEllipticCurveGeomTorsionPointsMulEquiv (N : ℤ)).toEquiv]
  change N ^ 2 ≤ Nat.card (Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ))
  exact (natCard_tateKummerFractionCurve_torsion f hf N (levelUnit N R) ζ hζ).ge

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem markingField_isFiniteSplit {F : Type} [Field F] (f : R →+* F) (hf : Function.Injective f)
    (ζ : Rˣ) (hζ : (cyclotomic N R).IsRoot (ζ : R)) :
    let ZK := (Over.pullback (kSpec N R)).obj Z
    let := tateFieldSectionsAlgebra ZK.hom
    Algebra.IsFiniteSplit K Γ(ZK.left, ⊤) := by
  let W := puncturedTateCurve R
  let WK := tateKummerFractionCurve R N (NeZero.ne N)
  let TK := (WK.toEllipticCurveGeom.torsion (N : ℤ)).X
  let T := (W.toEllipticCurveGeom.torsion (N : ℤ)).X
  let v := kSpec N R
  let P := (Over.pullback v).obj T
  let ZK := (Over.pullback v).obj Z
  have hNint : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have : IsFinite T.hom := W.toEllipticCurveGeom.isFinite_torsion_hom hNint
  have : IsFinite P.hom := inferInstanceAs (IsFinite (pullback.snd T.hom v))
  let b := isPullback_torsionMap (N : ℤ)
    (W.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange (kMap N R))
    (W.zero_toEllipticCurveGeomIso_hom_projModelBaseChange (kMap N R))
  let e : TK.left ≅ P.left := b.isoPullback
  have he : e.inv ≫ TK.hom = P.hom := by
    change e.inv ≫ TK.hom = pullback.snd T.hom v
    rw [← b.isoPullback_hom_snd, Iso.inv_hom_id_assoc]
  have hP := tateFieldSections_isFiniteSplit_of_iso TK.hom P.hom e.symm he
    (kTorsion_isFiniteSplit N R f hf ζ hζ)
  let i : Z ⟶ T := naiveLocusι ((E).curve.torsionPointHom N)
  have : IsOpenImmersion i.left :=
    inferInstanceAs (IsOpenImmersion (naiveLocusOpens ((E).curve.torsionPointHom N)).ι)
  let iK := (Over.pullback v).map i
  have hOpen : IsOpenImmersion iK.left := MorphismProperty.of_isPullback
    (Over.isPullback_pullback_map_left v i).flip (inferInstance : IsOpenImmersion i.left)
  have hArt : IsLocallyArtinian P.left := IsLocallyArtinian.of_locallyQuasiFinite P.hom
  have : IsClosedImmersion iK.left := .of_isPreimmersion _ (isClosed_discrete _)
  exact tateFieldSections_isFiniteSplit_of_closedImmersion P.hom ZK.hom iK.left (Over.w iK) hP

set_option backward.isDefEq.respectTransparency false in
/-- The actual punctured modular scheme splits over the Kummer fraction field. The exact-order
locus in the rational torsion is split, and its surjective sign quotient remains split. -/
theorem puncturedTateModularScheme_kummer_isFiniteSplit_of_signComparison
    (hN : 4 ≤ N) (hSign : HasPuncturedSignComparison N) {F : Type} [Field F] (f : R →+* F) (hf : Function.Injective f)
    (ζ : Rˣ) (hζ : (cyclotomic N R).IsRoot (ζ : R)) :
    let v := kSpec N R
    let g := pullback.snd p v
    let := tateFieldSectionsAlgebra g
    Algebra.IsFiniteSplit K Γ(pullback p v, ⊤) := by
  let v := kSpec N R
  let g := pullback.snd p v
  have ⟨_, _⟩ := puncturedTateModularPullback_finite_etale_of_signComparison N R hN hSign
  have : IsFinite p := inferInstance
  have : Etale p := inferInstance
  have : IsFinite g := inferInstanceAs (IsFinite (pullback.snd p v))
  have : Etale g := inferInstanceAs (Etale (pullback.snd p v))
  let m := naiveLevelCoverToModularPullback N E hN
  have hm : m ≫ p = (Z).hom := by
    unfold m naiveLevelCoverToModularPullback
    exact pullback.lift_snd _ _ _
  have hcmp : IsIso (naiveLevelSignQuotientToModularPullback N E hN) :=
    hSign R hN
  have : Surjective m := by
    change Surjective (naiveLevelCoverToModularPullback N E hN)
    rw [← naiveLevelSignProjection_comp_toModularPullback]
    infer_instance
  let i : Z ⟶ Over.mk p := Over.homMk m hm
  let iK := (Over.pullback v).map i
  have : Surjective iK.left := MorphismProperty.of_isPullback
    (Over.isPullback_pullback_map_left v i).flip (inferInstance : Surjective m)
  exact tateFieldSections_isFiniteSplit_of_surjective g _ iK.left (Over.w iK)
    (markingField_isFiniteSplit N R f hf ζ hζ)

/-- The even-level form of the punctured sign comparison result. -/
theorem puncturedTateModularScheme_kummer_isFiniteSplit
    (hN : 4 ≤ N) (hEven : 2 ∣ N) {F : Type} [Field F] (f : R →+* F) (hf : Function.Injective f)
    (ζ : Rˣ) (hζ : (cyclotomic N R).IsRoot (ζ : R)) :
    let v := kSpec N R
    let g := pullback.snd p v
    let := tateFieldSectionsAlgebra g
    Algebra.IsFiniteSplit K Γ(pullback p v, ⊤) :=
  puncturedTateModularScheme_kummer_isFiniteSplit_of_signComparison N R hN (hasPuncturedSignComparison_of_even_level N hEven)
    f hf ζ hζ

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate algebra of the actual punctured modular pullback is split after adjoining
the Kummer period root and passing to its fraction field. -/
theorem puncturedTateModularAlgebra_isFiniteSplit_kummerFraction_of_signComparison
    (hN : 4 ≤ N) (hSign : HasPuncturedSignComparison N) {F : Type} [Field F] (f : R →+* F) (hf : Function.Injective f)
    (ζ : Rˣ) (hζ : (cyclotomic N R).IsRoot (ζ : R)) :
    let := (kMap N R).toAlgebra
    Algebra.IsFiniteSplit K (K ⊗[D] PuncturedTateModularRing N R) := by
  let := (kMap N R).toAlgebra
  let B := PuncturedTateModularRing N R
  let v := kSpec N R
  let g := pullback.snd p v
  have ⟨_, _⟩ := puncturedTateModularPullback_finite_etale_of_signComparison N R hN hSign
  have : IsFinite p := inferInstance
  have : IsAffine M := isAffine_of_isAffineHom p
  have hp : p = (M).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap D B)) := by
    have ha : CommRingCat.ofHom (algebraMap D B) = (Scheme.ΓSpecIso (.of D)).inv ≫ (p).appTop := rfl
    rw [Scheme.isoSpec_hom, ha, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  obtain ⟨e, _, he⟩ := Scheme.Hom.exists_pullback_isoSpec_tensorProduct p v (.of D) (.of K) (.of B)
    (Iso.refl _) (M).isoSpec (Iso.refl _) (by simpa only [Iso.refl_hom, Category.comp_id] using hp)
    (by change v ≫ 𝟙 _ = 𝟙 _ ≫ v; simp)
  apply tateField_isFiniteSplit_of_SpecSections
  apply tateFieldSections_isFiniteSplit_of_iso g _ e.symm
  · change e.inv ≫ pullback.snd p v = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : K →+* K ⊗[D] B))
    simpa only [Iso.refl_inv, Category.comp_id] using he
  · exact puncturedTateModularScheme_kummer_isFiniteSplit_of_signComparison N R hN hSign f hf ζ hζ

/-- The even-level form of the punctured sign comparison result. -/
theorem puncturedTateModularAlgebra_isFiniteSplit_kummerFraction
    (hN : 4 ≤ N) (hEven : 2 ∣ N) {F : Type} [Field F] (f : R →+* F) (hf : Function.Injective f)
    (ζ : Rˣ) (hζ : (cyclotomic N R).IsRoot (ζ : R)) :
    let := (kMap N R).toAlgebra
    Algebra.IsFiniteSplit K (K ⊗[D] PuncturedTateModularRing N R) :=
  puncturedTateModularAlgebra_isFiniteSplit_kummerFraction_of_signComparison N R hN (hasPuncturedSignComparison_of_even_level N hEven)
    f hf ζ hζ

#print axioms puncturedTateModularScheme_kummer_isFiniteSplit
#print axioms puncturedTateModularScheme_kummer_isFiniteSplit_of_signComparison
#print axioms puncturedTateModularAlgebra_isFiniteSplit_kummerFraction
#print axioms puncturedTateModularAlgebra_isFiniteSplit_kummerFraction_of_signComparison

end
end NajmanSupersingular.YOneModel
