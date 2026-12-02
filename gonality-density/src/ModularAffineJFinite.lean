import ModularGeometricLevelCover
import ModularJLineQuasiFinite
import TauCeti.AlgebraicGeometry.ModularCurve.LegendreLine

/-!
# Finiteness of the fine modular scheme over the affine j-line

The marked Legendre family is finite over the affine j-line and surjects onto
the fine modular scheme. The Legendre comparison uses geometric classification
also at the exceptional j-values.
-/

open AlgebraicGeometry CategoryTheory Limits Polynomial
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

private def rescalePolynomial {R : Type} [CommRing R] (c : Rˣ) : R[X] ≃ₐ[R] R[X] :=
  AlgEquiv.ofAlgHom (aeval (C (c : R) * X)) (aeval (C (↑c⁻¹ : R) * X))
    (Polynomial.algHom_ext (by simp [← mul_assoc, ← C_mul]))
    (Polynomial.algHom_ext (by simp [← mul_assoc, ← C_mul]))

/-- The j-coordinate homomorphism for the affine Legendre chart. -/
def legendreJRingHom (R : Type) [CommRing R] : R[X] →+* LegendreRing R :=
  let u : LegendreRing R := algebraMap R[X] (LegendreRing R) (X : R[X])
  Polynomial.eval₂RingHom (algebraMap R (LegendreRing R)) (256 * u)

set_option backward.isDefEq.respectTransparency false in
/-- The affine Legendre j-coordinate gives a finite injective homomorphism when two is a unit. -/
theorem legendreJRingHom_finite_injective (R : Type) [CommRing R] [Nontrivial R]
    (hc : IsUnit (256 : R)) :
    (legendreJRingHom R).Finite ∧ Function.Injective (legendreJRingHom R) := by
  let L := LegendreRing R
  let e := rescalePolynomial hc.unit
  let a : R[X] →+* L := algebraMap R[X] L
  have hm : legendreJRingHom R = a.comp e.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro x
      change (Polynomial.eval₂RingHom (algebraMap R L) _) (C x) = a (e (C x))
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change algebraMap R L x = a (e (algebraMap R R[X] x))
      rw [e.commutes]
      exact IsScalarTower.algebraMap_apply R R[X] L x
    · change (Polynomial.eval₂RingHom (algebraMap R L) _) X = a (e X)
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      have heX : e X = C (hc.unit : R) * X := by
        change (aeval (C (hc.unit : R) * X)) X = _
        exact aeval_X _
      rw [heX, map_mul]
      change 256 * a X = a (algebraMap R R[X] (hc.unit : R)) * a X
      rw [show a (algebraMap R R[X] (hc.unit : R)) = algebraMap R L (hc.unit : R) from
        (IsScalarTower.algebraMap_apply R R[X] L (hc.unit : R)).symm, hc.unit_spec, map_ofNat]
  have hf : a.Finite := by
    change (algebraMap R[X] L).Finite
    exact RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite R[X] L)
  have hi : Function.Injective a := by
    change Function.Injective (AdjoinRoot.of (legendreRelation R))
    exact AdjoinRoot.of.injective_of_monic_of_degree_pos (monic_legendreRelation R)
      (by rw [Polynomial.degree_eq_natDegree (monic_legendreRelation R).ne_zero,
        natDegree_legendreRelation]; decide)
  rw [hm]
  exact ⟨hf.comp e.toRingEquiv.finite, hi.comp e.injective⟩

variable (N : ℕ) [NeZero N]

local notation "B" => PrimeToLevelRing N

omit [NeZero N] in
private theorem primeToLevel_natCast_isUnit : IsUnit (N : B) := by
  simpa only [map_natCast] using
    IsLocalization.Away.algebraMap_isUnit (S := B) (N : ℤ)

omit [NeZero N] in
private theorem primeToLevel_two_isUnit (hEven : 2 ∣ N) : IsUnit (2 : B) :=
  isUnit_of_dvd_unit (by
    obtain ⟨m, hm⟩ := hEven
    refine ⟨(m : B), ?_⟩
    rw [hm, Nat.cast_mul]
    norm_num) (primeToLevel_natCast_isUnit N)

omit [NeZero N] in
private theorem primeToLevel_level_nonzero (x : levelInvertBase N) :
    (N : (levelInvertBase N).residueField x) ≠ 0 := by
  let : x.asIdeal.IsPrime := x.isPrime
  let r := (Scheme.Spec.residueFieldIso (.of B) x).inv
  exact (show IsUnit (N : (levelInvertBase N).residueField x) from by
    simpa only [map_natCast] using
      ((primeToLevel_natCast_isUnit N).map (algebraMap B x.asIdeal.ResidueField)).map r.hom).ne_zero

/-- The universal j-invariant, as a morphism to the affine j-line. -/
def primeToLevelModularAffineJMap : commonYOne N ⟶ Spec (.of B[X]) :=
  letI := (levelStructure N (levelInvertBase N)).sectionsAlgebra ⊤
  (commonYOne N).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (Polynomial.eval₂RingHom (algebraMap _ _) (primeToLevelModularJ N)))

theorem primeToLevelModularAffineJMap_comp :
    primeToLevelModularAffineJMap N ≫ projectiveLine.polynomialChartι B 0 =
      primeToLevelModularJMap N := by
  unfold primeToLevelModularAffineJMap primeToLevelModularJMap
  rw [Category.assoc]
  rfl

omit [NeZero N] in
private def legendreFamily (hEven : 2 ∣ N) : EllObj (levelInvertBase N) :=
  letI := (primeToLevel_two_isUnit N hEven).invertible
  { base := Spec (.of (LegendreRing B))
    structureMap := Spec.map (CommRingCat.ofHom (algebraMap B (LegendreRing B)))
    curve := (freyCurve (1 : LegendreRing B) (-LegendreRing.lambda B)).toEllipticCurveGeom }

/-- The Legendre map from the lambda-line to the affine j-line. -/
def legendreAffineJMap : Spec (.of (LegendreRing B)) ⟶ Spec (.of B[X]) :=
  Spec.map (CommRingCat.ofHom (legendreJRingHom B))

omit [NeZero N] in
private theorem legendreFamilyJMap_eq (hEven : 2 ∣ N) :
    ellipticFamilyJMap N (legendreFamily N hEven) =
      legendreAffineJMap N ≫ projectiveLine.polynomialChartι B 0 := by
  let L := LegendreRing B
  let := (primeToLevel_two_isUnit N hEven).invertible
  let W : WeierstrassCurve L := freyCurve 1 (-LegendreRing.lambda B)
  have h := ellipticFamilyJMap_comp_Spec N (legendreFamily N hEven) (𝟙 (Spec (.of L)))
  change ellipticFamilyJMap N (legendreFamily N hEven) =
    projectiveLine.polynomialPoint B (Spec.preimage
      (Spec.map (CommRingCat.ofHom (algebraMap B L)))).hom 0
      ((Scheme.ΓSpecIso (.of L)).hom W.toEllipticCurveGeom.j) at h
  rw [h, Spec.preimage_map, W.j_toEllipticCurveGeom]
  simp only [Iso.inv_hom_id_apply]
  have hW : W.j = 256 * algebraMap B[X] L X := LegendreRing.freyCurve_one_neg_lambda_j B
  rw [hW]
  rfl

private theorem legendreAffineJMap_isFinite_surjective (hEven : 2 ∣ N) :
    IsFinite (legendreAffineJMap N) ∧ Surjective (legendreAffineJMap N) := by
  have hc : IsUnit (256 : B) := by
    simpa only [show (2 : B) ^ 8 = 256 by norm_num] using (primeToLevel_two_isUnit N hEven).pow 8
  have : IsDomain B := IsLocalization.Away.isDomain (S := B)
    (by exact_mod_cast NeZero.ne N : (N : ℤ) ≠ 0)
  obtain ⟨hfin, hinj⟩ := legendreJRingHom_finite_injective B hc
  exact ⟨(IsFinite.SpecMap_iff _).mpr hfin, ⟨(RingHom.finite_iff_isIntegral_and_finiteType.mp hfin).1.comap_surjective hinj⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual fine modular j-map is finite over the affine j-line at every even level
at least four. In particular this includes the exceptional j-values in characteristic three. -/
theorem primeToLevelModularAffineJMap_isFinite (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    IsFinite (primeToLevelModularAffineJMap N) := by
  let E := legendreFamily N hEven
  let Z := naiveLevelCover N E
  let F := pullback (primeToLevelModularJMap N) (ellipticFamilyJMap N E)
  let e := naiveLevelCoverToModularPullback N E hN
  let g := e ≫ pullback.fst (primeToLevelModularJMap N) (ellipticFamilyJMap N E)
  let j := primeToLevelModularAffineJMap N
  let l := legendreAffineJMap N
  let i := projectiveLine.polynomialChartι B 0
  have hl : ellipticFamilyJMap N E = l ≫ i := legendreFamilyJMap_eq N hEven
  have hj : j ≫ i = primeToLevelModularJMap N := primeToLevelModularAffineJMap_comp N
  have hs : e ≫ pullback.snd (primeToLevelModularJMap N) (ellipticFamilyJMap N E) = Z.hom := by
    unfold e naiveLevelCoverToModularPullback
    exact pullback.lift_snd _ _ _
  obtain ⟨hLegFin, hLegSurj⟩ := legendreAffineJMap_isFinite_surjective N hEven
  let : IsFinite l := hLegFin
  have : Surjective e := by
    constructor
    intro x
    let a := F.fromSpecAlgebraicClosure x
    obtain ⟨b, hb⟩ := modularPullback_geometric_lifts_to_marking N E hN a
    exact ⟨b (IsLocalRing.closedPoint _), by
      rw [← Scheme.Hom.comp_apply, hb, Scheme.fromSpecAlgebraicClosure_apply]⟩
  have : Surjective (pullback.fst (primeToLevelModularJMap N) (ellipticFamilyJMap N E)) := by
    constructor
    intro x
    obtain ⟨z, hz⟩ := hLegSurj.surj (j x)
    have hEq : primeToLevelModularJMap N x = ellipticFamilyJMap N E z := by
      rw [← hj, hl, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact congrArg i hz.symm
    obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback (primeToLevelModularJMap N) (ellipticFamilyJMap N E)) x z hEq
    exact ⟨w, hw⟩
  have : Surjective g := inferInstance
  have hgj : g ≫ j = Z.hom ≫ l := by
    apply (cancel_mono i).mp
    simp only [Category.assoc, hj, ← hl, g, pullback.condition, ← hs]
  have : IsFinite Z.hom := naiveLevelCover_isFinite N E fun x ↦
    E.structureMap.natCast_residueField_ne_zero_iff.mpr (primeToLevel_level_nonzero N _)
  have : IsFinite (g ≫ j) := hgj ▸ inferInstance
  have hclosed : UniversallyClosed j := UniversallyClosed.of_comp_surjective g j
  have : IsAffineHom (j ≫ i) := hj ▸ inferInstance
  have : IsAffineHom j := IsAffineHom.of_comp j i
  have : LocallyOfFiniteType (j ≫ i) := by
    rw [hj]
    let p := projectiveLine B ↘ levelInvertBase N
    have : LocallyOfFiniteType (primeToLevelModularJMap N ≫ p) := by
      rw [primeToLevelModularJMap_comp]
      let := smoothOfRelativeDimension_one_levelInvertBase N hN
      have : Smooth (levelStructure N (levelInvertBase N)) := SmoothOfRelativeDimension.smooth 1 _
      infer_instance
    exact locallyOfFiniteType_of_comp _ p
  have : LocallyOfFiniteType j := locallyOfFiniteType_of_comp j i
  exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨{ toUniversallyClosed := hclosed }, inferInstance⟩

#print axioms primeToLevelModularAffineJMap_isFinite

end
end NajmanSupersingular.YOneModel
