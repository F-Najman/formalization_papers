import ModularAffineJFinite

/-! # Finite descent from an elliptic family on the affine j-line -/

open AlgebraicGeometry CategoryTheory Limits Polynomial
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]

local notation "B" => PrimeToLevelRing N

omit [NeZero N] in
private theorem primeToLevel_natCast_isUnit : IsUnit (N : B) := by
  simpa only [map_natCast] using
    IsLocalization.Away.algebraMap_isUnit (S := B) (N : ℤ)

omit [NeZero N] in
private theorem primeToLevel_level_nonzero (x : levelInvertBase N) :
    (N : (levelInvertBase N).residueField x) ≠ 0 := by
  let : x.asIdeal.IsPrime := x.isPrime
  let r := (Scheme.Spec.residueFieldIso (.of B) x).inv
  exact (show IsUnit (N : (levelInvertBase N).residueField x) from by
    simpa only [map_natCast] using
      ((primeToLevel_natCast_isUnit N).map (algebraMap B x.asIdeal.ResidueField)).map r.hom).ne_zero

set_option backward.isDefEq.respectTransparency false in
/-- A finite surjective elliptic family on an open chart gives finiteness of
the fine modular j-map over that chart. -/
theorem primeToLevelModularAffineJMap_isFinite_over_of_family (hN : 4 ≤ N)
    {U : Scheme} (u : U ⟶ Spec (.of B[X])) [IsOpenImmersion u]
    (E : EllObj (levelInvertBase N)) (l : E.base ⟶ U)
    [IsFinite l] [Surjective l]
    (hl : ellipticFamilyJMap N E = l ≫ u ≫ projectiveLine.polynomialChartι B 0) :
    IsFinite (pullback.fst u (primeToLevelModularAffineJMap N)) := by
  let Z := naiveLevelCover N E
  let F := pullback (primeToLevelModularJMap N) (ellipticFamilyJMap N E)
  let e := naiveLevelCoverToModularPullback N E hN
  let g := e ≫ pullback.fst (primeToLevelModularJMap N) (ellipticFamilyJMap N E)
  let j := primeToLevelModularAffineJMap N
  let i := projectiveLine.polynomialChartι B 0
  have hj : j ≫ i = primeToLevelModularJMap N := primeToLevelModularAffineJMap_comp N
  have hs : e ≫ pullback.snd (primeToLevelModularJMap N) (ellipticFamilyJMap N E) = Z.hom := by
    unfold e naiveLevelCoverToModularPullback
    exact pullback.lift_snd _ _ _
  have : Surjective e := by
    constructor
    intro x
    let a := F.fromSpecAlgebraicClosure x
    obtain ⟨b, hb⟩ := modularPullback_geometric_lifts_to_marking N E hN a
    exact ⟨b (IsLocalRing.closedPoint _), by
      rw [← Scheme.Hom.comp_apply, hb, Scheme.fromSpecAlgebraicClosure_apply]⟩
  have hgj : g ≫ j = (Z.hom ≫ l) ≫ u := by
    apply (cancel_mono i).mp
    simp only [Category.assoc, hj, g, pullback.condition, ← hs]
    exact congrArg (fun a : E.base ⟶ projectiveLine B ↦
      e ≫ pullback.snd (primeToLevelModularJMap N) (ellipticFamilyJMap N E) ≫ a) hl
  let m := pullback.lift (Z.hom ≫ l) g hgj.symm
  have : Surjective m := by
    constructor
    intro y
    let x := pullback.snd u j y
    obtain ⟨z, hz⟩ := (inferInstance : Surjective l).surj (pullback.fst u j y)
    have hEq : primeToLevelModularJMap N x = ellipticFamilyJMap N E z := by
      rw [← hj, hl, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
        Scheme.Hom.comp_apply, hz]
      apply congrArg i
      exact congrArg (fun f : pullback u j ⟶ _ ↦ f y) pullback.condition.symm
    obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback (primeToLevelModularJMap N) (ellipticFamilyJMap N E)) x z hEq
    obtain ⟨v, hv⟩ := (inferInstance : Surjective e).surj w
    refine ⟨v, (pullback.snd u j).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
    exact congrArg (pullback.fst (primeToLevelModularJMap N) (ellipticFamilyJMap N E)) hv |>.trans hw
  have : IsFinite Z.hom := naiveLevelCover_isFinite N E fun x ↦
    E.structureMap.natCast_residueField_ne_zero_iff.mpr (primeToLevel_level_nonzero N _)
  have : IsFinite (m ≫ pullback.fst u j) := by
    rw [show m ≫ pullback.fst u j = Z.hom ≫ l from pullback.lift_fst _ _ _]
    infer_instance
  have hclosed : UniversallyClosed (pullback.fst u j) :=
    UniversallyClosed.of_comp_surjective m _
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
  change IsFinite (pullback.fst u j)
  have : IsAffineHom (pullback.fst u j) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback u j).flip ‹IsAffineHom j›
  exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨{ toUniversallyClosed := hclosed }, inferInstance⟩

/-- A finite surjective family on the full affine j-line gives finiteness of
the fine modular j-map. -/
theorem primeToLevelModularAffineJMap_isFinite_of_family (hN : 4 ≤ N)
    (E : EllObj (levelInvertBase N)) (l : E.base ⟶ Spec (.of B[X]))
    [IsFinite l] [Surjective l]
    (hl : ellipticFamilyJMap N E = l ≫ projectiveLine.polynomialChartι B 0) :
    IsFinite (primeToLevelModularAffineJMap N) := by
  let j := primeToLevelModularAffineJMap N
  have h := primeToLevelModularAffineJMap_isFinite_over_of_family N hN (𝟙 _) E l (by simpa using hl)
  have : IsIso (pullback.snd (𝟙 _) j) := inferInstance
  have he : inv (pullback.snd (𝟙 _) j) ≫ pullback.fst (𝟙 _) j = j := by
    have H : pullback.fst (𝟙 _) j = pullback.snd (𝟙 _) j ≫ j :=
      (Category.comp_id _).symm.trans pullback.condition
    rw [H, IsIso.inv_hom_id_assoc]
  change IsFinite j
  rw [← he]
  have : IsFinite (pullback.fst (𝟙 _) j) := h
  infer_instance

omit [NeZero N] in
/-- The affine j-coordinate homomorphism of an elliptic Weierstrass family. -/
def weierstrassAffineJRingHom {R : Type} [CommRing R] [Algebra B R]
    (W : WeierstrassCurve R) [W.IsElliptic] : B[X] →+* R :=
  Polynomial.eval₂RingHom (algebraMap B R) W.j

omit [NeZero N] in
/-- The affine j-coordinate of an elliptic Weierstrass family is evaluation at its
equation's j-invariant. -/
theorem ellipticFamilyJMap_weierstrass_eq {R : Type} [CommRing R] [Algebra B R]
    (W : WeierstrassCurve R) [W.IsElliptic] :
    ellipticFamilyJMap N
      ({ base := Spec (.of R), structureMap := Spec.algebraMap B R,
         curve := W.toEllipticCurveGeom } : EllObj (levelInvertBase N)) =
      Spec.map (CommRingCat.ofHom (weierstrassAffineJRingHom N W)) ≫
        projectiveLine.polynomialChartι B 0 := by
  let E : EllObj (levelInvertBase N) :=
    { base := Spec (.of R), structureMap := Spec.algebraMap B R, curve := W.toEllipticCurveGeom }
  have h := ellipticFamilyJMap_comp_Spec N E (𝟙 (Spec (.of R)))
  change ellipticFamilyJMap N E =
    projectiveLine.polynomialPoint B (Spec.preimage (Spec.algebraMap B R)).hom 0
      ((Scheme.ΓSpecIso (.of R)).hom W.toEllipticCurveGeom.j) at h
  rw [h, Spec.algebraMap, Spec.preimage_map, W.j_toEllipticCurveGeom]
  simp only [Iso.inv_hom_id_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A finite injective j-coordinate homomorphism of an elliptic Weierstrass family
suffices for finiteness of the affine j-map at the given level. -/
theorem primeToLevelModularAffineJMap_isFinite_of_weierstrass (hN : 4 ≤ N)
    {R : Type} [CommRing R] [Algebra B R] (W : WeierstrassCurve R) [W.IsElliptic]
    (hFinite : @RingHom.Finite B[X] R _ _ (weierstrassAffineJRingHom N W))
    (hInjective : Function.Injective (weierstrassAffineJRingHom N W)) :
    IsFinite (primeToLevelModularAffineJMap N) := by
  let E : EllObj (levelInvertBase N) :=
    { base := Spec (.of R), structureMap := Spec.algebraMap B R, curve := W.toEllipticCurveGeom }
  let l : E.base ⟶ Spec (.of B[X]) :=
    Spec.map (CommRingCat.ofHom (weierstrassAffineJRingHom N W))
  have : IsFinite l := (IsFinite.SpecMap_iff _).mpr hFinite
  have : Surjective l :=
    ⟨(RingHom.finite_iff_isIntegral_and_finiteType.mp hFinite).1.comap_surjective hInjective⟩
  exact primeToLevelModularAffineJMap_isFinite_of_family N hN E l (ellipticFamilyJMap_weierstrass_eq N W)

#print axioms primeToLevelModularAffineJMap_isFinite_of_family
#print axioms ellipticFamilyJMap_weierstrass_eq
#print axioms primeToLevelModularAffineJMap_isFinite_of_weierstrass

end
end NajmanSupersingular.YOneModel
