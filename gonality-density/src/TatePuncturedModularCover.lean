import ModularJLineNormalization
import TateJLinePunctured
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Etale.Locus

/-!
# The exact-order Tate level cover on the punctured disk

The elliptic Tate curve on the punctured formal disk has a finite étale scheme of
points of naive exact order `N` when `N` is invertible. Its tautological point gives
an actual morphism to the pullback of the fine modular j-map on that disk.
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry EllipticCurveGeom

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]

private def jPointOn (T : Scheme) (a : T ⟶ levelInvertBase N) (j : Γ(T, ⊤)) :
    T ⟶ projectiveLine (PrimeToLevelRing N) :=
  let := a.sectionsAlgebra ⊤
  T.toSpecΓ ≫ projectiveLine.polynomialPoint _ (algebraMap _ _) 0 j

omit [NeZero N] in
set_option backward.isDefEq.respectTransparency false in
private theorem jPointOn_comp {S T : Scheme} (f : S ⟶ T) (a : T ⟶ levelInvertBase N)
    (j : Γ(T, ⊤)) : f ≫ jPointOn N T a j = jPointOn N S (f ≫ a) (f.appTop j) := by
  unfold jPointOn
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc]
  change S.toSpecΓ ≫ (Spec.map (CommRingCat.ofHom f.appTop.hom) ≫ _) = _
  rw [projectiveLine.SpecMap_polynomialPoint]
  congr 2
  simp only [Scheme.Hom.algebraMap_sections]
  have h : a.appLE ⊤ ⊤ (fun _ _ ↦ trivial) ≫ f.appTop =
      (f ≫ a).appLE ⊤ ⊤ (fun _ _ ↦ trivial) :=
    (congrArg (fun k : Γ(T, ⊤) ⟶ Γ(S, ⊤) ↦ a.appLE ⊤ ⊤ (fun _ _ ↦ trivial) ≫ k)
      (f.app_eq_appLE (U := ⊤))).trans (Scheme.Hom.appLE_comp_appLE f a ⊤ ⊤ ⊤ _ _)
  apply RingHom.ext
  intro x
  exact congrArg (fun k : Γ(levelInvertBase N, ⊤) ⟶ Γ(S, ⊤) ↦
    k ((Scheme.ΓSpecIso (.of (PrimeToLevelRing N))).inv x)) h

omit [NeZero N] in
private theorem jPointOn_over {S : Scheme} (a : S ⟶ levelInvertBase N) (j : Γ(S, ⊤)) :
    jPointOn N S a j ≫ (projectiveLine (PrimeToLevelRing N) ↘ levelInvertBase N) = a := by
  unfold jPointOn
  rw [Category.assoc, projectiveLine.polynomialPoint_over, Scheme.Hom.algebraMap_sections,
    CommRingCat.ofHom_hom]
  have h : a.appLE ⊤ ⊤ (fun _ _ ↦ trivial) = a.appTop := (a.app_eq_appLE (U := ⊤)).symm
  rw [h, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

omit [NeZero N] in
private theorem jPointOn_eq_iff {S : Scheme} [IsAffine S]
    (a b : S ⟶ levelInvertBase N) (j k : Γ(S, ⊤)) :
    jPointOn N S a j = jPointOn N S b k ↔ a = b ∧ j = k := by
  constructor
  · intro h
    have hbase := congrArg (fun t : S ⟶ projectiveLine (PrimeToLevelRing N) ↦
      t ≫ (projectiveLine (PrimeToLevelRing N) ↘ levelInvertBase N)) h
    rw [jPointOn_over, jPointOn_over] at hbase
    refine ⟨hbase, ?_⟩
    unfold jPointOn at h
    let := a.sectionsAlgebra ⊤
    let := b.sectionsAlgebra ⊤
    have h' := (cancel_epi S.toSpecΓ).mp h
    simp only [projectiveLine.polynomialPoint_def, cancel_mono] at h'
    have hX := congrArg (fun f : CommRingCat.of (Polynomial (PrimeToLevelRing N)) ⟶ Γ(S, ⊤) ↦
      f Polynomial.X) (Spec.map_injective h')
    change Polynomial.eval₂RingHom _ j Polynomial.X = Polynomial.eval₂RingHom _ k Polynomial.X at hX
    simpa only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] using hX
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The finite étale naive exact-order scheme of an elliptic curve over the level-invertible
base. -/
abbrev naiveLevelCover (E : EllObj (levelInvertBase N)) : Over E.base :=
  naiveLocusOver (E.curve.torsionPointHom N)

private theorem naiveLevelCover_torsion_pow (E : EllObj (levelInvertBase N))
    (x : Multiplicative (ZMod N)) : E.curve.torsionPointHom N x ^ N = 1 := by
  have hx : x ^ N = 1 := by
    change Multiplicative.ofAdd (N • x.toAdd) = Multiplicative.ofAdd 0
    simp [nsmul_eq_mul]
  rw [← map_pow, hx, map_one]

theorem naiveLevelCover_isFinite (E : EllObj (levelInvertBase N))
    (hN : ∀ y : E.base, (N : E.base.residueField y) ≠ 0) :
    IsFinite (naiveLevelCover N E).hom := by
  have := E.curve.isFinite_torsion_hom (n := N) (by exact_mod_cast NeZero.ne N)
  exact isFinite_naiveLocusOver_hom _ hN (naiveLevelCover_torsion_pow N E)

theorem naiveLevelCover_etale (E : EllObj (levelInvertBase N))
    (hN : ∀ y : E.base, (N : E.base.residueField y) ≠ 0) :
    Etale (naiveLevelCover N E).hom := by
  refine naiveLocusOver_hom_mem _ ?_ (E.curve.etale_torsion_hom_of_forall_intCast_ne_zero ?_)
  · intro _ _ _ h
    let := h
    infer_instance
  · exact fun y ↦ by exact_mod_cast hN y

/-- The `j`-map of an elliptic family over the level-invertible base, with its image in the
finite chart of the projective line. -/
def ellipticFamilyJMap (E : EllObj (levelInvertBase N)) :
    E.base ⟶ projectiveLine (PrimeToLevelRing N) := jPointOn N E.base E.structureMap E.curve.j

/-- On an affine test scheme, lying in the modular j-pullback is exactly equality over the
level-invertible base together with equality of the two j-sections. -/
theorem ellipticFamilyJMap_pullback_iff {S : Scheme} [IsAffine S]
    (E : EllObj (levelInvertBase N)) (f : S ⟶ commonYOne N) (a : S ⟶ E.base) :
    f ≫ primeToLevelModularJMap N = a ≫ ellipticFamilyJMap N E ↔
      f ≫ levelStructure N (levelInvertBase N) = a ≫ E.structureMap ∧
      f.appTop (primeToLevelModularJ N) = a.appTop E.curve.j := by
  let Y := levelFamily N (levelInvertBase N)
  change f ≫ jPointOn N Y.base Y.structureMap Y.curve.j =
    a ≫ jPointOn N E.base E.structureMap E.curve.j ↔ _
  rw [jPointOn_comp, jPointOn_comp]
  exact jPointOn_eq_iff N _ _ _ _

omit [NeZero N] in
/-- The actual j-map evaluated on an affine test is the corresponding projective
polynomial point, with coefficients pulled back from the level-invertible base. -/
theorem ellipticFamilyJMap_comp_Spec (E : EllObj (levelInvertBase N))
    {A : CommRingCat} (a : Spec A ⟶ E.base) :
    a ≫ ellipticFamilyJMap N E =
      projectiveLine.polynomialPoint (PrimeToLevelRing N)
        (Spec.preimage (a ≫ E.structureMap)).hom 0
          ((Scheme.ΓSpecIso A).hom (a.appTop E.curve.j)) := by
  rw [ellipticFamilyJMap, jPointOn_comp]
  unfold jPointOn
  rw [← SpecMap_ΓSpecIso_hom A]
  rw [← CommRingCat.ofHom_hom (Scheme.ΓSpecIso A).hom,
    projectiveLine.SpecMap_polynomialPoint]
  congr 1
  let c := a ≫ E.structureMap
  let f := Spec.preimage c
  have hf : Spec.map f = c := Spec.map_preimage _
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, Scheme.Hom.algebraMap_sections, CommRingCat.hom_comp]
  change (Scheme.ΓSpecIso A).hom
    (c.appLE ⊤ ⊤ (fun _ _ ↦ trivial) ((Scheme.ΓSpecIso (.of (PrimeToLevelRing N))).inv x)) = f x
  have hApp : c.appLE ⊤ ⊤ (fun _ _ ↦ trivial) = c.appTop := (c.app_eq_appLE (U := ⊤)).symm
  rw [hApp, ← hf]
  change (((Scheme.ΓSpecIso (.of (PrimeToLevelRing N))).inv ≫ (Spec.map f).appTop) ≫
    (Scheme.ΓSpecIso A).hom) x = f x
  rw [← Scheme.ΓSpecIso_inv_naturality f, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The exact-order cover has a classifying morphism to the scheme-theoretic pullback of the
modular j-map. The map remembers the tautological marked elliptic curve. -/
def naiveLevelCoverToModularPullback (E : EllObj (levelInvertBase N)) (hN : 4 ≤ N) :
    (naiveLevelCover N E).left ⟶ pullback (primeToLevelModularJMap N) (ellipticFamilyJMap N E) := by
  let T := naiveLevelCover N E
  let g := E.baseChangeFunctorHom T
  let Q := E.baseChangeFunctor.obj T
  have hP : Q.curve.IsOfNaiveExactOrder (E.naiveExactOrderPoint N) N :=
    E.isOfNaiveExactOrder_naiveExactOrderPoint N
  let c := (EllObj.existsUnique_hom_yOne hN hP).exists.choose
  let J := (levelFamily N (levelInvertBase N))
  have hj₁ : c.base.appTop J.curve.j = Q.curve.j :=
    EllipticCurveGeom.appTop_j_of_isPullback c.isPullback c.zero_total
  have hj₂ : T.hom.appTop E.curve.j = Q.curve.j :=
    EllipticCurveGeom.appTop_j_of_isPullback g.isPullback g.zero_total
  refine pullback.lift c.base T.hom ?_
  change c.base ≫ jPointOn N J.base J.structureMap J.curve.j =
    T.hom ≫ jPointOn N E.base E.structureMap E.curve.j
  rw [jPointOn_comp, jPointOn_comp, hj₁, hj₂, c.base_structureMap]
  rfl

/-- The elliptic Tate family over the punctured disk, considered over the level-invertible base. -/
def puncturedTateFamily (R : Type) [CommRing R] [Algebra (PrimeToLevelRing N) R] :
    EllObj (levelInvertBase N) where
  base := Spec (.of (PuncturedTateDisk R))
  structureMap := Spec.map (CommRingCat.ofHom
    ((algebraMap (PowerSeries R) (PuncturedTateDisk R)).comp
      (PowerSeries.C.comp (algebraMap (PrimeToLevelRing N) R))))
  curve := (puncturedTateCurve R).toEllipticCurveGeom

omit [NeZero N] in
private theorem puncturedTateFamily_level_ne_zero (R : Type) [CommRing R]
    [Algebra (PrimeToLevelRing N) R] (y : (puncturedTateFamily N R).base) :
    (N : (puncturedTateFamily N R).base.residueField y) ≠ 0 := by
  have h : IsUnit (N : PrimeToLevelRing N) := by
    simpa only [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := PrimeToLevelRing N) (N : ℤ)
  let b := (puncturedTateFamily N R).structureMap
  let x := b y
  have := x.isPrime
  have hx : IsUnit (N : (levelInvertBase N).residueField x) := by
    let r := (Scheme.Spec.residueFieldIso (.of (PrimeToLevelRing N)) x).inv
    simpa only [map_natCast] using
      (h.map (algebraMap (PrimeToLevelRing N) x.asIdeal.ResidueField)).map r.hom
  simpa only [map_natCast] using (hx.map (b.residueFieldMap y).hom).ne_zero

/-- The cover of the actual punctured Tate disk by points of exact order `N` is finite étale. -/
theorem puncturedTateNaiveLevel_finite_etale (R : Type) [CommRing R]
    [Algebra (PrimeToLevelRing N) R] :
    IsFinite (naiveLevelCover N (puncturedTateFamily N R)).hom ∧
      Etale (naiveLevelCover N (puncturedTateFamily N R)).hom :=
  ⟨naiveLevelCover_isFinite N _ (puncturedTateFamily_level_ne_zero N R),
    naiveLevelCover_etale N _ (puncturedTateFamily_level_ne_zero N R)⟩

#print axioms ellipticFamilyJMap_comp_Spec
#print axioms ellipticFamilyJMap_pullback_iff
#print axioms naiveLevelCoverToModularPullback
#print axioms puncturedTateNaiveLevel_finite_etale

end
end NajmanSupersingular.YOneModel
