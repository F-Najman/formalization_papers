import Theorem13bArithmeticJ
import Theorem13bCuspRelativeCover
import Theorem13bArithmetic
import ModularGeometricJClassification

/-! The canonical comparison morphism from the relative full Tate marking cover to
the pullback of the arithmetic full-level j-map on the punctured Tate disk. -/

open AlgebraicGeometry CategoryTheory Limits Polynomial Opposite
open TauCeti TauCeti.AlgebraicGeometry TheoremTwelve.ArithmeticFull SectionFive.GoodPrime
open NajmanSupersingular.YOneModel ModuliProblem
open scoped PowerSeries

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev coordinates {X : Scheme} {R : CommRingCat} (f : X ⟶ Spec R) :
    R ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso R).inv ≫ f.appTop

private theorem coordinates_comp {X Y : Scheme} {R : CommRingCat} (a : X ⟶ Y) (f : Y ⟶ Spec R) :
    coordinates (a ≫ f) = coordinates f ≫ a.appTop := by simp [coordinates]

private theorem coordinates_specMap {X : Scheme} {R S : CommRingCat} (a : R ⟶ S) (f : X ⟶ Spec S) :
    coordinates (f ≫ Spec.map a) = a ≫ coordinates f := by
  simp only [coordinates, Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]

private theorem polynomial_ext {X : Scheme} {A : Type} [CommRing A] (f h : X ⟶ Spec (.of A[X]))
    (hc : f ≫ Spec.algebraMap A A[X] = h ≫ Spec.algebraMap A A[X])
    (hx : coordinates f Polynomial.X = coordinates h Polynomial.X) : f = h := by
  have he : coordinates f = coordinates h := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · have h' := congrArg coordinates hc
      change coordinates (f ≫ Spec.map _) = coordinates (h ≫ Spec.map _) at h'
      rw [coordinates_specMap, coordinates_specMap] at h'
      exact fun a ↦ congrArg (fun w : CommRingCat.of A ⟶ Γ(X,⊤) ↦ w a) h'
    · exact hx
  calc
    f = X.toSpecΓ ≫ Spec.map (coordinates f) := by
      rw [coordinates, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
    _ = X.toSpecΓ ≫ Spec.map (coordinates h) := by rw [he]
    _ = h := by
      rw [coordinates, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (hg : ¬ p ∣ N) (hl : 4 ≤ N)
local notation "R" => DVR p
local notation "B" => PrimeToLevelRing N
local notation "S" => Spec (CommRingCat.of (DVR p))
local notation "π₁" => levelProjection N (baseMap p N hg)
local notation "m" => goodPrimeAffineJ N p hg hl

private theorem primeToLevel_coordinate_j :
    coordinates (primeToLevelModularAffineJMap N) Polynomial.X = primeToLevelModularJ N := by
  let _ := (levelStructure N (levelInvertBase N)).sectionsAlgebra ⊤
  unfold primeToLevelModularAffineJMap
  rw [coordinates_specMap]
  simp [coordinates, Scheme.toSpecΓ_appTop]

private theorem arithmeticCoordinateJ : coordinates m Polynomial.X = (goodPrimeFamily N p hg hl).curve.j := by
  let a : CommRingCat.of B[X] ⟶ CommRingCat.of R[X] := CommRingCat.ofHom (Polynomial.mapRingHom (coefficientMap p N hg))
  have H := (isPullback_goodPrimeYOneAffineJ N p hg).w
  change π₁ ≫ primeToLevelModularAffineJMap N = goodPrimeYOneAffineJ N p hg ≫ Spec.map a at H
  have H' := congrArg (fun f ↦ coordinates f Polynomial.X) H
  rw [coordinates_specMap, coordinates_comp] at H'
  change (π₁).appTop (coordinates (primeToLevelModularAffineJMap N) Polynomial.X) =
    coordinates (goodPrimeYOneAffineJ N p hg) (a Polynomial.X) at H'
  rw [primeToLevel_coordinate_j N] at H'
  change (π₁).appTop (primeToLevelModularJ N) = coordinates (goodPrimeYOneAffineJ N p hg) (Polynomial.map _ Polynomial.X) at H'
  rw [Polynomial.map_X, primeToLevelModularJ, levelProjection_j] at H'
  rw [goodPrimeAffineJ, coordinates_comp, CommRingCat.comp_apply, ← H']
  let k := IgusaTameForgetOne.forgetFamilyHom
    (represents N (goodPrimeLevel N p hg) ((by decide : 3 ≤ 4).trans hl))
    (ModuliProblem.gammaOneNaiveRepresentableBy («B» := S) hl) (firstGenerator N (goodPrimeLevel N p hg))
  exact EllipticCurveGeom.appTop_j_of_isPullback k.isPullback k.zero_total

variable (C : Type) [CommRing C] [Algebra (DVR p) C] [Algebra (PrimeToLevelRing N) C]

local notation "D" => PuncturedTateDisk C
local notation "W" => puncturedTateCurve C

private abbrev tateCoefficientMap : R →+* D :=
  ((algebraMap C⟦X⟧ D).comp PowerSeries.C).comp (algebraMap R C)

private abbrev tateStructure : Spec (.of D) ⟶ S :=
  Spec.map (CommRingCat.ofHom (tateCoefficientMap p C))

private abbrev tateDVRFamily : EllObj S where
  base := Spec (.of D)
  structureMap := tateStructure p C
  curve := (W).toEllipticCurveGeom

/-- The arithmetic punctured Tate j-value in the affine j-line. -/
def arithmeticTateAffineJ : Spec (.of D) ⟶ Spec (.of R[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
    (tateCoefficientMap p C) (W).j))

private theorem arithmeticTateAffineJ_over :
    arithmeticTateAffineJ p C ≫ Spec.algebraMap R R[X] = tateStructure p C := by
  rw [arithmeticTateAffineJ, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  ext x
  simp

private theorem arithmeticTateAffineJ_coordinate :
    coordinates (arithmeticTateAffineJ p C) Polynomial.X = (tateDVRFamily p C).curve.j := by
  change (((Scheme.ΓSpecIso (.of R[X])).inv ≫
    (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
      (tateCoefficientMap p C) (W).j))).appTop) Polynomial.X) = (W).toEllipticCurveGeom.j
  rw [← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply, (W).j_toEllipticCurveGeom]
  simp

private abbrev levelData := gammaRelRepData S N

private abbrev relativeDrinfeld : Over (tateDVRFamily p C).base :=
  (levelData N p).rep (tateDVRFamily p C)

private abbrev markedFamily : EllObj S :=
  (tateDVRFamily p C).baseChangeFunctor.obj (relativeDrinfeld N p C)

private def markClassifying : markedFamily N p C ⟶ goodPrimeFamily N p hg hl :=
  (represents N (goodPrimeLevel N p hg) ((by decide : 3 ≤ 4).trans hl)).homEquiv.symm
    ((levelData N p).universal (tateDVRFamily p C))

private theorem markClassifying_j :
    (markClassifying N p hg hl C).base ≫ m =
      (relativeDrinfeld N p C).hom ≫ arithmeticTateAffineJ p C := by
  let c := markClassifying N p hg hl C
  let a := (tateDVRFamily p C).baseChangeFunctorHom (relativeDrinfeld N p C)
  apply polynomial_ext
  · rw [Category.assoc, goodPrimeAffineJ_over, c.base_structureMap,
      Category.assoc, arithmeticTateAffineJ_over]
    exact a.base_structureMap
  · rw [coordinates_comp, coordinates_comp]
    change c.base.appTop (coordinates m Polynomial.X) =
      a.base.appTop (coordinates (arithmeticTateAffineJ p C) Polynomial.X)
    rw [arithmeticCoordinateJ, arithmeticTateAffineJ_coordinate]
    exact (EllipticCurveGeom.appTop_j_of_isPullback c.isPullback c.zero_total).trans
      (EllipticCurveGeom.appTop_j_of_isPullback a.isPullback a.zero_total).symm

/-- The relative Drinfeld Tate marking classifies a point of the actual arithmetic full-level
punctured pullback. This is the comparison before dividing out by automorphisms of the
underlying Tate curve. -/
def arithmeticFullTateComparison :
    (puncturedTateBasisCover N C).left ⟶ pullback m (arithmeticTateAffineJ p C) :=
  pullback.lift (markClassifying N p hg hl C).base (relativeDrinfeld N p C).hom
    (markClassifying_j N p hg hl C)

@[reassoc]
theorem arithmeticFullTateComparison_over :
    arithmeticFullTateComparison N p hg hl C ≫ pullback.snd m (arithmeticTateAffineJ p C) =
      (puncturedTateBasisCover N C).hom :=
  pullback.lift_snd _ _ _

private theorem arithmeticFullTateComparison_on_first
    {L : Type} [Field L]
    {a : Spec (.of L) ⟶ Spec (.of D)}
    (z : Over.mk a ⟶ relativeDrinfeld N p C) :
    z.left ≫ arithmeticFullTateComparison N p hg hl C ≫
      pullback.fst m (arithmeticTateAffineJ p C) =
      ((tateDVRFamily p C).baseChangeFunctor.map z ≫ markClassifying N p hg hl C).base := by
  rw [arithmeticFullTateComparison, pullback.lift_fst, EllObj.comp_base]
  rfl

/-- Over algebraically closed fields, the full-level Tate comparison lifts every point of the
actual arithmetic punctured j-pullback. -/
theorem arithmeticFullTateComparison_lifts_geometric_point {L : Type} [Field L] [IsAlgClosed L]
    (x : Spec (.of L) ⟶ pullback m (arithmeticTateAffineJ p C)) :
    ∃ z : Spec (.of L) ⟶ (puncturedTateBasisCover N C).left,
      z ≫ arithmeticFullTateComparison N p hg hl C = x := by
  let E := tateDVRFamily p C
  let Y := goodPrimeFamily N p hg hl
  let a := x ≫ pullback.snd m (arithmeticTateAffineJ p C)
  let u := x ≫ pullback.fst m (arithmeticTateAffineJ p C)
  let T := Over.mk a
  let X := E.baseChangeFunctor.obj T
  let V := Y.baseChangeFunctor.obj (Over.mk u)
  let k := E.baseChangeFunctorHom T
  let b := Y.baseChangeFunctorHom (Over.mk u)
  have hc : u ≫ m = a ≫ arithmeticTateAffineJ p C := by
    simp only [u, a, Category.assoc, pullback.condition]
  have hbase : u ≫ Y.structureMap = a ≫ E.structureMap := by
    change u ≫ (goodPrimeFamily N p hg hl).structureMap = a ≫ tateStructure p C
    rw [← goodPrimeAffineJ_over N p hg hl, ← arithmeticTateAffineJ_over p C,
      ← Category.assoc, ← Category.assoc, hc]
  have hj := congrArg (fun f ↦ coordinates f Polynomial.X) hc
  rw [coordinates_comp, coordinates_comp] at hj
  change u.appTop (coordinates m Polynomial.X) =
    a.appTop (coordinates (arithmeticTateAffineJ p C) Polynomial.X) at hj
  rw [arithmeticCoordinateJ, arithmeticTateAffineJ_coordinate] at hj
  have hkJ : a.appTop E.curve.j = X.curve.j :=
    EllipticCurveGeom.appTop_j_of_isPullback k.isPullback k.zero_total
  have hbJ : u.appTop Y.curve.j = V.curve.j :=
    EllipticCurveGeom.appTop_j_of_isPullback b.isPullback b.zero_total
  have hJV : V.curve.j = X.curve.j := hbJ.symm.trans (hj.trans hkJ)
  obtain ⟨e, ho, hz⟩ := exists_pointedEllipticIso_of_j_eq_algClosed V.curve X.curve hJV
  let i : X ⟶ V :=
    { base := 𝟙 _
      base_structureMap := by
        change (𝟙 (Spec (.of L))) ≫ (u ≫ Y.structureMap) = a ≫ E.structureMap
        exact (Category.id_comp _).trans hbase
      total := e.hom
      isPullback := IsPullback.of_horiz_isIso ⟨by simpa using ho⟩
      zero_total := by simpa using hz }
  let g := i ≫ b
  let H := represents N (goodPrimeLevel N p hg) ((by decide : 3 ≤ 4).trans hl)
  let F := ((levelData N p).representableBy E)
  let z : T ⟶ relativeDrinfeld N p C := F.homEquiv.symm (H.homEquiv g)
  have hz' : F.homEquiv z = H.homEquiv g := F.homEquiv.apply_symm_apply _
  have heq : E.baseChangeFunctor.map z ≫ markClassifying N p hg hl C = g := by
    apply H.homEquiv.injective
    rw [H.homEquiv_comp]
    have hmark : H.homEquiv (markClassifying N p hg hl C) = (levelData N p).universal E :=
      H.homEquiv.apply_symm_apply _
    rw [hmark]
    change ((gamma S N).fibre E).map z.op ((levelData N p).universal E) = H.homEquiv g
    exact (F.homEquiv_eq z).symm.trans hz' 
  refine ⟨z.left, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, arithmeticFullTateComparison_on_first, heq]
    change 𝟙 _ ≫ u = u
    exact Category.id_comp _
  · rw [Category.assoc, arithmeticFullTateComparison_over]
    exact Over.w z

/-- The arithmetic full-level punctured Tate comparison is surjective. -/
theorem arithmeticFullTateComparison_surjective :
    Surjective (arithmeticFullTateComparison N p hg hl C) := by
  constructor
  intro x
  let P := pullback m (arithmeticTateAffineJ p C)
  let L := AlgebraicClosure (P.residueField x)
  let g := Spec.algebraMap (P.residueField x) L ≫ P.fromSpecResidueField x
  obtain ⟨z, hz⟩ := arithmeticFullTateComparison_lifts_geometric_point N p hg hl C g
  obtain ⟨y⟩ : Nonempty (Spec (.of L)) := inferInstance
  refine ⟨z y, ?_⟩
  rw [← Scheme.Hom.comp_apply, hz]
  change (Spec.algebraMap (P.residueField x) L ≫ P.fromSpecResidueField x) y = x
  rw [Scheme.Hom.comp_apply]
  exact P.fromSpecResidueField_apply x _

#print axioms arithmeticFullTateComparison_over
#print axioms arithmeticFullTateComparison_surjective
end
end Theorem13
