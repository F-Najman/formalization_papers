import GeometricFiberQuasiFinite
import ModularJLineNormalization
import YOneGeometricJFiber

/-!
# The prime-to-level modular j-map is locally quasi-finite

The actual universal j-invariant restricts, in each algebraically closed field, to the
j-invariant of the marked elliptic curve. Finiteness of these fibers gives the canonical
open immersion into the relative normalization of the projective j-line.
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]

private theorem basedJ_eq (B : Scheme.{0}) :
    (levelFamily N B).curve.j = (forgetBase N B ≫ UniversalTate.yOneι N).appTop
      UniversalTate.curveGeom.j := by
  rw [forgetBase_comp]
  let a := EllObj.yOneι B N
  let q := EllObj.prodCurveProj B UniversalTate.curveGeom
  have h₀ : (levelFamily N B).curve.zero ≫ (a.total ≫ q) =
      (a.base ≫ prod.snd) ≫ UniversalTate.curveGeom.zero := by
    rw [← Category.assoc, a.zero_total, Category.assoc, EllObj.zero_prodCurveProj, Category.assoc]
  exact (EllipticCurveGeom.appTop_j_of_isPullback
    (a.isPullback.paste_horiz (EllObj.isPullback_prodCurveProj B UniversalTate.curveGeom)) h₀).symm

/-- Changing the base scheme pulls back the universal j-invariant on the fine open. -/
theorem levelProjection_j {B C : Scheme.{0}} (g : B ⟶ C) :
    (levelProjection N g).appTop (levelFamily N C).curve.j = (levelFamily N B).curve.j := by
  have hs (S : Scheme) : (productIso N S).hom ≫ prod.snd = forgetBase N S := prod.lift_snd _ _
  have hb : levelProjection N g ≫ forgetBase N C = forgetBase N B := by
    rw [← hs C, levelProjection, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      prod.map_snd, Category.comp_id, hs B]
  rw [basedJ_eq N C, basedJ_eq N B, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← Category.assoc, hb]

private theorem yOneJValue_eq {F : Type} [Field F] [DecidableEq F]
    (f : Spec (.of F) ⟶ UniversalTate.yOne N) :
    (Scheme.ΓSpecIso (.of F)).hom ((f ≫ UniversalTate.yOneι N).appTop UniversalTate.curveGeom.j) =
      geometricYOneJ f := by
  let t := f ≫ UniversalTate.yOneι N
  let φ := Spec.preimage t
  let W := WeierstrassCurve.UniversalTate.curveULift
  have ht : Spec.map φ = t := Spec.map_preimage t
  have hφ := congrArg (fun g : Γ(Spec (.of (ULift WeierstrassCurve.UniversalTate.Ring)), ⊤) ⟶
      CommRingCat.of F ↦ g ((Scheme.ΓSpecIso _).inv W.j)) (Scheme.ΓSpecIso_naturality φ)
  change (Scheme.ΓSpecIso (.of F)).hom (t.appTop W.toEllipticCurveGeom.j) = _
  rw [W.j_toEllipticCurveGeom, ← ht]
  change (Scheme.ΓSpecIso (.of F)).hom ((Spec.map φ).appTop ((Scheme.ΓSpecIso _).inv W.j)) =
    φ ((Scheme.ΓSpecIso _).hom ((Scheme.ΓSpecIso _).inv W.j)) at hφ
  let e := Scheme.ΓSpecIso (.of (ULift WeierstrassCurve.UniversalTate.Ring))
  have hj : e.hom (e.inv W.j) = W.j := by
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  rw [hφ]
  change φ (e.hom (e.inv W.j)) = _
  rw [hj, ← WeierstrassCurve.map_j]
  simp only [geometricYOneJ, tateNormalFormJ, WeierstrassCurve.j_eq, W,
    WeierstrassCurve.UniversalTate.map_curveULift, UniversalTate.coe_yOnePointsEquiv_apply]
  rfl

/-- Evaluation of the canonical prime-to-level j-invariant on a field point
agrees with the j-invariant of its Tate normal form. -/
theorem primeToLevelModularJ_value {F : Type} [Field F] [DecidableEq F]
    (f : Spec (.of F) ⟶ commonYOne N) :
    (Scheme.ΓSpecIso (.of F)).hom (f.appTop (primeToLevelModularJ N)) =
      geometricYOneJ (f ≫ forgetBase N (levelInvertBase N)) := by
  rw [show primeToLevelModularJ N = _ from basedJ_eq N (levelInvertBase N)]
  simpa only [Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using
    yOneJValue_eq N (f ≫ forgetBase N (levelInvertBase N))

private theorem same_j_of_same_image {F : Type} [Field F]
    {f g : Spec (.of F) ⟶ commonYOne N}
    (h : f ≫ primeToLevelModularJMap N = g ≫ primeToLevelModularJMap N) :
    (Scheme.ΓSpecIso (.of F)).hom (f.appTop (primeToLevelModularJ N)) =
      (Scheme.ΓSpecIso (.of F)).hom (g.appTop (primeToLevelModularJ N)) := by
  unfold primeToLevelModularJMap at h
  rw [← Category.assoc, ← Category.assoc,
    Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality,
    ← SpecMap_ΓSpecIso_hom] at h
  simp only [← Spec.map_comp] at h
  simp only [projectiveLine.polynomialPoint_def, ← Spec.map_comp_assoc, cancel_mono] at h
  have h' := congrArg (fun k : CommRingCat.of (Polynomial (PrimeToLevelRing N)) ⟶
    CommRingCat.of F ↦ k Polynomial.X) (Spec.map_injective h)
  change (Scheme.ΓSpecIso (.of F)).hom
      (f.appTop (Polynomial.eval₂RingHom _ (primeToLevelModularJ N) Polynomial.X)) =
    (Scheme.ΓSpecIso (.of F)).hom
      (g.appTop (Polynomial.eval₂RingHom _ (primeToLevelModularJ N) Polynomial.X)) at h'
  simpa only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] using h'

/-- The actual prime-to-level modular j-map has finite fibers in every algebraically closed field. -/
theorem finite_primeToLevelModularJ_geometric_lifts {F : Type} [Field F] [IsAlgClosed F]
    (y : Spec (.of F) ⟶ projectiveLine (PrimeToLevelRing N)) :
    Finite {f : Spec (.of F) ⟶ commonYOne N // f ≫ primeToLevelModularJMap N = y} := by
  classical
  let L := {f : Spec (.of F) ⟶ commonYOne N // f ≫ primeToLevelModularJMap N = y}
  let B := levelInvertBase N
  by_cases h : Nonempty L
  · let f₀ := Classical.choice h
    let j := geometricYOneJ (f₀.val ≫ forgetBase N B)
    have := finite_geometricYOneJ_fiber (N := N) j
    let l : L → {f : Spec (.of F) ⟶ UniversalTate.yOne N // geometricYOneJ f = j} := fun f ↦
      ⟨f.val ≫ forgetBase N B, by
        rw [← primeToLevelModularJ_value, show j = _ from (primeToLevelModularJ_value N f₀.val).symm]
        exact same_j_of_same_image N (f.property.trans f₀.property.symm)⟩
    refine Finite.of_injective l fun f g e ↦ Subtype.ext ((cancel_mono (productIso N B).hom).mp ?_)
    apply prod.hom_ext
    · have hs := congrArg (fun k : Spec (.of F) ⟶ projectiveLine (PrimeToLevelRing N) ↦
        k ≫ (projectiveLine (PrimeToLevelRing N) ↘ B)) (f.property.trans g.property.symm)
      rw [Category.assoc, Category.assoc, primeToLevelModularJMap_comp] at hs
      simpa only [Category.assoc, productIso, prod.lift_fst] using hs
    · simpa only [Category.assoc, productIso, prod.lift_snd] using congrArg Subtype.val e
  · have : IsEmpty L := not_nonempty_iff.mp h
    infer_instance

/-- The actual prime-to-level modular j-map is locally quasi-finite at level at least four. -/
theorem primeToLevelModularJMap_locallyQuasiFinite (hN : 4 ≤ N) :
    LocallyQuasiFinite (primeToLevelModularJMap N) := by
  have := smoothOfRelativeDimension_one_levelInvertBase N hN
  have : Smooth (levelStructure N (levelInvertBase N)) := SmoothOfRelativeDimension.smooth 1 _
  have : LocallyOfFiniteType (primeToLevelModularJMap N ≫
      (projectiveLine (PrimeToLevelRing N) ↘ levelInvertBase N)) := by
    rw [primeToLevelModularJMap_comp]
    infer_instance
  have : LocallyOfFiniteType (primeToLevelModularJMap N) := locallyOfFiniteType_of_comp _
    (projectiveLine (PrimeToLevelRing N) ↘ levelInvertBase N)
  exact LocallyQuasiFinite.of_finite_geometric_lifts _
    fun y ↦ finite_primeToLevelModularJ_geometric_lifts N ((projectiveLine (PrimeToLevelRing N)).fromSpecAlgebraicClosure y)

/-- The fine modular scheme at level at least four is open in the canonical relative
normalization over the projective j-line. -/
theorem modularToJLineNormalization_isOpenImmersion (hN : 4 ≤ N) :
    IsOpenImmersion (modularToJLineNormalization N) := by
  have := primeToLevelModularJMap_locallyQuasiFinite N hN
  exact modularToJLineNormalization_openImmersion N hN

#print axioms primeToLevelModularJ_value
#print axioms finite_primeToLevelModularJ_geometric_lifts
#print axioms primeToLevelModularJMap_locallyQuasiFinite
#print axioms modularToJLineNormalization_isOpenImmersion

end
end NajmanSupersingular.YOneModel
