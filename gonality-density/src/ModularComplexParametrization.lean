import ModularJLineQuasiFinite
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.TateNormalForm
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Geometrically.Descent

/-!
# The upper half plane maps continuously and densely to the algebraic fine modular curve

Continuity is into the Zariski topology of the actual fine scheme. Every complex
closed point occurs by the analytic moduli classification.
-/

open AlgebraicGeometry CategoryTheory Limits Topology MvPolynomial UpperHalfPlane
open WeierstrassCurve TauCeti TauCeti.AlgebraicGeometry
open scoped Manifold TensorProduct MatrixGroups

namespace NajmanSupersingular.YOneModel

noncomputable section

local notation "TateR" => WeierstrassCurve.UniversalTate.Ring
private abbrev TateU : Type := ULift TateR
local instance : Module ℤ ℂ := Algebra.toModule
local instance : Module ℤ TateU := Algebra.toModule
local notation "D" => ℂ ⊗[ℤ] TateU
private abbrev S : Scheme := Spec (.of ℂ)

variable (N : ℕ) [NeZero N] (hN : 4 ≤ N)

private def complexTateCoeffs (z : ℍ) :
    PointedWeierstrassCurve.tateNormalFormExactOrder ℂ N :=
  ⟨(z.pointedWeierstrassCurve N).tateNormalFormCoeffs,
    UpperHalfPlane.tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder hN z⟩

private abbrev complexTateEval (z : ℍ) : TateR →+* ℂ :=
  WeierstrassCurve.UniversalTate.lift
    (PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder (complexTateCoeffs N hN z).property)

omit [NeZero N] in
private theorem complexTatePoly_cont (p : MvPolynomial (Fin 2) ℤ) :
    Continuous (fun z : ℍ ↦ complexTateEval N hN z
      (algebraMap (MvPolynomial (Fin 2) ℤ) TateR p)) := by
  simp only [complexTateEval, WeierstrassCurve.UniversalTate.lift_algebraMap]
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂Hom_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact continuous_add.comp (hp.prodMk hq)
  | mul_X p a hp =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X']
    fin_cases a
    · exact hp.mul
        (UpperHalfPlane.mdifferentiable_fst_tateNormalFormCoeffs_pointedWeierstrassCurve
          (N := N)).continuous
    · exact hp.mul
        (UpperHalfPlane.mdifferentiable_snd_tateNormalFormCoeffs_pointedWeierstrassCurve
          (N := N)).continuous

omit [NeZero N] in
private theorem complexTateEval_cont (r : TateR) :
    Continuous (fun z : ℍ ↦ complexTateEval N hN z r) := by
  let M := Submonoid.powers WeierstrassCurve.UniversalTate.polyCurve.Δ
  obtain ⟨⟨p, q⟩, hp⟩ := IsLocalization.surj M r
  have hu (z : ℍ) : complexTateEval N hN z (algebraMap (MvPolynomial (Fin 2) ℤ) TateR q) ≠ 0 :=
    ((IsLocalization.map_units TateR q).map (complexTateEval N hN z)).ne_zero
  have he (z : ℍ) : complexTateEval N hN z r =
      complexTateEval N hN z (algebraMap (MvPolynomial (Fin 2) ℤ) TateR p) /
        complexTateEval N hN z (algebraMap (MvPolynomial (Fin 2) ℤ) TateR q) := by
    apply (eq_div_iff (hu z)).mpr
    simpa only [map_mul] using congrArg (complexTateEval N hN z) hp
  simp_rw [he]
  exact (complexTatePoly_cont N hN p).div (complexTatePoly_cont N hN q) hu

private def complexTateFieldPoint (z : ℍ) : S ⟶ universalY N :=
  (UniversalTate.yOnePointsEquiv ℂ N).symm (complexTateCoeffs N hN z)

private def complexTateSection (z : ℍ) : S ⟶ geometricCurve N ℂ :=
  prod.lift (𝟙 _) (complexTateFieldPoint N hN z) ≫ (productIso N S).inv

/-- The analytic Tate-normal-form parametrization viewed as a point of the actual scheme. -/
def yOneComplexAnalyticPoint (z : ℍ) : geometricCurve N ℂ :=
  (complexTateSection N hN z) (IsLocalRing.closedPoint ℂ)

private def tateTensorEval (z : ℍ) : D →ₐ[ℤ] ℂ :=
  let g : TateU →+* ℂ := (complexTateEval N hN z).comp ULift.ringEquiv.toRingHom
  have hg : ∀ i : ℤ, g (algebraMap ℤ TateU i) = algebraMap ℤ ℂ i := fun i ↦ by
    simp
  Algebra.TensorProduct.lift (AlgHom.id ℤ ℂ) (⟨g, hg⟩ : TateU →ₐ[ℤ] ℂ)
    (fun _ _ ↦ Commute.all _ _)

omit [NeZero N] in
private theorem tateTensorEval_cont (r : D) :
    Continuous (fun z : ℍ ↦ tateTensorEval N hN z r) := by
  refine TensorProduct.inductionOn r (fun x y ↦ ?_) (fun a b ha hb ↦ ?_)
  · change Continuous (fun z : ℍ ↦ x * complexTateEval N hN z y.down)
    exact continuous_const.mul (complexTateEval_cont N hN y.down)
  · simp only [map_add]
    exact continuous_add.comp (ha.prodMk hb)

private def tateTensorSpec (z : ℍ) : S ⟶ Spec (.of D) :=
  Spec.map (CommRingCat.ofHom (tateTensorEval N hN z).toRingHom)

private theorem tateTensorSpec_point_cont :
    Continuous (fun z : ℍ ↦ (tateTensorSpec N hN z) (IsLocalRing.closedPoint ℂ)) := by
  change Continuous (fun z : ℍ ↦
    PrimeSpectrum.comap (tateTensorEval N hN z).toRingHom (IsLocalRing.closedPoint ℂ))
  rw [PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff]
  rintro _ ⟨r, rfl⟩
  convert isOpen_ne_fun (tateTensorEval_cont N hN r) (continuous_const : Continuous (fun _ : ℍ ↦ (0 : ℂ))) using 1
  ext z
  change r ∉ ((PrimeSpectrum.comap (tateTensorEval N hN z).toRingHom
    (IsLocalRing.closedPoint ℂ))).asIdeal ↔ _
  simp [PrimeSpectrum.comap, IsLocalRing.closedPoint, IsLocalRing.maximalIdeal_eq_bot]

private abbrev tateLeft : Spec (.of D) ⟶ S :=
  Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeftRingHom : ℂ →+* D))

private abbrev tateRight : Spec (.of D) ⟶ Spec (.of TateU) :=
  Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight.toRingHom : TateU →+* D))

private theorem tateTensorProduct_isPullback :
    IsPullback tateLeft tateRight (specZIsTerminal.from S)
      (specZIsTerminal.from (Spec (.of TateU))) := by
  have h := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct ℤ ℂ TateU)
  have h₁ := specZIsTerminal.hom_ext (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℂ)))
    (specZIsTerminal.from S)
  have h₂ := specZIsTerminal.hom_ext (Spec.map (CommRingCat.ofHom (algebraMap ℤ TateU)))
    (specZIsTerminal.from (Spec (.of TateU)))
  simpa only [h₁, h₂] using h

private theorem tateProduct_isPullback :
    IsPullback (prod.fst : S ⨯ Spec (.of TateU) ⟶ S) prod.snd
      (specZIsTerminal.from S) (specZIsTerminal.from (Spec (.of TateU))) :=
  IsPullback.of_is_product' (prodIsProd _ _) specZIsTerminal

private def tateTensorProductIso : Spec (.of D) ≅ S ⨯ Spec (.of TateU) :=
  tateTensorProduct_isPullback.isoIsPullback _ _ tateProduct_isPullback

private def complexTateChart : geometricCurve N ℂ ⟶ Spec (.of D) :=
  (productIso N S).hom ≫ prod.map (𝟙 _) (UniversalTate.yOneι N) ≫ tateTensorProductIso.inv

private theorem complexTateChart_embedding : Topology.IsEmbedding (complexTateChart N) := by
  let p := UniversalTate.yOneι N
  have hp : IsPullback (prod.map (𝟙 S) p) prod.snd prod.snd p := by
    refine IsPullback.of_isLimit' ⟨by simp⟩
      (PullbackCone.IsLimit.mk _ (fun s ↦ prod.lift (s.fst ≫ prod.fst) s.snd) ?_ ?_ ?_)
    · intro s
      apply prod.hom_ext
      · simp
      · simpa using s.condition.symm
    · intro s
      simp
    · intro s m hm₁ hm₂
      apply prod.hom_ext
      · simpa only [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst] using
          congrArg (fun u : s.pt ⟶ S ⨯ Spec (.of TateU) ↦ u ≫ prod.fst) hm₁
      · simpa using hm₂
  have h : IsImmersion (prod.map (𝟙 S) p) := MorphismProperty.of_isPullback hp.flip (inferInstance : IsImmersion p)
  have : IsImmersion (complexTateChart N) := by unfold complexTateChart; infer_instance
  exact (complexTateChart N).isEmbedding

private theorem complexTateSection_comp_chart (z : ℍ) :
    complexTateSection N hN z ≫ complexTateChart N = tateTensorSpec N hN z := by
  have hf : tateTensorProductIso.hom ≫ (prod.fst : S ⨯ Spec (.of TateU) ⟶ S) = tateLeft :=
    tateTensorProduct_isPullback.isoIsPullback_hom_fst _ _ tateProduct_isPullback
  have hs : tateTensorProductIso.hom ≫ (prod.snd : S ⨯ Spec (.of TateU) ⟶ Spec (.of TateU)) =
      tateRight := tateTensorProduct_isPullback.isoIsPullback_hom_snd _ _ tateProduct_isPullback
  apply (cancel_mono tateTensorProductIso.hom).mp
  simp only [complexTateSection, complexTateChart, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  apply prod.hom_ext
  · simp only [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst, hf]
    unfold tateTensorSpec tateLeft
    rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext x
    change x = tateTensorEval N hN z (x ⊗ₜ[ℤ] 1)
    simp [tateTensorEval]
  · simp only [Category.assoc, prod.map_snd, prod.lift_snd_assoc, hs]
    rw [complexTateFieldPoint, UniversalTate.yOnePointsEquiv_symm_comp_yOneι]
    unfold tateTensorSpec tateRight
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext x
    change complexTateEval N hN z x.down = tateTensorEval N hN z (1 ⊗ₜ[ℤ] x)
    simp [tateTensorEval]
    rfl

/-- The analytic parameter depends continuously on the point of the upper half plane
for the Zariski topology of the actual algebraic fine modular scheme. -/
theorem yOneComplexAnalyticPoint_cont :
    Continuous (yOneComplexAnalyticPoint N hN) := by
  apply (complexTateChart_embedding N).continuous_iff.mpr
  change Continuous (fun z : ℍ ↦ (complexTateChart N)
    ((complexTateSection N hN z) (IsLocalRing.closedPoint ℂ)))
  have h : (fun z : ℍ ↦ (complexTateChart N)
      ((complexTateSection N hN z) (IsLocalRing.closedPoint ℂ))) =
      (fun z : ℍ ↦ (tateTensorSpec N hN z) (IsLocalRing.closedPoint ℂ)) := by
    funext z
    exact congrArg (fun m : S ⟶ Spec (.of D) ↦ m (IsLocalRing.closedPoint ℂ))
      (complexTateSection_comp_chart N hN z)
  rw [h]
  exact tateTensorSpec_point_cont N hN

omit [NeZero N] in
private theorem complexTateCoeffs_surj : Function.Surjective (complexTateCoeffs N hN) := by
  intro t
  obtain ⟨q, hq⟩ := (gamma1QuotientEquivTateNormalForm N hN).surjective t
  obtain ⟨z, rfl⟩ := Quotient.exists_rep q
  refine ⟨z, Subtype.ext ?_⟩
  exact (coe_gamma1QuotientEquivTateNormalForm_mk hN z).symm.trans (congrArg Subtype.val hq)

private theorem complexTateSection_comp (z : ℍ) :
    complexTateSection N hN z ≫ structureMap N ℂ = 𝟙 _ := by
  have h : (productIso N S).hom ≫ prod.fst = structureMap N ℂ := prod.lift_fst _ _
  rw [← h]
  simp only [complexTateSection, Category.assoc, Iso.inv_hom_id_assoc, prod.lift_fst]

private theorem complexTateSection_lifts (s : S ⟶ geometricCurve N ℂ)
    (hs : s ≫ structureMap N ℂ = 𝟙 _) : ∃ z, complexTateSection N hN z = s := by
  let p := s ≫ (productIso N S).hom ≫ prod.snd
  obtain ⟨z, hz⟩ := complexTateCoeffs_surj N hN ((UniversalTate.yOnePointsEquiv ℂ N) p)
  refine ⟨z, (cancel_mono (productIso N S).hom).mp ?_⟩
  have h : (productIso N S).hom ≫ prod.fst = structureMap N ℂ := prod.lift_fst _ _
  apply prod.hom_ext
  · calc
      (complexTateSection N hN z ≫ (productIso N S).hom) ≫ prod.fst = 𝟙 S := by
        rw [Category.assoc, h, complexTateSection_comp]
      _ = (s ≫ (productIso N S).hom) ≫ prod.fst := by
        rw [Category.assoc, h, hs]
  · simp only [complexTateSection, Category.assoc, Iso.inv_hom_id_assoc, prod.lift_snd]
    exact (UniversalTate.yOnePointsEquiv ℂ N).symm_apply_eq.mpr hz

include hN in
private theorem geometricCurveComplex_smooth :
    Smooth (structureMap N ℂ) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h := MorphismProperty.of_isPullback (isPullback_levelInvertBase N ℂ hN')
    (smoothOfRelativeDimension_one_levelInvertBase N hN)
  exact SmoothOfRelativeDimension.smooth 1 _

/-- The analytic parametrization contains all complex closed points of the actual fine scheme. -/
theorem yOneComplexAnalyticPoint_contains_closedPoints :
    closedPoints (geometricCurve N ℂ) ⊆ Set.range (yOneComplexAnalyticPoint N hN) := by
  have := geometricCurveComplex_smooth N hN
  intro x hx
  let p := pointOfClosedPoint (structureMap N ℂ) x hx
  obtain ⟨z, hz⟩ := complexTateSection_lifts N hN p (pointOfClosedPoint_comp ..)
  refine ⟨z, ?_⟩
  change (complexTateSection N hN z) (IsLocalRing.closedPoint ℂ) = x
  rw [hz]
  exact pointOfClosedPoint_apply .. 

include hN in
/-- The algebraic fine modular curve over the complex numbers is connected. -/
theorem geometricCurve_complex_connectedSpace : ConnectedSpace (geometricCurve N ℂ) := by
  have := geometricCurveComplex_smooth N hN
  have : JacobsonSpace (geometricCurve N ℂ) := LocallyOfFiniteType.jacobsonSpace (structureMap N ℂ)
  have hDense : DenseRange (yOneComplexAnalyticPoint N hN) :=
    (dense_iff_closure_eq.mpr closure_closedPoints).mono
      (yOneComplexAnalyticPoint_contains_closedPoints N hN)
  have : PreconnectedSpace (geometricCurve N ℂ) :=
    hDense.preconnectedSpace (yOneComplexAnalyticPoint_cont N hN)
  have : Nonempty (geometricCurve N ℂ) := ⟨yOneComplexAnalyticPoint N hN default⟩
  exact ⟨inferInstance⟩

include hN in
/-- The actual rational fine modular curve is geometrically integral. -/
theorem geometricCurve_rat_geometricallyIntegral :
    GeometricallyIntegral (structureMap N ℚ) := by
  have : ConnectedSpace (geometricCurve N ℂ) := geometricCurve_complex_connectedSpace N hN
  have : Smooth (structureMap N ℂ) := geometricCurveComplex_smooth N hN
  have hC : GeometricallyIntegral (structureMap N ℂ) :=
    Smooth.geometricallyIntegral_of_section (complexTateSection_comp N hN default)
  let g : baseField ℂ ⟶ baseField ℚ :=
    Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ))
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (isPullback_levelProjection N g).flip
    (show Surjective g from inferInstance) hC

#print axioms yOneComplexAnalyticPoint_cont
#print axioms geometricCurve_complex_connectedSpace
#print axioms geometricCurve_rat_geometricallyIntegral

end
end NajmanSupersingular.YOneModel
