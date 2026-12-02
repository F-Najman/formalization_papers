import X1191.ComplexPointDensity
import Mathlib.Topology.ContinuousMap.Units

/-! The rational fine modular open and its period uniformization at arbitrary level at least four. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits UpperHalfPlane
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.UniversalTate
open WeierstrassCurve WeierstrassCurve.UniversalTate
open NajmanSupersingular.YOneModel

namespace X1191.PrimeModuli
noncomputable section

variable (N : ℕ)

/-- The actual fine level scheme over the rationals. -/
abbrev Y := Spec (.of ℚ) ⨯ UniversalTate.yOne.{0} N

instance : (Y N).Over (Spec (.of ℚ)) := ⟨prod.fst⟩

variable [NeZero N] [Fact (4 ≤ N)]

private abbrev S := Spec (.of ℚ)

private abbrev modelIso : geometricCurve N ℚ ≅ Y N := productIso N S

omit [Fact (4 ≤ N)] in
private theorem level_invertible (x : S) : (N : S.residueField x) ≠ 0 :=
  (Spec.natCast_residueField_ne_zero_iff x).mpr (by exact_mod_cast NeZero.ne N)

omit [Fact (4 ≤ N)] in
/-- The fine modular open over the rationals is affine. -/
theorem affine : IsAffine (Y N) := by
  have := EllObj.isAffine_yOne_base S N (level_invertible N)
  exact IsAffine.of_isIso (modelIso N).inv

/-- The fine modular open is a smooth curve over ℚ. -/
theorem smooth_curve : SmoothOfRelativeDimension 1 (Y N ↘ S) := by
  have h : SmoothOfRelativeDimension 1 (structureMap N ℚ) :=
    EllObj.smoothOfRelativeDimension_one_yOne_structureMap S N (level_invertible N) Fact.out
  have hfac : (Y N ↘ S) = (modelIso N).inv ≫ structureMap N ℚ := by
    rw [← productIso_hom_fst, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rfl
  rw [hfac]
  exact inferInstanceAs (SmoothOfRelativeDimension (0+1) ((modelIso N).inv ≫ structureMap N ℚ))

/-- The complex point at the period τ with the marked point 1/N. -/
def complexPoint (τ : ℍ) : Spec (.of ℂ) ⟶ Y N :=
  prod.lift (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ)))
    (gamma1QuotientEquivYOnePoints N Fact.out ⟦τ⟧)

/-- The underlying point of the scheme over ℚ associated to the complex period. -/
def uniformizedPoint (τ : ℍ) : Y N := complexPoint N τ (IsLocalRing.closedPoint ℂ)

/-- Period points are Zariski dense in the rational modular open. -/
theorem denseRange_uniformizedPoint : DenseRange (uniformizedPoint N) := by
  have := smooth_curve N
  have := SmoothOfRelativeDimension.smooth 1 (Y N ↘ S)
  apply Dense.mono _ (ComplexPointDensity.denseRange_geometric_points (C := ℂ) (Y N ↘ S))
  rintro _ ⟨⟨p, hp⟩, rfl⟩
  obtain ⟨z, hz⟩ := (gamma1QuotientEquivYOnePoints N Fact.out).surjective (p ≫ prod.snd)
  obtain ⟨τ, rfl⟩ := Quotient.exists_rep z
  refine ⟨τ, ?_⟩
  change complexPoint N τ (IsLocalRing.closedPoint ℂ) = p (IsLocalRing.closedPoint ℂ)
  unfold complexPoint
  rw [hz, ← hp]
  apply congrArg (fun g : Spec (.of ℂ) ⟶ Y N ↦ g (IsLocalRing.closedPoint ℂ))
  change prod.lift (p ≫ prod.fst) (p ≫ prod.snd) = p
  rw [← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]

private abbrev Functions := C(ℍ, ℂ)

private def coeffA : Functions :=
  ⟨_, (mdifferentiable_fst_tateNormalFormCoeffs_pointedWeierstrassCurve (N := N)).continuous⟩

private def coeffB : Functions :=
  ⟨_, (mdifferentiable_snd_tateNormalFormCoeffs_pointedWeierstrassCurve (N := N)).continuous⟩

private abbrev evalAt (z : ℍ) := (ContinuousMap.evalAlgHom ℚ ℂ z).toRingHom

omit [NeZero N] in
private theorem discr_unit : IsUnit (tateNormalForm (coeffA N) (coeffB N)).Δ := by
  apply ContinuousMap.isUnit_iff_forall_isUnit _ |>.mpr
  intro z
  change IsUnit (evalAt z (tateNormalForm (coeffA N) (coeffB N)).Δ)
  rw [← map_Δ, map_tateNormalForm]
  exact TauCeti.PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder
    (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder (N := N) Fact.out z)

private def evalPoint (z : ℍ) : Spec (.of Functions) :=
  (Spec.map (CommRingCat.ofHom (evalAt z))) (IsLocalRing.closedPoint ℂ)

private theorem continuous_evalPoint : Continuous evalPoint := by
  apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
  rintro _ ⟨f, rfl⟩
  change IsOpen {z : ℍ | evalAt z f ∉ IsLocalRing.maximalIdeal ℂ}
  simp only [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  change IsOpen (f ⁻¹' {c : ℂ | c ≠ 0})
  exact isOpen_ne.preimage f.continuous

private abbrev ambient := Spec (.of (ULift.{0} WeierstrassCurve.UniversalTate.Ring)) ⨯ Spec (.of ℚ)

private instance : IsAffine ambient :=
  IsAffine.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)

private def intoAmbient : Y N ⟶ ambient :=
  (prod.braiding _ _).hom ≫ prod.map (yOneι N) (𝟙 _)

private instance : IsClosedImmersion (intoAmbient N) := by
  let B := Spec (.of ℚ)
  let e := NajmanSupersingular.YOneModel.productIso N B
  have hc : IsClosedImmersion (TauCeti.AlgebraicGeometry.EllObj.yOneι B N).base :=
    TauCeti.AlgebraicGeometry.EllObj.isClosedImmersion_yOneι_base B N
      (fun x ↦ (AlgebraicGeometry.Spec.natCast_residueField_ne_zero_iff x).mpr (by exact_mod_cast NeZero.ne N))
  have h : e.hom ≫ prod.map (𝟙 B) (yOneι N) =
      (TauCeti.AlgebraicGeometry.EllObj.yOneι B N).base := by
    apply prod.hom_ext
    · simp [e, NajmanSupersingular.YOneModel.productIso]
    · simp [e, NajmanSupersingular.YOneModel.productIso]
  have h' : intoAmbient N = e.inv ≫ (TauCeti.AlgebraicGeometry.EllObj.yOneι B N).base ≫
      (prod.braiding _ _).hom := by
    rw [← h, Category.assoc, Iso.inv_hom_id_assoc]
    exact (braid_natural (𝟙 B) (yOneι N)).symm
  rw [h']
  infer_instance

private def fromFunctions : Spec (.of Functions) ⟶ ambient :=
  prod.lift (Spec.map (CommRingCat.ofHom (liftULift (discr_unit N))))
    (Spec.map (CommRingCat.ofHom (algebraMap ℚ Functions)))

private theorem factor (z : ℍ) : complexPoint N z ≫ intoAmbient N =
    Spec.map (CommRingCat.ofHom (evalAt z)) ≫ fromFunctions N := by
  apply prod.hom_ext
  · simp only [complexPoint, intoAmbient, fromFunctions, Category.assoc, prod.map_fst,
      prod.braiding, prod.lift_fst_assoc, prod.lift_snd_assoc, prod.lift_fst]
    rw [← (yOnePointsEquiv ℂ N).symm_apply_apply (TauCeti.gamma1QuotientEquivYOnePoints N _ ⟦z⟧),
      TauCeti.yOnePointsEquiv_gamma1QuotientEquivYOnePoints_mk,
      yOnePointsEquiv_symm_comp_yOneι, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext x
    exact (RingHom.congr_fun (comp_lift (evalAt z) (discr_unit N)) x.down).symm
  · simp only [complexPoint, intoAmbient, fromFunctions, Category.assoc, prod.map_snd,
      Category.comp_id, prod.braiding, prod.lift_fst, prod.lift_snd, ← Spec.map_comp]
    rfl

/-- The point of the rational moduli scheme associated to a complex torus with its point `1/N`
depends continuously on its period in the upper half-plane, for the Zariski topology on `Y N`. -/
theorem continuous_uniformizedPoint : Continuous (uniformizedPoint N) := by
  apply (intoAmbient N).isEmbedding.isInducing.continuous_iff.mpr
  apply ((fromFunctions N).continuous.comp continuous_evalPoint).congr
  intro z
  exact congrArg (fun f : Spec (.of ℂ) ⟶ ambient ↦ f (IsLocalRing.closedPoint ℂ)) (factor N z).symm

/-- The evaluation of a global section along the complex period family is continuous. -/
theorem continuous_section (s : Γ(Y N, ⊤)) :
    Continuous (fun z : ℍ ↦ (Scheme.ΓSpecIso (.of ℂ)).hom ((complexPoint N z).appTop s)) := by
  obtain ⟨r, rfl⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine (intoAmbient N)).2 s
  let f : Functions := (Scheme.ΓSpecIso (.of Functions)).hom ((fromFunctions N).appTop r)
  refine f.continuous.congr (fun z ↦ ?_)
  change evalAt z f = _
  have h := congrArg (fun g : Spec (.of ℂ) ⟶ ambient ↦
    ((g.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) : Γ(ambient, ⊤) ⟶ CommRingCat.of ℂ) r)
    (factor N z)
  simp only [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality] at h
  exact h.symm


/-- The rational level curve is integral. -/
instance integral : IsIntegral (Y N) := by
  have : Nonempty (Y N) := ⟨uniformizedPoint N UpperHalfPlane.I⟩
  have : PreconnectedSpace (Y N) :=
    (denseRange_uniformizedPoint N).preconnectedSpace (continuous_uniformizedPoint N)
  have : ConnectedSpace (Y N) := { toNonempty := inferInstance }
  have := smooth_curve N
  have := SmoothOfRelativeDimension.smooth 1 (Y N ↘ S)
  have := Smooth.irreducibleSpace_of_connectedSpace (Y N ↘ S)
  have := (Y N ↘ S).isReduced_of_smooth
  exact isIntegral_of_irreducibleSpace_of_isReduced (Y N)

/-- The rational function field of the fine modular open. -/
abbrev K := (Y N).functionField

/-- The fine level curve has a function field of transcendence degree one over ℚ. -/
theorem function_field : IsFunctionField ℚ (K N) := by
  have := smooth_curve N
  have := SmoothOfRelativeDimension.smooth 1 (Y N ↘ S)
  exact (isFunctionField_functionField_iff ℚ).mpr
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (Y N ↘ S))

end
end X1191.PrimeModuli
