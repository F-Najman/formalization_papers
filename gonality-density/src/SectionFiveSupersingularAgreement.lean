import DensityAbelFamilyAtThree
import DensityTernaryModular

/-! # Supersingular agreement over a square finite field -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open MonoidalCategory CartesianMonoidalCategory MonObj EllipticCurveGeom WeierstrassCurve
open NajmanSupersingular NajmanSupersingular.YOneModel

namespace SectionFive

noncomputable section

universe u

variable (n : ℕ) [NeZero n] (hn : 4 ≤ n) {k K : Type u} [Field k] [Field K]
  (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p] (hc : p.Coprime n)
  (W : WeierstrassCurve K) [W.IsElliptic] (hss : W.IsSupersingular p) (hN : (n : K) ≠ 0)

private theorem supersingularSection_over (x : gammaOneClassifiedPoints W hN hn) :
    x.val ≫ structureMap n K = 𝟙 _ := by
  obtain ⟨α, hα⟩ := x.property
  rw [← hα]
  exact ((ModuliProblem.gammaOneRepresentableBy
    (hN := fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr
      hN) hn).homEquiv.symm α).base_structureMap

include hss hc in
private theorem frobenius_eq_diamond_at_supersingularSection
    (x : gammaOneClassifiedPoints W hN hn) :
    x.val ≫ frobeniusPower n K p 2 =
      x.val ≫ (diamondIso (baseField K)
        hn p hc).hom := by
  classical
  obtain ⟨α, hα⟩ := x.property
  let e : (weierstrassEllObj W ⟶ levelFamily n (baseField K)) ≃
      (ModuliProblem.gammaOne (baseField K) n).obj
        (Opposite.op (weierstrassEllObj W)) :=
    (ModuliProblem.gammaOneRepresentableBy
      (hN := fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr
        hN) hn).homEquiv
  let f := e.symm α
  let P := gammaOneEquivExactOrder W n
    hN α
  have hf : pullbackMarked (baseField K) f = geomPoint K W P.val := by
    have h := ModuliProblem.gammaOneEquiv_gammaOneRepresentableBy_homEquiv
      (hN := fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr
        hN) hn f
    change (ModuliProblem.gammaOneEquiv (weierstrassEllObj W) (e f)).val = _ at h
    rw [show e f = α from e.apply_symm_apply α] at h
    exact (EllipticCurveGeom.pointsPullback_comp _ _ _ _ _).symm.trans
      (h.symm.trans (by
        change _ = W.toEllipticCurveGeomPointsMulEquiv.symm
          (W.toEllipticCurveGeomPointsMulEquiv _)
        exact (W.toEllipticCurveGeomPointsMulEquiv.symm_apply_apply _).symm))
  change x.val ≫ _ = x.val ≫ _
  rw [← hα]
  exact frobeniusSquared_eq_diamond_at_classifiedPoint n K p hn hc hss P.val P.property f hf

section Compactification

variable (g : baseField K ⟶ baseField k) {C₀ : Scheme.{u}} (c₀ : C₀ ⟶ baseField k)
  (i₀ : geometricCurve n k ⟶ C₀) (hi₀ : i₀ ≫ c₀ = structureMap n k)

private def supersingularGeomOpen : geometricCurve n K ⟶ pullback c₀ g :=
  pullback.lift (baseChangeProjection n g ≫ i₀)
    (structureMap n K) (by
      rw [Category.assoc, hi₀, baseChangeProjection_over])

private theorem supersingularGeomOpen_isOpenImmersion [IsOpenImmersion i₀] :
    IsOpenImmersion (supersingularGeomOpen n g c₀ i₀ hi₀) := by
  let c := c₀
  let i := i₀
  let φ := (isPullback_baseChangeProjection n g).isoPullback
  let a : Over.mk (structureMap n k) ⟶ Over.mk c :=
    Over.homMk i (hi₀)
  have ha : IsOpenImmersion ((Over.pullback g).map a).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (Over.isPullback_pullback_map_left g a).flip
      (inferInstanceAs (IsOpenImmersion (i₀)))
  have hFst :
      ((Over.pullback g).map a).left ≫ pullback.fst c g =
        pullback.fst (structureMap n k) g ≫ i := by
    simp [a, c]
  have hSnd :
      ((Over.pullback g).map a).left ≫ pullback.snd c g =
        pullback.snd (structureMap n k) g :=
    Over.w ((Over.pullback g).map a)
  have hEq : supersingularGeomOpen n g c₀ i₀ hi₀ = φ.hom ≫ ((Over.pullback g).map a).left := by
    apply pullback.hom_ext
    · rw [supersingularGeomOpen, pullback.lift_fst, Category.assoc, hFst, ← Category.assoc]
      rw [(isPullback_baseChangeProjection n g).isoPullback_hom_fst]
    · rw [supersingularGeomOpen, pullback.lift_snd, Category.assoc, hSnd]
      exact (isPullback_baseChangeProjection n g).isoPullback_hom_snd.symm
  rw [hEq]
  infer_instance

private theorem supersingularGeomOpen_frobenius (hcard : Nat.card k = p ^ 2) :
    frobeniusPower n K p 2 ≫ supersingularGeomOpen n g c₀ i₀ hi₀ =
      supersingularGeomOpen n g c₀ i₀ hi₀ ≫
        baseChangedFrobenius g 2 hcard c₀ := by
  apply pullback.hom_ext
  · simp only [supersingularGeomOpen, Category.assoc, pullback.lift_fst,
      baseChangedFrobenius_fst, pullback.lift_fst_assoc]
    rw [← Category.assoc, frobeniusPower_comp_baseChangeProjection,
      frobeniusPower_eq_qPowerFrobenius n p 2 hcard, Category.assoc,
      Scheme.qPowerFrobenius_naturality k (structureMap n k)
        c₀ i₀ 2 hcard]
  · simp only [supersingularGeomOpen, Category.assoc, pullback.lift_snd,
      baseChangedFrobenius_snd, frobeniusPower_over]

include hc hss hi₀ in
/-- Over the geometric base of a square finite field, Frobenius and an extending diamond
agree at all the classified supersingular points in the fine open. -/
theorem supersingularCompactification_agreement (hcard : Nat.card k = p ^ 2)
    [Nonempty (gammaOneClassifiedPoints W hN hn)] [IsOpenImmersion i₀]
    [IsProper c₀] [SmoothOfRelativeDimension 1 c₀] [GeometricallyIntegral c₀] :
    let C := pullback c₀ g
    let p := pullback.snd c₀ g
    ∃ D : C ≅ C, D.hom ≫ p = p ∧
      ∃ x : gammaOneClassifiedPoints W hN hn → (baseField K ⟶ C),
        (∀ t, x t ≫ p = 𝟙 _) ∧
        Function.Injective (fun t ↦ x t (IsLocalRing.closedPoint K)) ∧
        ∀ t, x t ≫ baseChangedFrobenius g 2 hcard c₀ =
          x t ≫ D.hom := by
  classical
  dsimp only
  let C := pullback c₀ g
  let U := geometricCurve n K
  let c := pullback.snd c₀ g
  let i := supersingularGeomOpen n g c₀ i₀ hi₀
  let δ := diamondIso (baseField K) hn p hc
  have hPB := IsPullback.of_hasPullback c₀ g
  have : IsIntegral C := GeometricallyIntegral.geometrically_isIntegral _ _ _ hPB
  have : IsOpenImmersion i := supersingularGeomOpen_isOpenImmersion n g c₀ i₀ hi₀
  obtain ⟨t₀⟩ := (inferInstance : Nonempty (gammaOneClassifiedPoints W hN hn))
  have : Nonempty U := ⟨t₀.val (IsLocalRing.closedPoint K)⟩
  have : IsIntegral U := AlgebraicGeometry.isIntegral_of_isOpenImmersion i
  let _ : C.Over (baseField K) := ⟨c⟩
  let _ : U.Over (baseField K) := ⟨structureMap n K⟩
  have : IsProper (C ↘ baseField K) := MorphismProperty.of_isPullback hPB (inferInstance : IsProper c₀)
  have : SmoothOfRelativeDimension 1 (C ↘ baseField K) :=
    MorphismProperty.of_isPullback hPB (inferInstance : SmoothOfRelativeDimension 1 c₀)
  have : C.IsCurveOver K := Scheme.IsCurveOver.of_smooth K C
  have : Smooth (C ↘ baseField K) :=
    SmoothOfRelativeDimension.smooth 1 (C ↘ baseField K)
  have hiOver : i ≫ c = structureMap n K := by simp [i, c, supersingularGeomOpen]
  have : i.IsOver (baseField K) := ⟨hiOver⟩
  have : δ.hom.IsOver (baseField K) :=
    ⟨(diamondFamilyIso (baseField K) hn p hc).hom.base_structureMap⟩
  obtain ⟨D, hD, hd⟩ := exists_extending_automorphism_of_isSmoothCurveOver (K := K) i δ
  refine ⟨D, hD.comp_over, (fun t ↦ t.val ≫ i), ?_, ?_, ?_⟩
  · intro t
    change (t.val ≫ i) ≫ c = 𝟙 _
    rw [Category.assoc, hiOver, supersingularSection_over n hn W hN]
  · intro t u htu
    have h : t.val (IsLocalRing.closedPoint K) =
        u.val (IsLocalRing.closedPoint K) := i.isOpenEmbedding.injective htu
    let f := structureMap n K
    have ht : t.val ≫ f = 𝟙 _ := supersingularSection_over n hn W hN t
    have hu : u.val ≫ f = 𝟙 _ := supersingularSection_over n hn W hN u
    have : IsIso (f.residueFieldMap (t.val (IsLocalRing.closedPoint K))) :=
      isIso_residueFieldMap_of_section ht _
    exact Subtype.ext (hom_ext_of_isIso_residueFieldMap (f := f) (ht.trans hu.symm) h)
  · intro t
    change (t.val ≫ i) ≫ _ = (t.val ≫ i) ≫ D.hom
    have hf := supersingularGeomOpen_frobenius n p g c₀ i₀ hi₀ hcard
    change frobeniusPower n K p 2 ≫ i = _ at hf
    rw [Category.assoc, ← hf, ← Category.assoc, frobenius_eq_diamond_at_supersingularSection n hn p hc W hss hN,
      Category.assoc, Category.assoc, hd]

end Compactification

section Weighted

variable [Finite k] [Algebra k K] [IsAlgClosed K] [IsGalois k K]
  {C₀ : Scheme.{u}} (c₀ : C₀ ⟶ baseField k)
  (i₀ : geometricCurve n k ⟶ C₀) (hi₀ : i₀ ≫ c₀ = structureMap n k)
  [IsOpenImmersion i₀] [IsProper c₀] [SmoothOfRelativeDimension 1 c₀] [GeometricallyIntegral c₀]

attribute [local instance] MvPolynomial.gradedAlgebra

local instance : RelativeDimensionLE 1 c₀ :=
  relativeDimensionLE_of_smoothOfRelativeDimension 1 c₀

include hc hss hi₀ in
set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The weighted bound over a square finite field for varying divisors on a
compactification that contains the fine modular open. -/
theorem supersingular_card_le_of_varying_divisorFamily
    (hcard : Nat.card k = p ^ 2)
    [Finite (gammaOneClassifiedPoints W hN hn)] [Nonempty (gammaOneClassifiedPoints W hN hn)]
    {σ : Type u} [Fintype σ] [DecidableEq σ] (m d : ℕ) (A : AbelianVariety k)
    [SmoothOfRelativeDimension (m + 1) A.toOver.hom]
    (D : (relativeEffectiveCartierDegreeSubfunctor c₀ d).toFunctor.obj (op (Over.mk A.toOver.hom)))
    (hVary : letI : C₀.Over (baseField k) := ⟨c₀⟩
      (Set.range (geometricCartierFibre A.toOver.hom D.val.val)).Infinite)
    (j : A.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion j]
    (hj : j ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) = A.toOver.hom) :
    Nat.card (gammaOneClassifiedPoints W hN hn) ≤ (p + 1)^2 * d := by
  let : C₀.Over (baseField k) := ⟨c₀⟩
  let g := Spec.algebraMap k K
  obtain ⟨τ, hτ, x, hx, hInj, hAgree⟩ :=
    supersingularCompactification_agreement n hn p hc W hss hN g c₀ i₀ hi₀ hcard
  obtain ⟨t⟩ := (inferInstance : Nonempty (gammaOneClassifiedPoints W hN hn))
  let : Fintype (gammaOneClassifiedPoints W hN hn) := Fintype.ofFinite _
  let S : Finset (gammaOneClassifiedPoints W hN hn) := Finset.univ
  have hDistinct : ∀ l ∈ S, ∀ u ∈ S, l ≠ u →
      x l (IsLocalRing.closedPoint K) ≠ x u (IsLocalRing.closedPoint K) :=
    fun _ _ _ _ h ↦ hInj.ne h
  have : SmoothOfRelativeDimension 1 (C₀ ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 c₀›
  have : GeometricallyIntegral (C₀ ↘ Spec (.of k)) := ‹GeometricallyIntegral c₀›
  have : IsProper (C₀ ↘ Spec (.of k)) := ‹IsProper c₀›
  have : IsIntegral C₀ := GeometricallyIntegral.isIntegral_of_subsingleton c₀
  have : C₀.IsCurveOver k := ⟨topologicalKrullDim_eq_of_smoothOfRelativeDimension c₀⟩
  have hCart := (mem_relativeEffectiveCartierSubfunctor_obj_iff c₀).mp D.val.property
  have hDom := curve_projection_surjective_of_varying_geometric_cartier_fibres
    A.toOver.hom D.val.val hCart d (fun y ↦ congrFun D.property y) hVary
  have hS : (S.card : ℝ) ≤ (Real.sqrt (Nat.card k) + 1)^2 * (d : ℝ) := by
    apply agreement_count_over_finiteField_of_surjective_divisorFamily (C₀ := C₀) (K := K)
      A S m d D hDom j hj p 2 hcard Nat.card_pos (x t) (hx t) x hx hDistinct τ.hom hτ
    intro l _
    exact (hAgree l).symm
  have hSqrt : Real.sqrt (Nat.card k) = (p : ℝ) := by
    rw [hcard, Nat.cast_pow, Real.sqrt_sq (by positivity)]
  rw [hSqrt] at hS
  have hNat : S.card ≤ (p + 1)^2 * d := by exact_mod_cast hS
  simpa only [S, Finset.card_univ, Nat.card_eq_fintype_card] using hNat

end Weighted

#print axioms supersingularCompactification_agreement
#print axioms supersingular_card_le_of_varying_divisorFamily

end
end SectionFive
