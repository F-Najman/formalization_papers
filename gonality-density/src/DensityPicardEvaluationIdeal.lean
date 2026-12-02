import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.RingTheory.Localization.Module
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Fiber
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Curves.Normalization

/-!
# Base change of the evaluated ideal in the relative Abel chart

The image ideal of a map to the structure sheaf commutes with arbitrary
pullback, even though the pullback of the ideal as a module need not be
the pulled back ideal. This applies to evaluation of a line bundle.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open Scheme Scheme.IdealSheafData AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped Pointwise TensorProduct

namespace GonalityDensity

universe u

noncomputable section

private theorem imageIdealSheaf_epi_comp
    {X : Scheme.{u}} {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (e : M ⟶ N) [Epi e] (φ : N ⟶ 𝟙_ X.Modules) :
    (e ≫ φ).imageIdealSheaf = φ.imageIdealSheaf := by
  ext U s
  simp only [Scheme.Modules.Hom.imageIdealSheaf_ideal, Scheme.Modules.Hom.mem_imageIdeal]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨e.app U.val t, ht⟩
  · rintro ⟨t, ht⟩
    obtain ⟨v, hv⟩ := Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen e U.val U.property t
    refine ⟨v, ?_⟩
    change φ.app U.val (e.app U.val v) = s
    rwa [hv]

private theorem imageIdealSheaf_sheafι {X : Scheme.{u}} (I : X.IdealSheafData) :
    I.sheafι.imageIdealSheaf = I := by
  ext U s
  rw [Scheme.Modules.Hom.imageIdealSheaf_ideal, Scheme.Modules.Hom.mem_imageIdeal]
  constructor
  · rintro ⟨t, rfl⟩
    rw [← I.sections_eq_ideal U]
    exact I.sheafι_app_mem U.val t
  · intro hs
    rw [← I.sections_eq_ideal U] at hs
    exact ⟨I.sectionMk s hs, I.sheafι_app_sectionMk s hs⟩

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of the image subscheme agrees with the scheme cut out by the pulled back morphism. -/
theorem imageIdealSheaf_comap_eq {X Y : Scheme.{u}} (g : X ⟶ Y) {M : Y.Modules}
    [M.IsQuasicoherent] (φ : M ⟶ 𝟙_ Y.Modules) :
    φ.imageIdealSheaf.comap g =
      (((Scheme.Modules.pullback g).map φ) ≫ (Scheme.Modules.pullbackObjUnitIso g).hom).imageIdealSheaf := by
  let I := φ.imageIdealSheaf
  let F := Scheme.Modules.pullback g
  have : F.IsLeftAdjoint := (Scheme.Modules.pullbackPushforwardAdjunction g).isLeftAdjoint
  let e := F.map φ.toImageIdealSheaf ≫ I.pullbackSheafHom g
  have : Epi e := inferInstanceAs (Epi (F.map φ.toImageIdealSheaf ≫ I.pullbackSheafHom g))
  have he : e ≫ (I.comap g).sheafι = F.map φ ≫ (Scheme.Modules.pullbackObjUnitIso g).hom := by
    calc
      e ≫ (I.comap g).sheafι =
          F.map φ.toImageIdealSheaf ≫ (I.pullbackSheafHom g ≫ (I.comap g).sheafι) :=
        Category.assoc _ _ _
      _ = F.map φ.toImageIdealSheaf ≫ (F.map I.sheafι ≫ (Scheme.Modules.pullbackObjUnitIso g).hom) :=
        congrArg (fun v ↦ F.map φ.toImageIdealSheaf ≫ v) (I.pullbackSheafHom_sheafι g)
      _ = F.map (φ.toImageIdealSheaf ≫ I.sheafι) ≫ (Scheme.Modules.pullbackObjUnitIso g).hom := by
        rw [F.map_comp]
        exact (Category.assoc _ _ _).symm
      _ = F.map φ ≫ (Scheme.Modules.pullbackObjUnitIso g).hom := by
        rw [φ.toImageIdealSheaf_ι]
  rw [← he, imageIdealSheaf_epi_comp, imageIdealSheaf_sheafι]

/-- If the evaluation on an integral fibre is nonzero, the pulled back ideal cuts out an
effective Cartier divisor on that fibre. -/
theorem isEffectiveCartier_comap_imageIdealSheaf_of_nonzero
    {X Y : Scheme.{u}} [IsIntegral Y] (g : Y ⟶ X) (L : InvertibleSheaf X)
    (φ : L.obj ⟶ 𝟙_ X.Modules)
    (hne : (Scheme.Modules.pullback g).map φ ≫ (Scheme.Modules.pullbackObjUnitIso g).hom ≠ 0) :
    (φ.imageIdealSheaf.comap g).IsEffectiveCartier := by
  let L' := (InvertibleSheaf.pullback g).obj L
  let φ' : L'.obj ⟶ 𝟙_ Y.Modules :=
    (Scheme.Modules.pullback g).map φ ≫ (Scheme.Modules.pullbackObjUnitIso g).hom
  have : Mono φ' := L'.mono_of_ne_zero_to_unit φ' hne
  rw [imageIdealSheaf_comap_eq]
  exact L'.isEffectiveCartier_imageIdealSheaf φ'

/-- A principal quotient of a flat noetherian algebra is flat over the base if the equation
is regular on all its residue fibres. This supplies the affine flatness check for evaluation. -/
theorem flat_principalQuotient_of_isSMulRegular_fibres
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Module.Flat A B] (b : B)
    (h : ∀ (p : Ideal A) [p.IsPrime], IsSMulRegular (p.Fiber B)
      ((1 : p.ResidueField) ⊗ₜ[A] b)) :
    Module.Flat A (B ⧸ Ideal.span {b}) := by
  let eqQuot : (B ⧸ Ideal.span {b}) ≃ₗ[B] QuotSMulTop b B :=
    Submodule.quotEquivOfEq _ _ (by
      rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top])
  suffices hQ : Module.Flat A (QuotSMulTop b B) by
    let _ := hQ
    exact Module.Flat.of_linearEquiv (eqQuot.restrictScalars A)
  refine Module.flat_of_isLocalized_maximal B (QuotSMulTop b B)
    (fun q _ ↦ LocalizedModule q.primeCompl (QuotSMulTop b B))
    (fun q _ ↦ LocalizedModule.mkLinearMap q.primeCompl _) fun q hq ↦ ?_
  let p := q.comap (algebraMap A B)
  let _ : p.IsPrime := Ideal.IsPrime.comap (algebraMap A B)
  let Bq := Localization.AtPrime q
  let bq := algebraMap B Bq b
  have hflat : Module.Flat A (Bq ⧸ Ideal.span {bq}) :=
    (Module.Flat.isSMulRegular_localization_of_isSMulRegular_fiber p (h p) q rfl).2
  let eqQuot' : (Bq ⧸ Ideal.span {bq}) ≃ₗ[Bq] QuotSMulTop bq Bq :=
    Submodule.quotEquivOfEq _ _ (by
      rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top])
  let e : LocalizedModule q.primeCompl B ≃ₗ[Bq] Bq :=
    (IsLocalizedModule.iso q.primeCompl (Algebra.linearMap B Bq)).extendScalarsOfIsLocalization
      q.primeCompl Bq
  let e' := localizedQuotSMulTopEquiv B b q.primeCompl ≪≫ₗ QuotSMulTop.congr bq e
  exact Module.Flat.of_linearEquiv
    ((e' ≪≫ₗ eqQuot'.symm).restrictScalars A)

section RelativeCartier

variable {X S : Scheme.{u}}

/- The affine fibre chart calculation is adapted from Tau Ceti's
EffectiveCartierDivisor/Fiber.lean (Apache-2.0). -/
open Algebra.TensorProduct in
/-- Let `U ⊆ X` and `W ⊆ S` be affine opens with `f(U) ⊆ W`, so that `B = Γ(X, U)` is an algebra
over `A = Γ(S, W)`, and let `P` be a prime of `A`. If the fibre of `I` over the field-valued point
`Spec κ(P) ⟶ Spec A ⟶ S` is an effective Cartier divisor, then on the chart
`Spec (κ(P) ⊗[A] B)` of that fibre the ideal `I(U)` generates, in the local ring at every prime
`Q`, a principal ideal with a nonzerodivisor generator. -/
private theorem exists_map_fiber_eq_span_singleton {I : X.IdealSheafData}
    {f : X ⟶ S} {W : S.Opens} (hW : IsAffineOpen W) (U : X.affineOpens) (hUW : U.val ≤ f ⁻¹ᵁ W)
    [Algebra Γ(S, W) Γ(X, U)] (hφ : f.appLE W U hUW = CommRingCat.ofHom (algebraMap _ _))
    (P : Ideal Γ(S, W)) [P.IsPrime]
    (h : (I.comap (pullback.fst f (Spec.map (CommRingCat.ofHom
      (algebraMap Γ(S, W) P.ResidueField)) ≫ hW.fromSpec))).IsEffectiveCartier)
    (Q : Ideal (P.Fiber Γ(X, U))) [Q.IsPrime] :
    ∃ g : Localization.AtPrime Q, IsSMulRegular (Localization.AtPrime Q) g ∧
      ((I.ideal U).map (includeRight : Γ(X, U) →ₐ[Γ(S, W)] P.Fiber Γ(X, U))).map
        (algebraMap (P.Fiber Γ(X, U)) (Localization.AtPrime Q)) = Ideal.span {g} := by
  -- The chart: `Spec (κ(P) ⊗[A] B) ≅ Spec κ(P) ×_{Spec A} Spec B` is an open subscheme of the
  -- fibre `X ×_S Spec κ(P)`.
  have hU : IsAffineOpen U.val := U.property
  have e₁ : Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W) Γ(X, U))) ≫ hW.fromSpec =
      hU.fromSpec ≫ f := hφ ▸ IsAffineOpen.SpecMap_appLE_fromSpec f hW hU hUW
  let m := pullback.map _ (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W) P.ResidueField))) f _
    hU.fromSpec (𝟙 _) hW.fromSpec e₁ (Category.id_comp _).symm
  have : IsOpenImmersion m := Scheme.pullback_map_isOpenImmersion _ _ _ _ _ _ _ _ _
  let c := (pullbackSpecIso Γ(S, W) P.ResidueField Γ(X, U)).inv ≫ (pullbackSymmetry _ _).hom ≫ m
  have hc : c ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom includeRight.toRingHom) ≫ hU.fromSpec := by
    simp [c, m]
  have hI := h.comap c
  rw [← comap_comp, hc, comap_comp, comap_fromSpec_eq_ofIdealTop,
    comap_ofIdealTop_map_ΓSpecIso_inv] at hI
  exact hI.exists_map_algebraMap_eq_span_singleton Q

open Algebra.TensorProduct in
/-- Let `U ⊆ X` and `W ⊆ S` be affine opens with `f(U) ⊆ W`, so that `B = Γ(X, U)` is an algebra
over `A = Γ(S, W)`, and let `P` be a prime of `A`. If `I(U)` is generated by `a` and the fibre of
`I` over the field-valued point `Spec κ(P) ⟶ Spec A ⟶ S` is an effective Cartier divisor, then
`1 ⊗ a` is a nonzerodivisor on the fibre ring `κ(P) ⊗[A] B`. -/
theorem isSMulRegular_fiber_of_ideal_eq_span_singleton
    {I : X.IdealSheafData} {f : X ⟶ S} {W : S.Opens} (hW : IsAffineOpen W) (U : X.affineOpens)
    (hUW : U.val ≤ f ⁻¹ᵁ W) [Algebra Γ(S, W) Γ(X, U)]
    (hφ : f.appLE W U hUW = CommRingCat.ofHom (algebraMap _ _)) (P : Ideal Γ(S, W)) [P.IsPrime]
    (h : (I.comap (pullback.fst f (Spec.map (CommRingCat.ofHom
      (algebraMap Γ(S, W) P.ResidueField)) ≫ hW.fromSpec))).IsEffectiveCartier)
    {a : Γ(X, U)} (hIa : I.ideal U = Ideal.span {a}) :
    IsSMulRegular (P.Fiber Γ(X, U)) ((1 : P.ResidueField) ⊗ₜ[Γ(S, W)] a) := by
  -- It suffices that every `y` killed by `1 ⊗ a` vanishes at every maximal ideal `Q`.
  refine .of_right_eq_zero_of_smul fun y hy ↦ ?_
  refine eq_zero_of_localization y fun Q hQ ↦ ?_
  -- In the local ring at `Q`, the image of `1 ⊗ a` generates the same ideal as a nonzerodivisor
  -- `g`, so it is a nonzerodivisor.
  obtain ⟨g, hg, hIg⟩ := exists_map_fiber_eq_span_singleton hW U hUW hφ P h Q
  rw [hIa, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
    includeRight_apply] at hIg
  have hreg := hg.of_span_singleton_le hIg.symm.le
  -- So `y` vanishes at `Q`.
  refine hreg.right_eq_zero_of_smul ?_
  rw [smul_eq_mul, ← map_mul, ← smul_eq_mul, hy, map_zero]

/-- A locally principal ideal in a flat map of locally noetherian schemes is
relative effective Cartier when its restrictions to all residue fibres are effective Cartier. -/
theorem isRelativeEffectiveCartier_of_locallyPrincipal_of_residueFibers
    [IsLocallyNoetherian X] [IsLocallyNoetherian S] {f : X ⟶ S} [Flat f]
    (I : X.IdealSheafData)
    (hPrincipal : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
      ∃ a : Γ(X, U), I.ideal U = Ideal.span {a})
    (hFiber : ∀ s : S, (I.comap (f.fiberι s)).IsEffectiveCartier) :
    I.IsRelativeEffectiveCartier f := by
  have : Flat (I.subschemeι ≫ f) := by
    apply I.flat_subschemeι_comp_of_forall_exists f
    intro W x hxW
    obtain ⟨U, hUW, hxU, a, hUa⟩ :=
      I.exists_eq_span_singleton_le_of_locallyPrincipal hPrincipal (f ⁻¹ᵁ W.val) hxW
    refine ⟨U, hUW, hxU, ?_⟩
    let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
    change Module.Flat Γ(S, W) (Γ(X, U) ⧸ I.ideal U)
    rw [hUa]
    have : IsNoetherianRing Γ(S, W) := IsLocallyNoetherian.component_noetherian W
    have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
    have : Module.Flat Γ(S, W) Γ(X, U) := RingHom.flat_algebraMap_iff.mp
      (f.flat_appLE W.property U.property hUW)
    apply flat_principalQuotient_of_isSMulRegular_fibres
    intro P _
    exact isSMulRegular_fiber_of_ideal_eq_span_singleton W.property U hUW rfl P
      (IsEffectiveCartier.comap_fst_of_comap_fiberι _ (hFiber _)) hUa
  exact isRelativeEffectiveCartier_iff_forall_isEffectiveCartier_comap_fiberι.mpr hFiber


set_option backward.isDefEq.respectTransparency false in
open AlgebraicGeometry.Scheme.Modules in
private theorem imageIdealSheaf_unit_ideal_top
    {Y : Scheme.{u}} [IsAffine Y] (ψ : 𝟙_ Y.Modules ⟶ 𝟙_ Y.Modules) :
    ψ.imageIdealSheaf.ideal ⟨⊤, isAffineOpen_top Y⟩ = Ideal.span {(show Γ(Y, ⊤) from ψ.app ⊤ (1 : Γ(Y, ⊤)))} := by
  ext s
  rw [Hom.imageIdealSheaf_ideal, Hom.mem_imageIdeal, Ideal.mem_span_singleton]
  let L : Γ(Y, ⊤) →ₗ[Γ(Y, ⊤)] Γ(Y, ⊤) := (ψ.val.app (op ⊤)).hom
  have hL (r : Γ(Y, ⊤)) : L r = L 1 * r := by
    have hr : L (r • (1 : Γ(Y, ⊤))) = r • L 1 := L.map_smul r 1
    simpa [smul_eq_mul, mul_comm] using hr
  change (∃ t, L t = s) ↔ L 1 ∣ s
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, hr.symm.trans (hL r)⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, (hL r).trans hr.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The image of a map from an invertible sheaf to the structure sheaf is locally principal,
including at points where the map vanishes identically. -/
theorem imageIdealSheaf_lineBundle_locallyPrincipal (L : InvertibleSheaf X)
    (φ : L.obj ⟶ 𝟙_ X.Modules) (x : X) :
    ∃ U : X.affineOpens, x ∈ U.val ∧ ∃ a : Γ(X, U), φ.imageIdealSheaf.ideal U = Ideal.span {a} := by
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L.obj := L.property
  obtain ⟨U, hU, hxU, -, ⟨e⟩⟩ := Scheme.Modules.exists_isAffineOpen_mem_trivialization_le
    L.obj (TopologicalSpace.Opens.mem_top x)
  let Uₐ : X.affineOpens := ⟨U, hU⟩
  have : IsAffine U.toScheme := hU
  let e' : 𝟙_ U.toScheme.Modules ≅ (Scheme.Modules.pullback U.ι).obj L.obj :=
    e ≪≫ (Scheme.Modules.restrictFunctorIsoPullback U.ι).app L.obj
  let ψ : 𝟙_ U.toScheme.Modules ⟶ 𝟙_ U.toScheme.Modules :=
    e'.hom ≫ ((Scheme.Modules.pullback U.ι).map φ ≫ (Scheme.Modules.pullbackObjUnitIso U.ι).hom)
  have hI : ψ.imageIdealSheaf = φ.imageIdealSheaf.comap U.ι := by
    rw [imageIdealSheaf_comap_eq]
    exact imageIdealSheaf_epi_comp e'.hom _
  have h := imageIdealSheaf_unit_ideal_top ψ
  rw [hI, show U.ι = Uₐ.val.ι from rfl, comap_ι_eq_ofIdealTop] at h
  let a : Γ(U, ⊤) := ψ.app ⊤ (1 : Γ(U, ⊤))
  have hEq : (φ.imageIdealSheaf.ideal Uₐ).map U.topIso.inv.hom = Ideal.span {a} := by
    simpa [a, ofIdealTop_ideal] using h
  refine ⟨Uₐ, hxU, U.topIso.hom a, ?_⟩
  have hmap := congrArg (Ideal.map U.topIso.hom.hom) hEq
  rwa [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id,
    Ideal.map_span, Set.image_singleton] at hmap

/-- Fibrewise nonzero evaluation on integral fibres gives an actual relative effective
Cartier divisor over a locally noetherian base. -/
theorem isRelativeEffectiveCartier_imageIdealSheaf_of_fibrewise_nonzero
    [IsLocallyNoetherian X] [IsLocallyNoetherian S] (f : X ⟶ S) [Flat f]
    [∀ s : S, IsIntegral (f.fiber s)] (L : InvertibleSheaf X) (φ : L.obj ⟶ 𝟙_ X.Modules)
    (h : ∀ s : S, (Scheme.Modules.pullback (f.fiberι s)).map φ ≫
      (Scheme.Modules.pullbackObjUnitIso (f.fiberι s)).hom ≠ 0) :
    φ.imageIdealSheaf.IsRelativeEffectiveCartier f :=
  isRelativeEffectiveCartier_of_locallyPrincipal_of_residueFibers _
    (imageIdealSheaf_lineBundle_locallyPrincipal L φ)
    (fun s ↦ isEffectiveCartier_comap_imageIdealSheaf_of_nonzero (f.fiberι s) L φ (h s))

/-- On a proper relative curve the divisor cut out by a fibrewise nonzero evaluation
is finite and flat over the base. -/
theorem finite_flat_evaluation_divisor_of_fibrewise_nonzero
    [IsLocallyNoetherian X] [IsLocallyNoetherian S] (f : X ⟶ S) [Flat f] [IsProper f]
    [RelativeDimensionLE 1 f] [∀ s : S, IsIntegral (f.fiber s)]
    (L : InvertibleSheaf X) (φ : L.obj ⟶ 𝟙_ X.Modules)
    (h : ∀ s : S, (Scheme.Modules.pullback (f.fiberι s)).map φ ≫
      (Scheme.Modules.pullbackObjUnitIso (f.fiberι s)).hom ≠ 0) :
    IsFinite (φ.imageIdealSheaf.subschemeι ≫ f) ∧ Flat (φ.imageIdealSheaf.subschemeι ≫ f) := by
  have hD := isRelativeEffectiveCartier_imageIdealSheaf_of_fibrewise_nonzero f L φ h
  exact ⟨hD.isFinite, hD.flat⟩

/-- The rank of the finite flat evaluation divisor on each residue fibre equals the
Euler degree of the inverse evaluated line-bundle class on that fibre. -/
theorem finrank_evaluation_divisor_eq_eulerDegree
    [IsLocallyNoetherian X] [IsLocallyNoetherian S] (f : X ⟶ S) [Flat f] [IsProper f]
    [RelativeDimensionLE 1 f] [∀ s : S, IsIntegral (f.fiber s)]
    (L : InvertibleSheaf X) (φ : L.obj ⟶ 𝟙_ X.Modules)
    (h : ∀ s : S, (Scheme.Modules.pullback (f.fiberι s)).map φ ≫
      (Scheme.Modules.pullbackObjUnitIso (f.fiberι s)).hom ≠ 0) (s : S) :
    letI := f.fiberOverSpecResidueField s
    LineBundleClass.eulerDegree (S.residueField s)
      (LineBundleClass.pullback (f.fiberι s) (LineBundleClass.mk L))⁻¹ =
        ((φ.imageIdealSheaf.subschemeι ≫ f).finrank s : ℤ) := by
  let _ := f.fiberOverSpecResidueField s
  let L' := (InvertibleSheaf.pullback (f.fiberι s)).obj L
  let φ' : L'.obj ⟶ 𝟙_ (f.fiber s).Modules :=
    (Scheme.Modules.pullback (f.fiberι s)).map φ ≫
      (Scheme.Modules.pullbackObjUnitIso (f.fiberι s)).hom
  have : Mono φ' := L'.mono_of_ne_zero_to_unit φ' (h s)
  have hF := L'.isEffectiveCartier_imageIdealSheaf φ'
  have hbase : IsPullback (f.fiberι s) (f.fiberToSpecResidueField s) f (S.fromSpecResidueField s) :=
    IsPullback.of_hasPullback _ _
  have : IsProper (f.fiber s ↘ Spec (.of (S.residueField s))) := by
    change IsProper (f.fiberToSpecResidueField s)
    exact MorphismProperty.of_isPullback (P := @IsProper) hbase inferInstance
  have : RelativeDimensionLE 1 (f.fiber s ↘ Spec (.of (S.residueField s))) := by
    change RelativeDimensionLE 1 (f.fiberToSpecResidueField s)
    exact RelativeDimensionLE.of_isPullback hbase
  have hdim := RelativeDimensionLE.topologicalKrullDim_fiber_le (d := 1) (f := f) s
  have hfin (n : ℕ) : FiniteDimensional (S.residueField s)
      (Cohomology (InvertibleSheaf.trivial (f.fiber s)).obj n) :=
    finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one _ hdim n
  have := hfin 0
  have := hfin 1
  have : IsFinite (φ'.imageIdealSheaf.subschemeι ≫ (f.fiber s ↘ Spec (.of (S.residueField s)))) :=
    hF.isFinite_subschemeι_comp
  have hD := isRelativeEffectiveCartier_imageIdealSheaf_of_fibrewise_nonzero f L φ h
  have := hD.isFinite
  have := hD.flat
  let t : Spec (S.residueField s) := IsLocalRing.closedPoint (S.residueField s)
  rw [LineBundleClass.pullback_mk, ← L'.mk_toInvertibleSheaf_imageIdealSheaf φ',
    hF.eulerDegree_inv_mk_toInvertibleSheaf (S.residueField s) _ t]
  congr 1
  have hr := φ.imageIdealSheaf.finrank_comap_of_isPullback f (f.fiberι s)
    (f.fiberToSpecResidueField s) (S.fromSpecResidueField s) hbase t
  rw [Scheme.fromSpecResidueField_apply, imageIdealSheaf_comap_eq] at hr
  exact hr

/-- An epimorphism between invertible sheaves is a monomorphism. -/
theorem mono_of_epi_between_lineBundles (L M : InvertibleSheaf X)
    (g : L.obj ⟶ M.obj) [Epi g] : Mono g := by
  let F := TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X
  apply F.mono_of_mono_map
  apply (TopCat.Presheaf.mono_iff_stalk_mono (F.map g)).mpr
  intro x
  obtain ⟨eL⟩ := Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible L.obj x
  obtain ⟨eM⟩ := Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible M.obj x
  let e := eL.symm ≪≫ₗ eM
  have : Module.Finite (X.presheaf.stalk x) (M.obj.presheaf.stalk x) := Module.Finite.equiv eM
  have h := OrzechProperty.bijective_of_surjective_of_injective e.toLinearMap (g.stalkₗ x)
    e.injective (g.stalkₗ_surjective_of_epi x)
  apply ConcreteCategory.mono_of_injective
  exact h.injective

/-- The invertible ideal of the actual relative Cartier divisor recovers the
line-bundle class used for evaluation. -/
theorem mk_evaluation_divisor_ideal_eq
    {L : InvertibleSheaf X} (φ : L.obj ⟶ 𝟙_ X.Modules)
    (hD : φ.imageIdealSheaf.IsEffectiveCartier) :
    LineBundleClass.mk hD.toInvertibleSheaf = LineBundleClass.mk L := by
  let M := hD.toInvertibleSheaf
  let g : L.obj ⟶ M.obj :=
    φ.toImageIdealSheaf ≫ (eqToIso hD.toInvertibleSheaf_obj).inv
  have : Epi g := inferInstanceAs
    (Epi (φ.toImageIdealSheaf ≫ (eqToIso hD.toInvertibleSheaf_obj).inv))
  have : Mono g := mono_of_epi_between_lineBundles L M g
  have : IsIso g := isIso_of_mono_of_epi _
  exact (LineBundleClass.mk_eq_mk_iff.mpr ⟨asIso g⟩).symm

end RelativeCartier

end

end GonalityDensity

#print axioms GonalityDensity.imageIdealSheaf_comap_eq
#print axioms GonalityDensity.isEffectiveCartier_comap_imageIdealSheaf_of_nonzero
#print axioms GonalityDensity.flat_principalQuotient_of_isSMulRegular_fibres
#print axioms GonalityDensity.isRelativeEffectiveCartier_of_locallyPrincipal_of_residueFibers
#print axioms GonalityDensity.imageIdealSheaf_lineBundle_locallyPrincipal
#print axioms GonalityDensity.isRelativeEffectiveCartier_imageIdealSheaf_of_fibrewise_nonzero
#print axioms GonalityDensity.finite_flat_evaluation_divisor_of_fibrewise_nonzero
#print axioms GonalityDensity.finrank_evaluation_divisor_eq_eulerDegree
#print axioms GonalityDensity.mk_evaluation_divisor_ideal_eq
