import DensityCubeAffineOpenness
import DensityCubeProductFaces
import DensityCubeRationalSlice

/-! # The actual theorem-of-the-cube argument on an affine third factor -/

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Cube
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 2500
set_option Elab.async false
set_option linter.unusedSectionVars false

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsNoetherianRing R]
    {X Y Q : Scheme.{u}} {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)}
    [IsProper f] [IsProper g] [GeometricallyIntegral f] [GeometricallyIntegral g]
    [Flat f] [Flat g]
    {pX : Q ⟶ X} {pY : Q ⟶ Y} (H : IsPullback pX pY f g)
    (x : Spec (.of k) ⟶ X) (hx : x ≫ f = 𝟙 _)
    (y : Spec (.of k) ⟶ Y) (hy : y ≫ g = 𝟙 _)
    {I J : Type u} [Finite I] [Finite J]
    (U : I → X.Opens) (V : J → Y.Opens)
    (hUa : ∀ i, IsAffineOpen (U i)) (hVa : ∀ j, IsAffineOpen (V j))
    (hU : (⊤ : X.Opens) = ⨆ i, U i) (hV : (⊤ : Y.Opens) = ⨆ j, V j)
    (i₀ : I) (hi : Set.range x ⊆ U i₀) (j₀ : J) (hj : Set.range y ⊆ V j₀)

local notation "q" => pX ≫ f
local notation "r" => Spec.algebraMap k R
local notation "XR" => pullback f (r)
local notation "YR" => pullback g (r)
local notation "QR" => pullback (q) (r)
local notation "qR" => pullback.snd (q) (r)
local notation "pr" f => pullback.fst f (r)
local notation "f₀" => faceX H y hy
local notation "g₀" => faceY H x hx
local notation "hf₀" => faceX_pr H y hy
local notation "hg₀" => faceY_pr H x hx
local notation "jX" => cubeBaseChangeMap (r) (f₀) (hf₀)
local notation "jY" => cubeBaseChangeMap (r) (g₀) (hg₀)
local notation "B" => W pX pY U V
local notation "BR" => fun ij ↦ (pr (q)) ⁻¹ᵁ (B) ij
local notation "PB" t => Scheme.Modules.pullback t

variable
    (hProjX : letI : X.Over (Spec (.of k)) := ⟨f⟩; X.IsProjectiveOver k)
    (hProjY : letI : Y.Over (Spec (.of k)) := ⟨g⟩; Y.IsProjectiveOver k)
    (hProjQ : @Scheme.IsProjectiveOver k _ Q ⟨pX ≫ f⟩)

omit [IsProper f] [IsProper g] [GeometricallyIntegral f] [GeometricallyIntegral g]
    [Flat f] [Flat g] [Finite I] [Finite J] in
include hU hV in
theorem iSup_affineCubeBoxes :
    ⨆ w, (B) w = (⊤ : Q.Opens) := by
  apply top_unique
  intro z _
  have ha : pX z ∈ ⨆ a, U a := by rw [← hU]; trivial
  have hb : pY z ∈ ⨆ b, V b := by rw [← hV]; trivial
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp ha
  obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp hb
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(a,b), ⟨ha,hb⟩⟩

include H hUa hVa hU hV hi hj hProjX hProjY hProjQ in
set_option maxHeartbeats 11000000 in
/-- For the product of two proper geometrically integral projective varieties with an affine
third factor, triviality on the two coordinate faces makes the actual trivial-fibre locus open.
The proof computes both restriction tests on the scheme-theoretic residue-field products. -/
theorem isOpen_trivialFibreLocus_affineProduct
    (L : InvertibleSheaf (QR))
    (hL₁ : LineBundleClass.mk ((InvertibleSheaf.pullback (jX)).obj L) = 1)
    (hL₂ : LineBundleClass.mk ((InvertibleSheaf.pullback (jY)).obj L) = 1) :
    IsOpen (@trivialInvertibleFibreLocus R _ (QR) ⟨qR⟩ L) := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  let : Y.Over (Spec (.of k)) := ⟨g⟩
  let : Q.Over (Spec (.of k)) := ⟨q⟩
  have : X.IsProjectiveOver k := hProjX
  have : Y.IsProjectiveOver k := hProjY
  have : @Scheme.IsProjectiveOver k _ Q ⟨pX ≫ f⟩ := hProjQ
  let : (XR).Over (Spec (.of R)) := ⟨pullback.snd f (r)⟩
  let : (YR).Over (Spec (.of R)) := ⟨pullback.snd g (r)⟩
  let : (QR).Over (Spec (.of R)) := ⟨qR⟩
  have : (XR).IsProjectiveOver R := isProjectiveOver_of_isPullbackSpecAlgebraMap
    (R := k) (S := R) (IsPullback.of_hasPullback f (r))
  have : (YR).IsProjectiveOver R := isProjectiveOver_of_isPullbackSpecAlgebraMap
    (R := k) (S := R) (IsPullback.of_hasPullback g (r))
  have : (QR).IsProjectiveOver R := isProjectiveOver_of_isPullbackSpecAlgebraMap
    (R := k) (S := R) (IsPullback.of_hasPullback (q) (r))
  have : GeometricallyIntegral pX := MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
    H.flip inferInstance
  have : GeometricallyIntegral (q) := geometricallyIntegral_cubeProduct H
  have : GeometricallyIntegral ((XR) ↘ Spec (.of R)) := inferInstanceAs
    (GeometricallyIntegral (pullback.snd f (r)))
  have : GeometricallyIntegral ((YR) ↘ Spec (.of R)) := inferInstanceAs
    (GeometricallyIntegral (pullback.snd g (r)))
  have : GeometricallyIntegral ((QR) ↘ Spec (.of R)) := inferInstanceAs
    (GeometricallyIntegral (qR))
  have : Flat pX := MorphismProperty.of_isPullback (P := @Flat) H.flip inferInstance
  have : Flat (q) := inferInstance
  have : Flat ((XR) ↘ Spec (.of R)) := inferInstanceAs (Flat (pullback.snd f (r)))
  have : Flat ((YR) ↘ Spec (.of R)) := inferInstanceAs (Flat (pullback.snd g (r)))
  have : Flat ((QR) ↘ Spec (.of R)) := inferInstanceAs (Flat (qR))
  have : IsSeparated (terminal.from Q) := by
    rw [← terminal.comp_from (q)]
    have : IsSeparated (q) := inferInstanceAs (IsSeparated (Q ↘ Spec (.of k)))
    infer_instance
  have hBoxes (s : Finset (I × J)) (hs : s.Nonempty) : IsAffineOpen (s.inf (B)) :=
    IsAffineOpen.finset_inf s hs fun ij _ ↦
      IsAffineOpen.inf_preimage_of_cubePullback H (isAffineOpen_top _)
        (hUa ij.1) (by simp) (hVa ij.2) (by simp) rfl
  have hCover : ⨆ z, (BR) z = ⊤ := by
    rw [← (pr (q)).preimage_iSup, iSup_affineCubeBoxes U V hU hV, Scheme.Hom.preimage_top]
  have hAffinePr : IsAffineHom (pr (q)) := MorphismProperty.pullback_fst
    (P := @IsAffineHom) _ _ inferInstance
  have hBR := (pr (q)).isAffineOpen_finset_inf_preimage hBoxes
  have hJX : (jX) ≫ (qR) = pullback.snd f (r) := cubeBaseChangeMap_snd _ _ _
  have hJY : (jY) ≫ (qR) = pullback.snd g (r) := cubeBaseChangeMap_snd _ _ _
  have hsepPX : IsSeparated pX := MorphismProperty.of_isPullback (P := @IsSeparated) H.flip inferInstance
  have hsepPY : IsSeparated pY := MorphismProperty.of_isPullback (P := @IsSeparated) H inferInstance
  have hclosedX : IsClosedImmersion (f₀) := by
    have : IsClosedImmersion ((f₀) ≫ pX) := by rw [faceX_fst]; infer_instance
    exact IsClosedImmersion.of_comp (f₀) pX
  have hclosedY : IsClosedImmersion (g₀) := by
    have : IsClosedImmersion ((g₀) ≫ pY) := by rw [faceY_snd]; infer_instance
    exact IsClosedImmersion.of_comp (g₀) pY
  have hclosedXR : IsClosedImmersion (jX) := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_cubeBaseChangeMap (r) (f₀) (hf₀)).flip hclosedX
  have hclosedYR : IsClosedImmersion (jY) := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_cubeBaseChangeMap (r) (g₀) (hg₀)).flip hclosedY
  have hBRX := (jX).isAffineOpen_finset_inf_preimage hBR
  have hBRY := (jY).isAffineOpen_finset_inf_preimage hBR
  let : LinearOrder (I × J) := LinearOrder.lift' _ (Finite.equivFin (I × J)).injective
  let Test (N : InvertibleSheaf (QR)) (p : PrimeSpectrum R) (n : ℕ) :=
    let F := (ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex (.up ℕ)
    Mono (HomologicalComplex.homologyMap (biprod.lift
      (F.map (fullCubeCechPullback (R := R) (jX) hJX N.obj (BR)))
      (F.map (fullCubeCechPullback (R := R) (jY) hJY N.obj (BR)))) n)
  have hTests (p : PrimeSpectrum R) (hp : p ∈ trivialInvertibleFibreLocus (R := R) L) (n : Fin 2) :
      Test L p n ∧ Test L.dual p n := by
    let K := p.asIdeal.ResidueField
    let s := Spec.algebraMap R K
    let a := s ≫ (r)
    let xK := pullback f a
    let yK := pullback g a
    let qK := pullback (q) a
    let : xK.Over (Spec (.of K)) := ⟨pullback.snd f a⟩
    let : yK.Over (Spec (.of K)) := ⟨pullback.snd g a⟩
    let : qK.Over (Spec (.of K)) := ⟨pullback.snd (q) a⟩
    let jXK := cubeBaseChangeMap a (f₀) (hf₀)
    let jYK := cubeBaseChangeMap a (g₀) (hg₀)
    have pXK : jXK ≫ (qK ↘ Spec (.of K)) = xK ↘ Spec (.of K) := cubeBaseChangeMap_snd _ _ _
    have pYK : jYK ≫ (qK ↘ Spec (.of K)) = yK ↘ Spec (.of K) := cubeBaseChangeMap_snd _ _ _
    let bX := cubeNestedBaseChange (r) s f
    let bY := cubeNestedBaseChange (r) s g
    let bQ := cubeNestedBaseChange (r) s (q)
    have Hx : IsPullback bX (xK ↘ Spec (.of K)) ((XR) ↘ Spec (.of R)) s :=
      isPullback_cubeNestedBaseChange _ _ _
    have Hy : IsPullback bY (yK ↘ Spec (.of K)) ((YR) ↘ Spec (.of R)) s :=
      isPullback_cubeNestedBaseChange _ _ _
    have Hq : IsPullback bQ (qK ↘ Spec (.of K)) ((QR) ↘ Spec (.of R)) s :=
      isPullback_cubeNestedBaseChange _ _ _
    have hX : bX ≫ (jX) = jXK ≫ bQ := cubeNestedBaseChange_naturality (r) (f₀) (hf₀) s
    have hY : bY ≫ (jY) = jYK ≫ bQ := cubeNestedBaseChange_naturality (r) (g₀) (hg₀) s
    have hBox : (fun ij ↦ bQ ⁻¹ᵁ (BR) ij) = fun ij ↦ pullback.fst (q) a ⁻¹ᵁ (B) ij := by
      funext ij
      rw [← Scheme.Hom.comp_preimage, cubeNestedBaseChange_fst]
    have hUnit := mono_homologyMap_baseChangedProductFace_low (K := K) H x hx y hy a U V
      hUa hVa hU hV i₀ hi j₀ hj _ hBox n
    have htrivDual : p ∈ trivialInvertibleFibreLocus (R := R) L.dual := by
      change LineBundleClass.mk ((InvertibleSheaf.pullback (pullback.fst (qR) s)).obj L.dual) = 1
      change LineBundleClass.mk ((InvertibleSheaf.pullback (pullback.fst (qR) s)).obj L) = 1 at hp
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
        LineBundleClass.pullback_mk, hp, inv_one]
    have he (N : InvertibleSheaf (QR)) (hn : p ∈ trivialInvertibleFibreLocus (R := R) N) :
        (PB bQ).obj N.obj ≅ 𝟙_ qK.Modules := by
      let v := pullback.fst (qR) s
      have hh : LineBundleClass.mk ((InvertibleSheaf.pullback v).obj N) = 1 := hn
      let ev := (LineBundleClass.mk_eq_one_iff.mp hh).some
      let d := Hq.isoPullback.hom
      exact ((pullbackComp d v).app N.obj ≪≫ (pullbackCongr Hq.isoPullback_hom_fst).app N.obj).symm ≪≫
        (PB d).mapIso ev ≪≫ pullbackObjUnitIso d
    have t₁ := mono_homologyMap_baseChangeCechPair_of_unit (R := R) (S := K)
      (X := QR) (Y₁ := XR) (Y₂ := YR) (X' := qK) (Y₁' := xK) (Y₂' := yK)
      Hq Hx Hy (jX) hJX (jY) hJY jXK pXK jYK pYK hX hY L.obj
      (BR) hBR hBRX hBRY (he L hp) (n : ℕ) hUnit
    have t₂ := mono_homologyMap_baseChangeCechPair_of_unit (R := R) (S := K)
      (X := QR) (Y₁ := XR) (Y₂ := YR) (X' := qK) (Y₁' := xK) (Y₂' := yK)
      Hq Hx Hy (jX) hJX (jY) hJY jXK pXK jYK pYK hX hY L.dual.obj
      (BR) hBR hBRX hBRY (he L.dual htrivDual) (n : ℕ) hUnit
    constructor
    · exact t₁
    · exact t₂
  have hOpen : IsOpen (trivialInvertibleFibreLocus (R := R) L) :=
    isOpen_trivialInvertibleFibreLocus_of_twoFaceTests (R := R) (X := QR)
      (Y₁ := XR) (Y₂ := YR) (jX) hJX (jY) hJY (BR) hBR hCover hBRX hBRY L hL₁ hL₂ hTests
  exact hOpen

#print axioms isOpen_trivialFibreLocus_affineProduct

end
end GonalityDensity
