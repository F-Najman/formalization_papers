import DensityCubeNativeKunneth
import DensityCubeProductIntegral
import DensityCubeNativeDegreeZero
import DensityCubeCechBaseChangeNaturality
import DensityCubeCechCoefficientNaturality
import DensityCubeBiprodTransfer

/-! # Degree-zero and degree-one tests for the actual rational faces of a product -/

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory ComplexShape
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Cube

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section Geometry

variable {k : Type u} [Field k] {X Y Q : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [Q.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [GeometricallyIntegral (X ↘ Spec (.of k))] [GeometricallyIntegral (Y ↘ Spec (.of k))]
    {pX : Q ⟶ X} {pY : Q ⟶ Y}
    (H : IsPullback pX pY (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    (x : Spec (.of k) ⟶ X) (hx : x ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (y : Spec (.of k) ⟶ Y) (hy : y ≫ (Y ↘ Spec (.of k)) = 𝟙 _)
    (hQ : Q ↘ Spec (.of k) = pX ≫ (X ↘ Spec (.of k)))
    {I J : Type u} [Finite I] [Finite J]
    (U : I → X.Opens) (V : J → Y.Opens)
    (hUa : ∀ a, IsAffineOpen (U a)) (hVa : ∀ b, IsAffineOpen (V b))
    (hU : (⊤ : X.Opens) = ⨆ a, U a) (hV : (⊤ : Y.Opens) = ⨆ b, V b)
    (a₀ : I) (hxa : Set.range x ⊆ U a₀) (b₀ : J) (hyb : Set.range y ⊆ V b₀)

local notation "B" => W pX pY U V
local notation "FX" => faceX H y hy
local notation "FY" => faceY H x hx

omit [IsProper (X ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [GeometricallyIntegral (X ↘ Spec (.of k))] [GeometricallyIntegral (Y ↘ Spec (.of k))]
    [Finite I] [Finite J] in
include hU hV in
private theorem iSup_productBox_eq_top :
    ⨆ w, (B) w = (⊤ : Q.Opens) := by
  apply top_unique
  intro q _
  have ha : pX q ∈ ⨆ a, U a := by rw [← hU]; trivial
  have hb : pY q ∈ ⨆ b, V b := by rw [← hV]; trivial
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp ha
  obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp hb
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(a,b), ⟨ha, hb⟩⟩

omit [IsProper (X ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [GeometricallyIntegral (X ↘ Spec (.of k))] [GeometricallyIntegral (Y ↘ Spec (.of k))] in
include hQ in
private theorem nativeFaceX_over :
    (FX) ≫ (Q ↘ Spec (.of k)) = (X ↘ Spec (.of k)) :=
  (congrArg ((FX) ≫ ·) hQ).trans (faceX_pr H y hy)

omit [IsProper (X ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [GeometricallyIntegral (X ↘ Spec (.of k))] [GeometricallyIntegral (Y ↘ Spec (.of k))] in
include hQ in
private theorem nativeFaceY_over :
    (FY) ≫ (Q ↘ Spec (.of k)) = (Y ↘ Spec (.of k)) :=
  (congrArg ((FY) ≫ ·) hQ).trans (faceY_pr H x hx)

include H hUa hVa hU hV hxa hyb in
set_option maxHeartbeats 2400000 in
/-- Both low-degree Čech restriction tests hold for the actual structure sheaf on the product
after restricting to the two rational coordinate faces. -/
theorem mono_homologyMap_productFaceCechUnit_low
    (B' : I × J → Q.Opens) (hB' : B' = B) (n : Fin 2) :
    Mono (HomologicalComplex.homologyMap (biprod.lift
      (fullCubeUnitCechPullback (FX) (nativeFaceX_over H y hy hQ) B')
      (fullCubeUnitCechPullback (FY) (nativeFaceY_over H x hx hQ) B')) (n : ℕ)) := by
  subst B'
  fin_cases n
  · change Mono (HomologicalComplex.homologyMap (biprod.lift
        (fullCubeUnitCechPullback (FX) (nativeFaceX_over H y hy hQ) (B))
        (fullCubeUnitCechPullback (FY) (nativeFaceY_over H x hx hQ) (B))) 0)
    let f := fullCubeUnitCechPullback (FX) (nativeFaceX_over H y hy hQ) (B)
    let g := fullCubeUnitCechPullback (FY) (nativeFaceY_over H x hx hQ) (B)
    have hPX : IsProper pX := MorphismProperty.of_isPullback (P := @IsProper) H.flip inferInstance
    have hGX : GeometricallyIntegral pX := MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
      H.flip inferInstance
    have hP : IsProper (Q ↘ Spec (.of k)) := by rw [hQ]; infer_instance
    have hG : GeometricallyIntegral (Q ↘ Spec (.of k)) := by rw [hQ]; exact geometricallyIntegral_cubeProduct H
    have hI : IsIntegral Q := GeometricallyIntegral.isIntegral_of_subsingleton (Q ↘ Spec (.of k))
    have hf : Mono (HomologicalComplex.homologyMap f 0) :=
      mono_homologyMap_fullCubeUnitCechPullback_natZero (FX) (nativeFaceX_over H y hy hQ) x hx (B)
        (iSup_productBox_eq_top U V hU hV)
    let E := HomologicalComplex.homologyFunctor (ModuleCat k) (up ℕ) 0
    have h : Mono (E.map (biprod.lift f g) ≫ E.map biprod.fst) := by
      rw [← E.map_comp, biprod.lift_fst]
      exact hf
    change Mono (E.map (biprod.lift f g))
    exact mono_of_mono _ (E.map biprod.fst)
  · exact mono_homologyMap_productFaceCechUnit H x hx y hy hQ U V hUa hVa hU hV a₀ hxa b₀ hyb

end Geometry

section Scalar

variable {R S : Type u} [CommRing R] [Field S] [Algebra R S]
    {X Y₁ Y₂ X' Y₁' Y₂' : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y₁.Over (Spec (.of R))] [Y₂.Over (Spec (.of R))]
    [X'.Over (Spec (.of S))] [Y₁'.Over (Spec (.of S))] [Y₂'.Over (Spec (.of S))]
    {a : X' ⟶ X} {b₁ : Y₁' ⟶ Y₁} {b₂ : Y₂' ⟶ Y₂}
    (ha : IsPullback a (X' ↘ Spec (.of S)) (X ↘ Spec (.of R)) (Spec.algebraMap R S))
    (hb₁ : IsPullback b₁ (Y₁' ↘ Spec (.of S)) (Y₁ ↘ Spec (.of R)) (Spec.algebraMap R S))
    (hb₂ : IsPullback b₂ (Y₂' ↘ Spec (.of S)) (Y₂ ↘ Spec (.of R)) (Spec.algebraMap R S))
    (j₁ : Y₁ ⟶ X) (hj₁ : j₁ ≫ (X ↘ Spec (.of R)) = Y₁ ↘ Spec (.of R))
    (j₂ : Y₂ ⟶ X) (hj₂ : j₂ ≫ (X ↘ Spec (.of R)) = Y₂ ↘ Spec (.of R))
    (j₁' : Y₁' ⟶ X') (hj₁' : j₁' ≫ (X' ↘ Spec (.of S)) = Y₁' ↘ Spec (.of S))
    (j₂' : Y₂' ⟶ X') (hj₂' : j₂' ≫ (X' ↘ Spec (.of S)) = Y₂' ↘ Spec (.of S))
    (h₁ : b₁ ≫ j₁ = j₁' ≫ a) (h₂ : b₂ ≫ j₂ = j₂' ≫ a)
    (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type u} [Finite ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hUY₁ : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf (fun i ↦ j₁ ⁻¹ᵁ U i)))
    (hUY₂ : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf (fun i ↦ j₂ ⁻¹ᵁ U i)))

local notation "PB" g => Scheme.Modules.pullback g
local notation "F" => (ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex (up ℕ)
local notation "U'" => fun i ↦ a ⁻¹ᵁ U i
local notation "P" => (sectionsBasePresheafFunctor S)

include ha hb₁ hb₂ h₁ h₂ hU hUY₁ hUY₂ in
set_option maxHeartbeats 5200000 in
/-- On a fibre where the actual line bundle is trivial, the restriction tests for the
structure sheaf imply the same tests for extension of scalars of the relative complexes. -/
theorem mono_homologyMap_baseChangeCechPair_of_unit
    (e : (PB a).obj M ≅ 𝟙_ X'.Modules) (n : ℕ)
    (h : Mono (HomologicalComplex.homologyMap (biprod.lift
      (fullCubeUnitCechPullback j₁' hj₁' (U')) (fullCubeUnitCechPullback j₂' hj₂' (U'))) n)) :
    Mono (HomologicalComplex.homologyMap (biprod.lift
      ((F).map (fullCubeCechPullback j₁ hj₁ M U))
      ((F).map (fullCubeCechPullback j₂ hj₂ M U))) n) := by
  let ℋ := HomologicalComplex.homologyFunctor (ModuleCat S) (up ℕ) n
  let α := cechComplexBaseChangeIso ha U M hU
  let c := (cechComplexFunctor (U')).mapIso ((P).mapIso e)
  let f₁ := (F).map (fullCubeCechPullback j₁ hj₁ M U)
  let f₂ := (F).map (fullCubeCechPullback j₂ hj₂ M U)
  let g₁ := fullCubeCechPullback j₁' hj₁' ((PB a).obj M) (U')
  let g₂ := fullCubeCechPullback j₂' hj₂' ((PB a).obj M) (U')
  let i₁ := fullCubeUnitCechPullback j₁' hj₁' (U')
  let i₂ := fullCubeUnitCechPullback j₂' hj₂' (U')
  let β₁ := cechComplexBaseChangeIso hb₁ (fun i ↦ j₁ ⁻¹ᵁ U i) ((PB j₁).obj M) hUY₁
  let β₂ := cechComplexBaseChangeIso hb₂ (fun i ↦ j₂ ⁻¹ᵁ U i) ((PB j₂).obj M) hUY₂
  have H₁ : (fun i ↦ b₁ ⁻¹ᵁ j₁ ⁻¹ᵁ U i) = (fun i ↦ j₁' ⁻¹ᵁ a ⁻¹ᵁ U i) := by
    funext i
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h₁]
  have H₂ : (fun i ↦ b₂ ⁻¹ᵁ j₂ ⁻¹ᵁ U i) = (fun i ↦ j₂' ⁻¹ᵁ a ⁻¹ᵁ U i) := by
    funext i
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h₂]
  let γ₁ := cechCoverAndCoefficientMap H₁ ((P).map (cubePullbackSquareIso j₁ j₁' h₁ M).hom)
  let γ₂ := cechCoverAndCoefficientMap H₂ ((P).map (cubePullbackSquareIso j₂ j₂' h₂ M).hom)
  let d₁ := (cechComplexFunctor (fun i ↦ j₁' ⁻¹ᵁ (U') i)).map
    ((P).map (((PB j₁').mapIso e ≪≫ pullbackObjUnitIso j₁').hom))
  let d₂ := (cechComplexFunctor (fun i ↦ j₂' ⁻¹ᵁ (U') i)).map
    ((P).map (((PB j₂').mapIso e ≪≫ pullbackObjUnitIso j₂').hom))
  have hL₁ : f₁ ≫ β₁.hom ≫ γ₁ = α.hom ≫ g₁ :=
    cechComplexBaseChangeIso_natural_fullCubeCechPullback ha hb₁ j₁ hj₁ j₁' hj₁' h₁ M U hU hUY₁
  have hL₂ : f₂ ≫ β₂.hom ≫ γ₂ = α.hom ≫ g₂ :=
    cechComplexBaseChangeIso_natural_fullCubeCechPullback ha hb₂ j₂ hj₂ j₂' hj₂' h₂ M U hU hUY₂
  have hR₁ : g₁ ≫ d₁ = c.hom ≫ i₁ := fullCubeCechPullback_comp_trivialization j₁' hj₁' (U') e
  have hR₂ : g₂ ≫ d₂ = c.hom ≫ i₂ := fullCubeCechPullback_comp_trivialization j₂' hj₂' (U') e
  have he₁ : f₁ ≫ (β₁.hom ≫ γ₁) ≫ d₁ = (α.hom ≫ c.hom) ≫ i₁ := by
    rw [← Category.assoc f₁, hL₁, Category.assoc, hR₁, Category.assoc]
  have he₂ : f₂ ≫ (β₂.hom ≫ γ₂) ≫ d₂ = (α.hom ≫ c.hom) ≫ i₂ := by
    rw [← Category.assoc f₂, hL₂, Category.assoc, hR₂, Category.assoc]
  have hh₁ := congrArg ℋ.map he₁
  have hh₂ := congrArg ℋ.map he₂
  simp only [Functor.map_comp] at hh₁ hh₂
  apply (mono_map_biprodLift_iff ℋ _ _).mpr
  exact mono_biprodLift_of_commSquares _ _ _ _ (ℋ.map α.hom ≫ ℋ.map c.hom)
    (ℋ.map β₁.hom ≫ ℋ.map γ₁ ≫ ℋ.map d₁) (ℋ.map β₂.hom ≫ ℋ.map γ₂ ≫ ℋ.map d₂)
    (by simpa only [Category.assoc] using hh₁) (by simpa only [Category.assoc] using hh₂)
    ((mono_map_biprodLift_iff ℋ _ _).mp h)

end Scalar

#print axioms mono_homologyMap_productFaceCechUnit_low
#print axioms mono_homologyMap_baseChangeCechPair_of_unit

end
end GonalityDensity
