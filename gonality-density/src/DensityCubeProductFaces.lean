import DensityCubeProductBaseChange
import DensityCubeFibreTests

/-! # Coordinate faces and box covers on a field fibre of a relative product -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open AlgebraicGeometry.Cube
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

private theorem mono_unitFacePair_of_eq
    {K : Type u} [Field K] {X Y₁ Y₂ : Scheme.{u}}
    [X.Over (Spec (.of K))] [Y₁.Over (Spec (.of K))] [Y₂.Over (Spec (.of K))]
    {j₁ j₁' : Y₁ ⟶ X} {j₂ j₂' : Y₂ ⟶ X}
    (h₁ : j₁ = j₁') (h₂ : j₂ = j₂')
    (hj₁ : j₁ ≫ (X ↘ Spec (.of K)) = Y₁ ↘ Spec (.of K))
    (hj₂ : j₂ ≫ (X ↘ Spec (.of K)) = Y₂ ↘ Spec (.of K))
    (hj₁' : j₁' ≫ (X ↘ Spec (.of K)) = Y₁ ↘ Spec (.of K))
    (hj₂' : j₂' ≫ (X ↘ Spec (.of K)) = Y₂ ↘ Spec (.of K))
    {ι : Type u} (U : ι → X.Opens) (n : ℕ)
    (h : Mono (HomologicalComplex.homologyMap (biprod.lift
      (fullCubeUnitCechPullback j₁' hj₁' U) (fullCubeUnitCechPullback j₂' hj₂' U)) n)) :
    Mono (HomologicalComplex.homologyMap (biprod.lift
      (fullCubeUnitCechPullback j₁ hj₁ U) (fullCubeUnitCechPullback j₂ hj₂ U)) n) := by
  subst j₁'
  subst j₂'
  exact h

variable {k K : Type u} [Field k] [Field K] {X Y Q : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)} {pX : Q ⟶ X} {pY : Q ⟶ Y}
    (H : IsPullback pX pY f g)
    (x : Spec (.of k) ⟶ X) (hx : x ≫ f = 𝟙 _)
    (y : Spec (.of k) ⟶ Y) (hy : y ≫ g = 𝟙 _)
    (a : Spec (.of K) ⟶ Spec (.of k))
    {I J : Type u} (U : I → X.Opens) (V : J → Y.Opens)

local notation "q" => pX ≫ f
local notation "XK" => pullback f a
local notation "YK" => pullback g a
local notation "QK" => pullback (q) a
local notation "pXK" => cubeBaseChangeMap a pX (rfl : pX ≫ f = pX ≫ f)
local notation "pYK" => cubeBaseChangeMap a pY H.w.symm

/-- The base change of each product box is the box of the base changes of its two opens. -/
theorem preimage_cubeBaseChange_box :
    (fun ij ↦ pullback.fst (q) a ⁻¹ᵁ W pX pY U V ij) =
      W (pXK) (pYK) (fun i ↦ pullback.fst f a ⁻¹ᵁ U i)
        (fun j ↦ pullback.fst g a ⁻¹ᵁ V j) := by
  funext ij
  simp only [W, box, Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, cubeBaseChangeMap_fst]

/-- The original chosen open contains the whole new rational point when it contains the old
rational point. -/
theorem range_cubeBaseChangedPoint_subset_preimage
    {i : I} (h : Set.range x ⊆ U i) :
    Set.range (cubeBaseChangedPoint a x hx) ⊆ pullback.fst f a ⁻¹ᵁ U i := by
  rintro z ⟨w, rfl⟩
  change ((cubeBaseChangedPoint a x hx) ≫ pullback.fst f a) w ∈ U i
  rw [cubeBaseChangedPoint_fst]
  exact h ⟨a w, rfl⟩

variable [IsProper f] [IsProper g] [GeometricallyIntegral f] [GeometricallyIntegral g]
    [IsAffineHom a] [Finite I] [Finite J]
    (hUa : ∀ i, IsAffineOpen (U i)) (hVa : ∀ j, IsAffineOpen (V j))
    (hU : (⊤ : X.Opens) = ⨆ i, U i) (hV : (⊤ : Y.Opens) = ⨆ j, V j)
    (i₀ : I) (hi : Set.range x ⊆ U i₀) (j₀ : J) (hj : Set.range y ⊆ V j₀)

local notation "jXK" => cubeBaseChangeMap a (faceX H y hy) (faceX_pr H y hy)
local notation "jYK" => cubeBaseChangeMap a (faceY H x hx) (faceY_pr H x hx)

include H hUa hVa hU hV hi hj in
set_option maxHeartbeats 2200000 in
/-- The native degree-zero and degree-one injectivity tests hold for the fibre of the chosen
product, with the pulled-back box cover and the actual base changes of the face morphisms. -/
theorem mono_homologyMap_baseChangedProductFace_low (B' : I × J → (QK).Opens)
    (hB' : B' = fun ij ↦ pullback.fst (q) a ⁻¹ᵁ W pX pY U V ij) (n : Fin 2) :
    letI : (XK).Over (Spec (.of K)) := ⟨pullback.snd f a⟩
    letI : (YK).Over (Spec (.of K)) := ⟨pullback.snd g a⟩
    letI : (QK).Over (Spec (.of K)) := ⟨pullback.snd (q) a⟩
    Mono (HomologicalComplex.homologyMap (biprod.lift
      (fullCubeUnitCechPullback (R := K) (jXK) (cubeBaseChangeMap_snd a (faceX H y hy) (faceX_pr H y hy)) B')
      (fullCubeUnitCechPullback (R := K) (jYK) (cubeBaseChangeMap_snd a (faceY H x hx) (faceY_pr H x hx)) B'))
      (n : ℕ)) := by
  let : (XK).Over (Spec (.of K)) := ⟨pullback.snd f a⟩
  let : (YK).Over (Spec (.of K)) := ⟨pullback.snd g a⟩
  let : (QK).Over (Spec (.of K)) := ⟨pullback.snd (q) a⟩
  have hPX : IsProper ((XK) ↘ Spec (.of K)) := inferInstanceAs (IsProper (pullback.snd f a))
  have hPY : IsProper ((YK) ↘ Spec (.of K)) := inferInstanceAs (IsProper (pullback.snd g a))
  have hGX : GeometricallyIntegral ((XK) ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd f a))
  have hGY : GeometricallyIntegral ((YK) ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd g a))
  let HX := isPullback_cubeBaseChangedProduct a H
  let x' := cubeBaseChangedPoint a x hx
  let y' := cubeBaseChangedPoint a y hy
  have eX : x' ≫ ((XK) ↘ Spec (.of K)) = 𝟙 _ := cubeBaseChangedPoint_snd a x hx
  have eY : y' ≫ ((YK) ↘ Spec (.of K)) = 𝟙 _ := cubeBaseChangedPoint_snd a y hy
  have hQ : (QK) ↘ Spec (.of K) = (pXK) ≫ ((XK) ↘ Spec (.of K)) :=
    (cubeBaseChangeMap_snd a pX (rfl : pX ≫ f = pX ≫ f)).symm
  let U' := fun i ↦ pullback.fst f a ⁻¹ᵁ U i
  let V' := fun j ↦ pullback.fst g a ⁻¹ᵁ V j
  have hU' : ⊤ = ⨆ i, U' i := by
    rw [show (⨆ i, U' i) = pullback.fst f a ⁻¹ᵁ (⨆ i, U i) from
      ((pullback.fst f a).preimage_iSup U).symm, ← hU, Scheme.Hom.preimage_top]
  have hV' : ⊤ = ⨆ j, V' j := by
    rw [show (⨆ j, V' j) = pullback.fst g a ⁻¹ᵁ (⨆ j, V j) from
      ((pullback.fst g a).preimage_iSup V).symm, ← hV, Scheme.Hom.preimage_top]
  have : IsAffineHom (pullback.fst f a) :=
    MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ inferInstance
  have : IsAffineHom (pullback.fst g a) :=
    MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ inferInstance
  have h := mono_homologyMap_productFaceCechUnit_low HX x' eX y' eY hQ U' V'
    (fun i ↦ (hUa i).preimage _) (fun j ↦ (hVa j).preimage _) hU' hV' i₀
    (range_cubeBaseChangedPoint_subset_preimage x hx a U hi) j₀
    (range_cubeBaseChangedPoint_subset_preimage y hy a V hj) B'
    (hB'.trans (preimage_cubeBaseChange_box H a U V)) n
  have hEqX : jXK = faceX HX y' eY := cubeBaseChangeMap_faceX H a y hy
  have hEqY : jYK = faceY HX x' eX := cubeBaseChangeMap_faceY H a x hx
  exact mono_unitFacePair_of_eq hEqX hEqY _ _ _ _ B' n h

#print axioms preimage_cubeBaseChange_box
#print axioms mono_homologyMap_baseChangedProductFace_low

end
end GonalityDensity
