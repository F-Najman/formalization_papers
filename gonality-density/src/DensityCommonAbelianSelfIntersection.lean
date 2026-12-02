import DensityCommonProductSurfaces
import DensityHorizontalSelfIntersection
import DensitySliceProjective

/-!
# Self-intersection on the same common abelian product slice

The translation argument supplies nonnegative self-intersection on each
surface in the selected product flag, with the actual abelian base change.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory
open scoped Function

namespace GonalityDensity

universe u

noncomputable section

open Scheme Scheme.IdealSheafData

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
  (A : AbelianVariety k) {C B : Scheme.{u}} [C.Over (Spec (.of K))]
  [C.IsProjectiveOver K] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [GeometricallyConnected (C ↘ Spec (.of K))]
  (b : B ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 b]

local notation "c" => (C ↘ Spec (CommRingCat.of K))
local notation "g" => Spec.algebraMap k K
local notation "a" => A.toOver.hom
local notation "G" => (pullback a g : Scheme)
local notation "d" => pullback.snd a g
local notation "X" => (pullback c d : Scheme)
local notation "p" => pullback.fst c d
local notation "q" => pullback.snd c d

local instance selfParameterOver : (G).Over (Spec (.of K)) := ⟨d⟩
local instance selfAmbientOver : (X).Over (Spec (.of K)) := ⟨p ≫ c⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual relative finite horizontal divisor has nonnegative
self-intersection on every component used by the weighted witness. -/
theorem componentIntersection_self_nonneg_of_abelian_horizontal
    [(pullback A.toOver.hom (Spec.algebraMap k K) : Scheme).IsProjectiveOver K]
    (i : B ⟶ G) (hi : i ≫ d = b)
    {H : LineBundleClass G} {n : ℕ} (F : PolarizedCartierFlag H B i n)
    {L : Type u} (U : L → B.Opens) (hCover : ⨆ t, U t = ⊤) (hDisjoint : Pairwise (Disjoint on U))
    (hConn : ∀ t, GeometricallyConnected ((U t).ι ≫ b))
    {I : (X).IdealSheafData} (hI : I.IsRelativeEffectiveCartier q)
    [IsFinite (I.subschemeι ≫ q)] [Surjective (I.subschemeι ≫ q)]
    (hHorizontal : ∀ z ∈ genericPoints I.subscheme, Dense ((I.subschemeι ≫ p) '' closure {z}))
    (t : L) :
    let Z := (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
    let T := polarizedSurfaceComponents_of_product_curve_flag a g c b i hi H n
      F.hasPolarizedCartierFlag U hCover hDisjoint hConn
    0 ≤ T.componentIntersection t Z Z := by
  let Z := (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
  let Bt := (U t).toScheme
  let bt := (U t).ι ≫ b
  let it := (U t).ι ≫ i
  have hit : it ≫ d = bt := by simp only [it, bt, Category.assoc, hi]
  let jt := productGeometricCurveSection a g bt it hit c
  let rt := pullback.snd c bt
  let Yt := (pullback c bt : Scheme)
  let C₀ := Over.mk c
  let A₀ := A.baseChange K
  let : B.Over (Spec (.of K)) := ⟨b⟩
  let : Bt.Over (Spec (.of K)) := ⟨bt⟩
  let : Yt.Over (Spec (.of K)) := ⟨pullback.fst c bt ≫ c⟩
  have : i.IsOver (Spec (.of K)) := ⟨hi⟩
  have : IsClosedImmersion i := F.isClosedImmersion
  have : B.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K i
  have : IsClosedImmersion (U t).ι :=
    isClosedImmersion_ι_of_pairwiseDisjoint_iSup_eq_top U hCover hDisjoint t
  have : (U t).ι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : Bt.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K (U t).ι
  have : Yt.IsProjectiveOver K := isProjectiveOver_product (R := K) («X» := C) («Y» := Bt)
  have hBt : SmoothOfRelativeDimension 1 bt :=
    inferInstanceAs (SmoothOfRelativeDimension 1 ((U t).ι ≫ b))
  have : GeometricallyConnected bt := hConn t
  have hBS : Smooth bt := SmoothOfRelativeDimension.smooth 1 bt
  have : GeometricallyIntegral bt := inferInstance
  have : IsIntegral Bt := GeometricallyIntegral.isIntegral_of_subsingleton bt
  obtain ⟨hYs, _, _, hYInt, hYDim⟩ := product_geometric_curves_geometry c bt
  have : IsIntegral Yt := hYInt
  have : SmoothOfRelativeDimension 2 (Yt ↘ Spec (.of K)) := hYs
  have : Smooth (Yt ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 2 _
  have : IsRegular Yt := IsRegular.of_smooth (Yt ↘ Spec (.of K))
  have : Yt.IsCohenMacaulay := inferInstance
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : GeometricallyIntegral c := inferInstance
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  have : C.IsCurveOver K := Scheme.IsCurveOver.of_smooth K C
  have : Nontrivial C := Scheme.IsCurveOver.nontrivial K C
  have hPB : IsPullback jt rt q it := isPullback_productGeometricCurveSection a g bt it hit c
  have hj : jt ≫ (C₀ ⊗ A₀.toOver).hom = Yt ↘ Spec (.of K) := by
    rw [Over.tensorObj_hom]
    change jt ≫ p ≫ c = pullback.fst c bt ≫ c
    simp [jt, productGeometricCurveSection]
  have hBd := (topologicalKrullDim_eq_of_smoothOfRelativeDimension bt (n := 1)).le
  have hProjA : @Scheme.IsProjectiveOver K _ A₀.toOver.left ⟨A₀.toOver.hom⟩ :=
    inferInstanceAs ((G).IsProjectiveOver K)
  have : IsSeparated C₀.hom := inferInstanceAs (IsSeparated (C ↘ Spec (.of K)))
  have : Nontrivial C₀.left := inferInstanceAs (Nontrivial C)
  have : IsFinite (I.subschemeι ≫ pullback.snd C₀.hom A₀.toOver.hom) :=
    inferInstanceAs (IsFinite (I.subschemeι ≫ q))
  have : Surjective (I.subschemeι ≫ pullback.snd C₀.hom A₀.toOver.hom) :=
    inferInstanceAs (Surjective (I.subschemeι ≫ q))
  have h := classIntersectionNumber_self_nonneg_of_horizontal_on_section (C := C₀) A₀
    jt hj hProjA hPB hYDim.le hBd hI hHorizontal
  dsimp only
  rw [componentIntersection_product_curve_flag]
  exact h

#print axioms componentIntersection_self_nonneg_of_abelian_horizontal

end
end GonalityDensity
