import DensityWeightedFlagComponents
import DensityProductClopenIntersection
import DensityCommonSliceGeometry

/-!
# Actual product surfaces on a polarized curve flag

The common curve flag gives the surface flag by flat base change. The
clopen partition of the curve induces the clopen partition of the
surface with the first factor unchanged.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.AlgebraicGeometry
open scoped Function

namespace GonalityDensity

universe u

noncomputable section

open Scheme

/-- The product of the first curve with a clopen member of the second factor
is the corresponding clopen open subscheme of the full product. -/
def productClopenComponentIso {C B S : Scheme.{u}} (c : C ⟶ S) (b : B ⟶ S) (U : B.Opens) :
    pullback c (U.ι ≫ b) ≅ (pullback.snd c b ⁻¹ᵁ U).toScheme :=
  (pullbackLeftPullbackSndIso c b U.ι).symm ≪≫ pullbackRestrictIsoRestrict (pullback.snd c b) U

@[reassoc]
theorem productClopenComponentIso_hom_ι {C B S : Scheme.{u}}
    (c : C ⟶ S) (b : B ⟶ S) (U : B.Opens) :
    (productClopenComponentIso c b U).hom ≫ (pullback.snd c b ⁻¹ᵁ U).ι =
      productClopenComponentMap c b U := by
  apply pullback.hom_ext <;>
    simp [productClopenComponentIso, productClopenComponentMap, Category.assoc]

variable {k K : Type u} [Field k] [Field K] {A B C : Scheme.{u}}
  (a : A ⟶ Spec (.of k)) (g : Spec (.of K) ⟶ Spec (.of k))
  (c : C ⟶ Spec (.of K)) (b : B ⟶ Spec (.of K))
  [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
  [SmoothOfRelativeDimension 1 b]
  (i : B ⟶ pullback a g) (hi : i ≫ pullback.snd a g = b)

local notation "X" => (pullback c (pullback.snd a g) : Scheme)
local notation "Y" => (pullback c b : Scheme)
local notation "π" => pullback.snd c (pullback.snd a g)
local notation "r" => pullback.snd c b
local notation "s" => (pullback.fst c (pullback.snd a g) ≫ c)
local notation "j" => productGeometricCurveSection a g b i hi c

set_option backward.isDefEq.respectTransparency false in
/-- The product with a common polarized curve flag gives the actual clopen
surface components used by the weighted witness. -/
def polarizedSurfaceComponents_of_product_curve_flag
    {ι : Type u} (H : LineBundleClass (pullback a g)) (n : ℕ)
    (flag : HasPolarizedCartierFlag H i n) (U : ι → B.Opens)
    (hcover : ⨆ t, U t = ⊤) (hdisj : Pairwise (Disjoint on U))
    (hU : ∀ t, GeometricallyConnected ((U t).ι ≫ b)) :
    letI : (X).Over (Spec (.of K)) := ⟨s⟩
    PolarizedSurfaceComponents K (LineBundleClass.pullback π H) n ι := by
  let : (X).Over (Spec (.of K)) := ⟨s⟩
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : Flat c := inferInstance
  have : Flat π := inferInstanceAs (Flat (pullback.snd c (pullback.snd a g)))
  have hy : SmoothOfRelativeDimension 2 (pullback.fst c b ≫ c) :=
    AlgebraicGeometry.smoothOfRelativeDimension_comp 1 1 (pullback.fst c b) c
  have hdim : topologicalKrullDim Y ≤ 2 :=
    (relativeDimensionLE_iff_of_field (pullback.fst c b ≫ c)).mp inferInstance
  have hs : j ≫ s = pullback.fst c b ≫ c := by
    simp [productGeometricCurveSection]
  refine {
    surface := Y
    inclusion := j
    flag := flag.baseChange π (isPullback_productGeometricCurveSection a g b i hi c).flip
    dim_le := hdim
    smooth := by
      change Smooth (j ≫ s)
      rw [hs]
      exact SmoothOfRelativeDimension.smooth 2 _
    opens := fun t ↦ r ⁻¹ᵁ U t
    cover := (r).iSup_preimage_eq_top hcover
    disjoint := (r).pairwise_disjoint_preimage hdisj
    integral := fun t ↦ ?_ }
  have : GeometricallyConnected ((U t).ι ≫ b) := hU t
  have : SmoothOfRelativeDimension 1 ((U t).ι ≫ b) := inferInstance
  obtain ⟨_, _, _, hInt, _⟩ := product_geometric_curves_geometry c ((U t).ι ≫ b)
  exact IsIntegral.of_isIso (productClopenComponentIso c b (U t)).hom

omit [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c] [SmoothOfRelativeDimension 1 b] in
/-- The product component map followed by the ambient section is the product
section associated with that individual curve component. -/
theorem productClopenComponentMap_comp_geometricCurveSection (U : B.Opens) :
    productClopenComponentMap c b U ≫ j =
      productGeometricCurveSection a g (U.ι ≫ b) (U.ι ≫ i)
        (by rw [Category.assoc, hi]) c := by
  apply pullback.hom_ext <;> simp [productClopenComponentMap, productGeometricCurveSection]

set_option backward.isDefEq.respectTransparency false in
/-- The component bilinear form uses the intersection on the actual product
with the corresponding integral curve, transported by its canonical iso. -/
theorem componentIntersection_product_curve_flag
    {ι : Type u} (H : LineBundleClass (pullback a g)) (n : ℕ)
    (flag : HasPolarizedCartierFlag H i n) (U : ι → B.Opens)
    (hcover : ⨆ t, U t = ⊤) (hdisj : Pairwise (Disjoint on U))
    (hU : ∀ t, GeometricallyConnected ((U t).ι ≫ b))
    (t : ι) (P Q : LineBundleClass (X)) :
    letI : (X).Over (Spec (.of K)) := ⟨s⟩
    let T := polarizedSurfaceComponents_of_product_curve_flag a g c b i hi H n flag U hcover hdisj hU
    let bt := (U t).ι ≫ b
    let Yt := pullback c bt
    letI : Yt.Over (Spec (.of K)) := ⟨pullback.fst c bt ≫ c⟩
    let jt := productGeometricCurveSection a g bt ((U t).ι ≫ i)
      (by rw [Category.assoc, hi]) c
    T.componentIntersection t P Q =
      Chow.classIntersectionNumber K Yt (LineBundleClass.pullback jt P)
        (LineBundleClass.pullback jt Q) := by
  let : (X).Over (Spec (.of K)) := ⟨s⟩
  let : (Y).Over (Spec (.of K)) := ⟨j ≫ s⟩
  let bt := (U t).ι ≫ b
  let Yt := pullback c bt
  let : Yt.Over (Spec (.of K)) := ⟨pullback.fst c bt ≫ c⟩
  let V := r ⁻¹ᵁ U t
  let d := V.ι ≫ j
  let E := productClopenComponentIso c b (U t)
  let jt := productGeometricCurveSection a g bt ((U t).ι ≫ i)
    (by rw [Category.assoc, hi]) c
  have hmap : E.hom ≫ d = jt := by
    rw [← Category.assoc, productClopenComponentIso_hom_ι,
      productClopenComponentMap_comp_geometricCurveSection]
  have hOver : E.hom.IsOver (Spec (.of K)) := ⟨by
    change E.hom ≫ d ≫ s = pullback.fst c bt ≫ c
    rw [← Category.assoc, hmap]
    simp [jt, productGeometricCurveSection]⟩
  have hEuler (L : LineBundleClass V.toScheme) :
      LineBundleClass.eulerCharBelow K (LineBundleClass.pullback E.hom L) 3 =
        LineBundleClass.eulerCharBelow K L 3 := by
    obtain ⟨F, rfl⟩ := LineBundleClass.mk_surjective L
    simp only [LineBundleClass.pullback_mk, LineBundleClass.eulerCharBelow_mk,
      InvertibleSheaf.pullback_obj_obj]
    exact E.hom.eulerCharBelow_pullback_of_isIso K F.obj 3
  change Chow.classIntersectionNumber K V.toScheme (LineBundleClass.pullback d P)
    (LineBundleClass.pullback d Q) =
      Chow.classIntersectionNumber K Yt (LineBundleClass.pullback jt P) (LineBundleClass.pullback jt Q)
  have hEuler' (L : LineBundleClass (X)) :
      LineBundleClass.eulerCharBelow K (LineBundleClass.pullback jt L) 3 =
        LineBundleClass.eulerCharBelow K (LineBundleClass.pullback d L) 3 := by
    rw [← hmap, ← LineBundleClass.pullback_comp]
    exact hEuler _
  have hOne := hEuler 1
  simp only [LineBundleClass.pullback_one] at hOne
  simp only [Chow.classIntersectionNumber_eq, ← LineBundleClass.pullback_inv,
    ← LineBundleClass.pullback_mul, hEuler', hOne]

#print axioms productClopenComponentIso_hom_ι
#print axioms polarizedSurfaceComponents_of_product_curve_flag
#print axioms componentIntersection_product_curve_flag

end
end GonalityDensity
