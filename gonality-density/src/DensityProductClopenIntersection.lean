import DensityClopenIntersection
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Cartier intersection summed over actual product components
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.AlgebraicGeometry
open scoped Function

namespace GonalityDensity

universe u

noncomputable section

open Scheme

set_option backward.isDefEq.respectTransparency false in
/-- A scheme isomorphism over the field preserves Cartier intersection numbers. -/
theorem classIntersectionNumber_pullback_of_iso
    {K : Type u} [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))]
    [Y.Over (Spec (.of K))] (e : X ⟶ Y) [IsIso e] [e.IsOver (Spec (.of K))]
    (P Q : LineBundleClass Y) :
    Chow.classIntersectionNumber K X (LineBundleClass.pullback e P)
      (LineBundleClass.pullback e Q) = Chow.classIntersectionNumber K Y P Q := by
  have h (D : LineBundleClass Y) : LineBundleClass.eulerCharBelow K (LineBundleClass.pullback e D) 3 =
      LineBundleClass.eulerCharBelow K D 3 := by
    obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective D
    simp only [LineBundleClass.pullback_mk, LineBundleClass.eulerCharBelow_mk,
      InvertibleSheaf.pullback_obj_obj]
    exact e.eulerCharBelow_pullback_of_isIso K L.obj 3
  simp only [Chow.classIntersectionNumber_eq, ← LineBundleClass.pullback_one e,
    ← LineBundleClass.pullback_inv, ← LineBundleClass.pullback_mul, h]

/-- The inclusion of the product with an open subscheme of the second factor. -/
def productClopenComponentMap {C B S : Scheme.{u}} (c : C ⟶ S) (b : B ⟶ S) (U : B.Opens) :
    pullback c (U.ι ≫ b) ⟶ pullback c b :=
  pullback.map c (U.ι ≫ b) c b (𝟙 _) U.ι (𝟙 _) (by simp) (by simp)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Cartier pairing on a product with a finitely partitioned second
factor is the sum on the actual products with the clopen pieces. -/
theorem classIntersectionNumber_eq_sum_product_clopen_components
    {K : Type u} [Field K] {C B : Scheme.{u}}
    (c : C ⟶ Spec (.of K)) (b : B ⟶ Spec (.of K))
    (hproj : letI : (pullback c b).Over (Spec (.of K)) := ⟨pullback.fst c b ≫ c⟩
      (pullback c b).IsProjectiveOver K)
    {J : Type u} [Fintype J] (U : J → B.Opens) (hcover : ⨆ j, U j = ⊤)
    (hdisj : Pairwise (Disjoint on U)) (P Q : LineBundleClass (pullback c b)) :
    letI : (pullback c b).Over (Spec (.of K)) := ⟨pullback.fst c b ≫ c⟩
    Chow.classIntersectionNumber K (pullback c b) P Q = ∑ j : J,
      let b' := (U j).ι ≫ b
      letI : (pullback c b').Over (Spec (.of K)) := ⟨pullback.fst c b' ≫ c⟩
      let m := productClopenComponentMap c b (U j)
      Chow.classIntersectionNumber K (pullback c b') (LineBundleClass.pullback m P)
        (LineBundleClass.pullback m Q) := by
  let X := pullback c b
  let : X.Over (Spec (.of K)) := ⟨pullback.fst c b ≫ c⟩
  let : X.IsProjectiveOver K := hproj
  let p := pullback.snd c b
  let V (j : J) := p ⁻¹ᵁ U j
  have hcov : ⨆ j, V j = ⊤ := p.iSup_preimage_eq_top hcover
  have hdis : Pairwise (Disjoint on V) := p.pairwise_disjoint_preimage hdisj
  refine (classIntersectionNumber_eq_sum_clopen V hcov hdis P Q).trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  let b' := (U j).ι ≫ b
  let X' := pullback c b'
  let : X'.Over (Spec (.of K)) := ⟨pullback.fst c b' ≫ c⟩
  let m := productClopenComponentMap c b (U j)
  let e : X' ≅ (V j).toScheme :=
    (pullbackLeftPullbackSndIso c b (U j).ι).symm ≪≫ pullbackRestrictIsoRestrict p (U j)
  have he : e.hom ≫ (V j).ι = m := by
    apply pullback.hom_ext <;>
      simp [e, V, p, m, productClopenComponentMap, Category.assoc]
  have hOver : e.hom.IsOver (Spec (.of K)) := ⟨by
    change (e.hom ≫ (V j).ι) ≫ pullback.fst c b ≫ c = pullback.fst c b' ≫ c
    rw [he]
    simp [m, b', productClopenComponentMap]⟩
  have h := classIntersectionNumber_pullback_of_iso (K := K) e.hom
    (LineBundleClass.pullback (V j).ι P) (LineBundleClass.pullback (V j).ι Q)
  simpa only [LineBundleClass.pullback_comp, he] using h.symm

end

end GonalityDensity

#print axioms GonalityDensity.classIntersectionNumber_eq_sum_product_clopen_components
