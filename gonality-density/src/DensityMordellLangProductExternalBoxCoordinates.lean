import DensityMordellLangFiniteExternalSectionSpan
import DensityMordellLangAffineProductFieldTensor

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Cube
open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace GonalityDensity
universe u
noncomputable section

variable {k : Type u} [Field k]
local notation "B" => Spec (CommRingCat.of k)

private abbrev boxTailProjection {n : ℕ} (X : Fin (n + 1) → Over B) :
    (∏ᶜ X) ⟶ ∏ᶜ (fun i : Fin n => X i.succ) :=
  Pi.lift fun i => Pi.π X i.succ

/-- External product of local sections on the actual finite factor box. -/
def productExternalBoxSection :
    (n : ℕ) → (X : Fin n → Over B) → (L : ∀ i, InvertibleSheaf (X i).left) →
    (U : ∀ i, (X i).left.Opens) → (∀ i, Γ((L i).obj,U i)) →
      Γ((productExternalLine n X L).obj, finProductAffineBox n X U)
  | 0, X, _, _, _ => (InvertibleSheaf.trivialObjIsoUnit (∏ᶜ X).left).inv.app ⊤
    (1 : Γ((∏ᶜ X).left, (⊤ : (∏ᶜ X).left.Opens)))
  | n + 1, X, L, U, s =>
    let p := (Pi.π X 0).left
    let q := (boxTailProjection X).left
    let W := finProductAffineBox (n + 1) X U
    let V := finProductAffineBox n (fun i => X i.succ) (fun i => U i.succ)
    let R := productExternalLine n (fun i => X i.succ) (fun i => L i.succ)
    let M := (InvertibleSheaf.pullback p).obj (L 0)
    let T := (InvertibleSheaf.pullback q).obj R
    let u : Γ(M.obj,W) := p.pullbackSectionsLE (L 0).obj (U 0) W (box_le_fst _ _ _ _) (s 0)
    let v : Γ(T.obj,W) := q.pullbackSectionsLE R.obj V W (box_le_snd _ _ _ _)
      (productExternalBoxSection n (fun i => X i.succ) (fun i => L i.succ) (fun i => U i.succ)
        (fun i => s i.succ))
    (InvertibleSheaf.tensorProductObjIso M T).inv.app W (M.obj.tmulRight v u)

set_option backward.isDefEq.respectTransparency false in
private theorem restrict_globalPullback_eq_local_smul {X Y : Scheme.{u}}
    (p : Y ⟶ X) (M : X.Modules) {U : X.Opens} {W : Y.Opens} (hW : W ≤ p ⁻¹ᵁ U)
    (s : Γ(M, ⊤)) (b : Γ(M,U)) (r : Γ(X,U))
    (h : M.presheaf.map U.leTop.op s = r • b) :
    ((Scheme.Modules.pullback p).obj M).presheaf.map W.leTop.op (p.pullbackSections M ⊤ s) =
      p.appLE U W hW r • p.pullbackSectionsLE M U W hW b := by
  let hTop : (⊤ : Y.Opens) ≤ p ⁻¹ᵁ (⊤ : X.Opens) := by simp
  rw [← Scheme.Hom.pullbackSectionsLE_top, p.presheaf_map_pullbackSectionsLE M ⊤ ⊤ hTop W.leTop,
    ← p.pullbackSectionsLE_map M ⊤ W (W.leTop.le.trans hTop) U.leTop hW, h, map_smulₛₗ]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The factorwise coordinates of an actual external global section
multiply in the coordinate ring of the factor box. -/
theorem restrict_productExternalSection_eq_boxCoordinates
    (n : ℕ) (X : Fin n → Over B) (L : ∀ i, InvertibleSheaf (X i).left)
    (U : ∀ i, (X i).left.Opens) (s : ∀ i, Γ((L i).obj, ⊤)) (b : ∀ i, Γ((L i).obj,U i))
    (r : ∀ i, Γ((X i).left,U i))
    (hr : ∀ i, (L i).obj.presheaf.map (U i).leTop.op (s i) = r i • b i) :
    let W := finProductAffineBox n X U
    (productExternalLine n X L).obj.presheaf.map W.leTop.op (productExternalSection n X L s) =
      (∏ i, (Pi.π X i).left.appLE (U i) W (finProductAffineBox_le X U i) (r i)) •
        productExternalBoxSection n X L U b := by
  induction n with
  | zero => simp [finProductAffineBox, productExternalSection, productExternalBoxSection]
  | succ n ih =>
    let p := (Pi.π X 0).left
    let q := (boxTailProjection X).left
    let W := finProductAffineBox (n + 1) X U
    let V := finProductAffineBox n (fun i => X i.succ) (fun i => U i.succ)
    let R := productExternalLine n (fun i => X i.succ) (fun i => L i.succ)
    let M := (InvertibleSheaf.pullback p).obj (L 0)
    let T := (InvertibleSheaf.pullback q).obj R
    let e := (InvertibleSheaf.tensorProductObjIso M T).inv
    let d := productExternalSection n (fun i => X i.succ) (fun i => L i.succ) (fun i => s i.succ)
    let c := productExternalBoxSection n (fun i => X i.succ) (fun i => L i.succ) (fun i => U i.succ)
      (fun i => b i.succ)
    let t : Γ((∏ᶜ fun i : Fin n => X i.succ).left,V) :=
      ∏ i : Fin n, (Pi.π (fun i : Fin n => X i.succ) i).left.appLE (U i.succ) V
        (finProductAffineBox_le (fun i : Fin n => X i.succ) (fun i => U i.succ) i) (r i.succ)
    have hTail : R.obj.presheaf.map V.leTop.op d = t • c := ih _ _ _ _ _ _ (fun i => hr i.succ)
    let x : Γ(M.obj, (⊤ : (∏ᶜ X).left.Opens)) := p.pullbackSections (L 0).obj ⊤ (s 0)
    let y : Γ(T.obj, (⊤ : (∏ᶜ X).left.Opens)) := q.pullbackSections R.obj ⊤ d
    let x' : Γ(M.obj,W) := p.pullbackSectionsLE (L 0).obj (U 0) W (box_le_fst _ _ _ _) (b 0)
    let y' : Γ(T.obj,W) := q.pullbackSectionsLE R.obj V W (box_le_snd _ _ _ _) c
    let a : Γ((∏ᶜ X).left,W) := p.appLE (U 0) W (box_le_fst _ _ _ _) (r 0)
    let a' : Γ((∏ᶜ X).left,W) := q.appLE V W (box_le_snd _ _ _ _) t
    have hx : M.obj.presheaf.map W.leTop.op x = a • x' :=
      restrict_globalPullback_eq_local_smul p (L 0).obj (box_le_fst _ _ _ _) (s 0) (b 0) (r 0) (hr 0)
    have hy : T.obj.presheaf.map W.leTop.op y = a' • y' :=
      restrict_globalPullback_eq_local_smul q R.obj (box_le_snd _ _ _ _) d c t hTail
    have hxy := e.mapPresheaf.naturality_apply W.leTop.op (M.obj.tmulRight y x)
    change e.app W ((M.obj ⊗ T.obj).presheaf.map W.leTop.op (M.obj.tmulRight y x)) =
      (M.tensorProduct T).obj.presheaf.map W.leTop.op (e.app ⊤ (M.obj.tmulRight y x)) at hxy
    change (M.tensorProduct T).obj.presheaf.map W.leTop.op (e.app ⊤ (M.obj.tmulRight y x)) = _
    rw [← hxy, map_tmulRight, hx, hy, tmulRight_smul, LinearMap.map_smul, smul_smul, Hom.app_smul]
    change (a' * a) • e.app W (M.obj.tmulRight y' x') = _ • e.app W (M.obj.tmulRight y' x')
    congr 1
    rw [Fin.prod_univ_succ, mul_comm, show a' = _ from map_prod (q.appLE V W (box_le_snd _ _ _ _)).hom _ _]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    let f := (Pi.π (fun i : Fin n => X i.succ) i).left
    have he : q ≫ f = (Pi.π X i.succ).left := by
      rw [← Over.comp_left, Pi.lift_comp_π]
    change q.appLE V W _ (f.appLE (U i.succ) V _ (r i.succ)) = _
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.comp_appLE]
    have hCongr (f g : (∏ᶜ X).left ⟶ (X i.succ).left) (hfg : f = g)
        (hf : W ≤ f ⁻¹ᵁ U i.succ) (hg : W ≤ g ⁻¹ᵁ U i.succ) :
        f.appLE (U i.succ) W hf (r i.succ) = g.appLE (U i.succ) W hg (r i.succ) := by
      subst g
      rfl
    exact hCongr _ _ he _ _


set_option backward.isDefEq.respectTransparency false in
/-- The product of local bases is a basis on the full product box. -/
theorem productExternalBoxSection_generates
    (n : ℕ) (X : Fin n → Over B) (L : ∀ i, InvertibleSheaf (X i).left)
    (U : ∀ i, (X i).left.Opens) (b : ∀ i, Γ((L i).obj,U i))
    (h : ∀ i, U i ≤ (L i).obj.nonvanishingLocus (b i)) :
    finProductAffineBox n X U ≤ (productExternalLine n X L).obj.nonvanishingLocus
      (productExternalBoxSection n X L U b) := by
  induction n with
  | zero =>
    let W := (∏ᶜ X).left
    let T := InvertibleSheaf.trivial W
    have := T.property
    let e := (InvertibleSheaf.trivialObjIsoUnit W).symm
    let a : Γ((𝟙_ W.Modules), (⊤ : W.Opens)) := (1 : Γ(W, (⊤ : W.Opens)))
    change (⊤ : W.Opens) ≤ T.obj.nonvanishingLocus (e.hom.app ⊤ a)
    rw [nonvanishingLocus_hom_app e]
    have ha : nonvanishingLocus (𝟙_ W.Modules) a = ⊤ :=
      (nonvanishingLocus_unit (1 : Γ(W, (⊤ : W.Opens)))).trans W.basicOpen_one
    rw [ha]
  | succ n ih =>
    let p := (Pi.π X 0).left
    let q := (boxTailProjection X).left
    let W := finProductAffineBox (n + 1) X U
    let V := finProductAffineBox n (fun i => X i.succ) (fun i => U i.succ)
    let R := productExternalLine n (fun i => X i.succ) (fun i => L i.succ)
    let M := (InvertibleSheaf.pullback p).obj (L 0)
    let T := (InvertibleSheaf.pullback q).obj R
    let e := (InvertibleSheaf.tensorProductObjIso M T).symm
    have := M.property
    have := T.property
    have := (M.tensorProduct T).property
    let d := productExternalBoxSection n (fun i => X i.succ) (fun i => L i.succ) (fun i => U i.succ)
      (fun i => b i.succ)
    have hTail : V ≤ R.obj.nonvanishingLocus d := ih _ _ _ _ (fun i => h i.succ)
    let x : Γ(M.obj,W) := p.pullbackSectionsLE (L 0).obj (U 0) W (box_le_fst _ _ _ _) (b 0)
    let y : Γ(T.obj,W) := q.pullbackSectionsLE R.obj V W (box_le_snd _ _ _ _) d
    change W ≤ (M.tensorProduct T).obj.nonvanishingLocus (e.hom.app W (M.obj.tmulRight y x))
    rw [nonvanishingLocus_hom_app e, nonvanishingLocus_tmulRight]
    apply le_inf
    · change W ≤ ((Scheme.Modules.pullback p).obj (L 0).obj).nonvanishingLocus
        (p.pullbackSectionsLE (L 0).obj (U 0) W _ (b 0))
      rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE]
      exact le_inf le_rfl ((box_le_fst _ _ _ _).trans (Set.preimage_mono (h 0)))
    · change W ≤ ((Scheme.Modules.pullback q).obj R.obj).nonvanishingLocus
        (q.pullbackSectionsLE R.obj V W _ d)
      rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE]
      exact le_inf le_rfl ((box_le_snd _ _ _ _).trans (Set.preimage_mono hTail))

end
end GonalityDensity

#print axioms GonalityDensity.restrict_productExternalSection_eq_boxCoordinates
#print axioms GonalityDensity.productExternalBoxSection_generates
