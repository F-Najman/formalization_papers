import DensityMordellLangExternalTensorSections
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
import DensityMordellLangIntegralProducts
import DensityMordellLangExternalAmpleFinite
import DensitySliceProjective
import DensityMordellLangAmpleProjectivePower

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct BigOperators

namespace GonalityDensity
universe u v
noncomputable section

variable {k : Type u} [Field k]
local notation "B" => Spec (CommRingCat.of k)

private abbrev tailProjection {n : ℕ} (X : Fin (n + 1) → Over B) :
    (∏ᶜ X) ⟶ ∏ᶜ (fun i : Fin n => X i.succ) :=
  Pi.lift fun i => Pi.π X i.succ

/-- External tensor line, formed by successively taking scheme-theoretic
products over the ground field. -/
def productExternalLine :
    (n : ℕ) → (X : Fin n → Over B) → (∀ i, InvertibleSheaf (X i).left) →
      InvertibleSheaf (∏ᶜ X).left
  | 0, X, _ => InvertibleSheaf.trivial (∏ᶜ X).left
  | n + 1, X, L =>
    ((InvertibleSheaf.pullback (Pi.π X 0).left).obj (L 0)).tensorProduct
      ((InvertibleSheaf.pullback (tailProjection X).left).obj
        (productExternalLine n (fun i => X i.succ) (fun i => L i.succ)))

/-- The actual ordered product of sections on the scheme-theoretic factors. -/
def productExternalSection :
    (n : ℕ) → (X : Fin n → Over B) → (L : ∀ i, InvertibleSheaf (X i).left) →
      (∀ i, Γ((L i).obj, ⊤)) → Γ((productExternalLine n X L).obj, ⊤)
  | 0, X, _, _ => (InvertibleSheaf.trivialObjIsoUnit (∏ᶜ X).left).inv.app ⊤
    (1 : Γ((∏ᶜ X).left, (⊤ : (∏ᶜ X).left.Opens)))
  | n + 1, X, L, s =>
    let p := (Pi.π X 0).left
    let q := (tailProjection X).left
    let R := productExternalLine n (fun i => X i.succ) (fun i => L i.succ)
    let M := (InvertibleSheaf.pullback p).obj (L 0)
    let T := (InvertibleSheaf.pullback q).obj R
    (InvertibleSheaf.tensorProductObjIso M T).inv.app ⊤
      (M.obj.tmulRight (q.pullbackSections R.obj ⊤
        (productExternalSection n (fun i => X i.succ) (fun i => L i.succ) fun i => s i.succ))
        (p.pullbackSections (L 0).obj ⊤ (s 0)))

set_option backward.isDefEq.respectTransparency false in
theorem mk_productExternalLine (n : ℕ) (X : Fin n → Over B) (L : ∀ i, InvertibleSheaf (X i).left) :
    LineBundleClass.mk (productExternalLine n X L) =
      ∏ i, LineBundleClass.pullback (Pi.π X i).left (LineBundleClass.mk (L i)) := by
  induction n with
  | zero => simp [productExternalLine]
  | succ n ih =>
    rw [productExternalLine, LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_mk, ih, Fin.prod_univ_succ]
    congr 1
    change (LineBundleClass.pullbackHom (tailProjection X).left) _ = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp, ← Over.comp_left,
      Pi.lift_comp_π]

set_option backward.isDefEq.respectTransparency false in
/-- The actual scheme-theoretic product of finitely many projective
factors is projective over the ground field. -/
theorem isProjectiveOver_finProduct (n : ℕ) (X : Fin n → Over B)
    (hX : ∀ i, letI : (X i).left.Over B := ⟨(X i).hom⟩; (X i).left.IsProjectiveOver k) :
    letI : (∏ᶜ X).left.Over B := ⟨(∏ᶜ X).hom⟩
    (∏ᶜ X).left.IsProjectiveOver k := by
  induction n with
  | zero =>
    let W := ∏ᶜ X
    let : W.left.Over B := ⟨W.hom⟩
    have hT : IsTerminal W := (isLimitEquivIsTerminalOfIsEmpty (Over B) _) (productIsProduct X)
    let e := (Over.forget B).mapIso (hT.uniqueUpToIso Over.mkIdTerminal)
    have he : e.hom = W.hom := by
      change ((hT.uniqueUpToIso Over.mkIdTerminal).hom).left = _
      simpa using Over.w (hT.uniqueUpToIso Over.mkIdTerminal).hom
    have : IsIso W.hom := he ▸ inferInstanceAs (IsIso e.hom)
    have : IsAffine W.left := IsAffine.of_isIso W.hom
    have : IsProper (W.left ↘ B) := inferInstanceAs (IsProper W.hom)
    obtain ⟨_, _, _, f, hClosed, hOver, _⟩ := exists_ample_projectivePower_over (k := k)
      (X := W.left) LineBundleClass.isAmple_one
    exact Scheme.IsProjectiveOver.of_isClosedImmersion k f
  | succ n ih =>
    let A := X 0
    let Y : Fin n → Over B := fun i => X i.succ
    let C := ∏ᶜ Y
    let W := ∏ᶜ X
    let : A.left.Over B := ⟨A.hom⟩
    let : C.left.Over B := ⟨C.hom⟩
    let : W.left.Over B := ⟨W.hom⟩
    have : A.left.IsProjectiveOver k := hX 0
    have : C.left.IsProjectiveOver k := ih Y (fun i => hX i.succ)
    let : (pullback A.hom C.hom).Over B := ⟨pullback.fst A.hom C.hom ≫ A.hom⟩
    have : (pullback A.hom C.hom).IsProjectiveOver k := isProjectiveOver_product
    have h : IsPullback (Pi.π X 0).left (tailProjection X).left A.hom C.hom :=
      Over.isPullback_of_binaryFan_isLimit _ (isLimit_consProduct X)
    let e := h.isoPullback.hom
    have : e.IsOver B := ⟨by
      change e ≫ pullback.fst A.hom C.hom ≫ A.hom = W.hom
      rw [← Category.assoc, h.isoPullback_hom_fst]
      exact Over.w (Pi.π X 0)⟩
    exact Scheme.IsProjectiveOver.of_isClosedImmersion k e


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Sections on a finite product of geometrically integral projective factors
are spanned by the actual external products from any factorwise spanning families. -/
theorem span_productExternalSection (n : ℕ) (X : Fin n → Over B)
    (hX : ∀ i, letI : (X i).left.Over B := ⟨(X i).hom⟩; (X i).left.IsProjectiveOver k)
    (hG : ∀ i, GeometricallyIntegral (X i).hom)
    (L : ∀ i, InvertibleSheaf (X i).left) {I : Fin n → Type v}
    (p : ∀ i, I i → Γ((L i).obj, ⊤))
    (hS : ∀ i, letI : (X i).left.Over B := ⟨(X i).hom⟩;
      Submodule.span k (Set.range (p i)) = ⊤) :
    letI : (∏ᶜ X).left.Over B := ⟨(∏ᶜ X).hom⟩
    Submodule.span k (Set.range (fun a : ∀ i, I i =>
      productExternalSection n X L (fun i => p i (a i)))) = ⊤ := by
  induction n with
  | zero =>
    let W := ∏ᶜ X
    let : W.left.Over B := ⟨W.hom⟩
    have : W.left.IsProjectiveOver k := isProjectiveOver_finProduct 0 X hX
    have : GeometricallyIntegral (W.left ↘ B) :=
      geometricallyIntegral_finite_product_of_field X hG (fun i => Fin.elim0 i)
    have : IsIntegral W.left := GeometricallyIntegral.isIntegral_of_subsingleton (W.left ↘ B)
    let e := (InvertibleSheaf.trivialObjIsoUnit W.left).symm
    let z : Γ((InvertibleSheaf.trivial W.left).obj, ⊤) :=
      e.hom.app ⊤ (1 : Γ(W.left, (⊤ : W.left.Opens)))
    have hz : z ≠ 0 := by
      intro h
      have hinj := (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).injective
      have hh : e.hom.app ⊤ (1 : Γ(W.left, (⊤ : W.left.Opens))) = e.hom.app ⊤ 0 :=
        h.trans (map_zero _).symm
      have hOne : (1 : Γ(W.left, (⊤ : W.left.Opens))) ≠ 0 := one_ne_zero
      exact hOne (hinj hh)
    have hdim := finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral k (X := W.left)
    let i := cohomologyZeroBaseLinearEquiv k W.left (InvertibleSheaf.trivial W.left).obj
    have : Module.Finite k Γ((InvertibleSheaf.trivial W.left).obj, ⊤) := Module.Finite.equiv i
    have hdim' := i.finrank_eq.symm.trans hdim
    have hs : Submodule.span k {z} = ⊤ := Submodule.eq_top_of_finrank_eq
      ((finrank_span_singleton hz).trans hdim'.symm)
    apply top_unique
    rw [← hs]
    apply Submodule.span_mono
    intro w hw
    obtain rfl : w = z := hw
    exact ⟨fun i => Fin.elim0 i, rfl⟩
  | succ n ih =>
    let H := X 0
    let Y : Fin n → Over B := fun i => X i.succ
    let C := ∏ᶜ Y
    let W := ∏ᶜ X
    let : H.left.Over B := ⟨H.hom⟩
    let : C.left.Over B := ⟨C.hom⟩
    let : W.left.Over B := ⟨W.hom⟩
    have : H.left.IsProjectiveOver k := hX 0
    have : C.left.IsProjectiveOver k := isProjectiveOver_finProduct n Y (fun i => hX i.succ)
    have : W.left.IsProjectiveOver k := isProjectiveOver_finProduct (n + 1) X hX
    have hGP : GeometricallyIntegral (H.left ↘ B) := hG 0
    have hGC : GeometricallyIntegral (C.left ↘ B) :=
      geometricallyIntegral_finite_product_of_field Y (fun i => hG i.succ) (fun i => by
        let : (Y i).left.Over B := ⟨(Y i).hom⟩
        have : (Y i).left.IsProjectiveOver k := hX i.succ
        exact inferInstanceAs (LocallyOfFinitePresentation ((Y i).left ↘ B)))
    have : IsIntegral H.left := GeometricallyIntegral.isIntegral_of_subsingleton (H.left ↘ B)
    have : IsIntegral C.left := GeometricallyIntegral.isIntegral_of_subsingleton (C.left ↘ B)
    let R := productExternalLine n Y (fun i => L i.succ)
    let a (j : ∀ i : Fin n, I i.succ) : Γ(R.obj, ⊤) :=
      productExternalSection n Y (fun i => L i.succ) (fun i => p i.succ (j i))
    have ha : Submodule.span k (Set.range a) = ⊤ :=
      ih Y (fun i => hX i.succ) (fun i => hG i.succ) (fun i => L i.succ)
        (fun i => p i.succ) (fun i => hS i.succ)
    let p₀ := (Pi.π X 0).left
    let q := (tailProjection X).left
    have : p₀.IsOver B := ⟨Over.w (Pi.π X 0)⟩
    have : q.IsOver B := ⟨Over.w (tailProjection X)⟩
    have hPB : IsPullback p₀ q (H.left ↘ B) (C.left ↘ B) :=
      Over.isPullback_of_binaryFan_isLimit _ (isLimit_consProduct X)
    let T := externalTensorSectionLinear (k := k) p₀ q (L 0).obj R.obj
    let A := (InvertibleSheaf.pullback p₀).obj (L 0)
    let D := (InvertibleSheaf.pullback q).obj R
    let e := InvertibleSheaf.tensorProductObjIso A D
    let S : Γ(A.obj ⊗ D.obj, ⊤) →ₗ[k] Γ((productExternalLine (n + 1) X L).obj, ⊤) :=
      { toFun := e.inv.app ⊤
        map_add' x y := by change e.inv.app ⊤ (x + y) = _; rw [map_add]
        map_smul' c z := by
          change e.inv.app ⊤ (c • z) = c • e.inv.app ⊤ z
          rw [base_smul_globalSections, base_smul_globalSections, Hom.app_smul] }
    have hSpan := span_externalTensorSections_of_spanning p₀ q hPB (L 0) R (p 0) a (hS 0) ha
    change Submodule.span k (Set.range (fun ij : I 0 × (∀ i : Fin n, I i.succ) =>
      T (p 0 ij.1 ⊗ₜ[k] a ij.2))) = ⊤ at hSpan
    have hSurj : Function.Surjective S := (ConcreteCategory.bijective_of_isIso (e.inv.app ⊤)).surjective
    have hm := congrArg (Submodule.map S) hSpan
    rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr hSurj] at hm
    apply top_unique
    rw [← hm]
    apply Submodule.span_mono
    rintro z ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
    refine ⟨Fin.cons i j, ?_⟩
    simp only [productExternalSection, Fin.cons_zero, Fin.cons_succ]
    change e.inv.app ⊤ _ = e.inv.app ⊤ (T (p 0 i ⊗ₜ[k] a j))
    rw [externalTensorSectionLinear_tmul]
    rfl

end
end GonalityDensity

#print axioms GonalityDensity.mk_productExternalLine
#print axioms GonalityDensity.isProjectiveOver_finProduct
#print axioms GonalityDensity.span_productExternalSection
