import DensityMordellLangFiniteTensorFractionDomain
import DensityMordellLangProjectiveSegrePointOver

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Cube

namespace GonalityDensity
universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {Y : Scheme.{u}}

noncomputable section

/-- The extension-valued point induced by a homomorphism on an affine chart. -/
def affineChartFieldPoint {W : Y.Opens} (hW : IsAffineOpen W) (f : Γ(Y,W) →+* L) :
    Spec (CommRingCat.of L) ⟶ Y := Spec.map (CommRingCat.ofHom f) ≫ hW.fromSpec

set_option backward.isDefEq.respectTransparency false in
/-- The point's pullback on its chart is exactly the homomorphism that
defined it. -/
theorem affineChartFieldPoint_eval {W : Y.Opens} (hW : IsAffineOpen W) (f : Γ(Y,W) →+* L) :
    ∃ h : ⊤ ≤ affineChartFieldPoint hW f ⁻¹ᵁ W,
      (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom.comp
        ((affineChartFieldPoint hW f).appLE W ⊤ h).hom = f := by
  have h : ⊤ ≤ affineChartFieldPoint hW f ⁻¹ᵁ W := by
    rw [affineChartFieldPoint, Scheme.Hom.comp_preimage, hW.fromSpec_preimage_self,
      Scheme.Hom.preimage_top]
  refine ⟨h, ?_⟩
  have he := IsAffineOpen.SpecMap_appLE_fromSpec (affineChartFieldPoint hW f) hW
    (isAffineOpen_top (Spec (CommRingCat.of L))) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at he
  conv at he =>
    rhs
    rw [affineChartFieldPoint, ← Category.assoc, ← Spec.map_comp]
  have hc := congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono hW.fromSpec).mp he))
  change ((affineChartFieldPoint hW f).appLE W ⊤ h).hom =
    (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom.comp f at hc
  rw [hc, ← RingHom.comp_assoc]
  change ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫
    (Scheme.ΓSpecIso (CommRingCat.of L)).hom).hom.comp f = _
  rw [Iso.inv_hom_id]
  exact RingHom.id_comp f

set_option backward.isDefEq.respectTransparency false in
theorem affineChartFieldPoint_overBase {W : Y.Opens} (hW : IsAffineOpen W)
    (s : Y ⟶ Spec (CommRingCat.of k)) (f : Sec s W →ₐ[k] L) :
    affineChartFieldPoint hW f.toRingHom ≫ s = Spec.algebraMap k L := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec s
    (isAffineOpen_top (Spec (CommRingCat.of k))) hW
    (show W ≤ s ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of k)).Opens) from le_top)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
  rw [affineChartFieldPoint, Category.assoc, ← h, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext r
  exact f.commutes r


set_option backward.isDefEq.respectTransparency false in
/-- The extension-valued point factors through the principal open where a
section with nonzero value is invertible. Evaluation of restricted
sections agrees with evaluation on the original chart. -/
theorem affineChartFieldPoint_eval_basicOpen {W : Y.Opens} (hW : IsAffineOpen W)
    (f : Γ(Y,W) →+* L) (b : Γ(Y,W)) (hb : f b ≠ 0) :
    let q := affineChartFieldPoint hW f
    ∃ hV : ⊤ ≤ q ⁻¹ᵁ Y.basicOpen b,
      ((Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom.comp (q.appLE _ ⊤ hV).hom).comp
        (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op).hom = f := by
  let q := affineChartFieldPoint hW f
  have hV : ⊤ ≤ q ⁻¹ᵁ Y.basicOpen b := by
    change ⊤ ≤ (Spec.map (CommRingCat.ofHom f) ≫ hW.fromSpec) ⁻¹ᵁ Y.basicOpen b
    rw [Scheme.Hom.comp_preimage, hW.fromSpec_preimage_basicOpen, SpecMap_preimage_basicOpen]
    intro x _
    exact fun hx => (x.isPrime.ne_top) (Ideal.eq_top_of_isUnit_mem _ hx (isUnit_iff_ne_zero.mpr hb))
  obtain ⟨hW', he⟩ := affineChartFieldPoint_eval hW f
  refine ⟨hV, ?_⟩
  rw [RingHom.comp_assoc]
  have hc : Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op ≫ q.appLE _ ⊤ hV =
      q.appLE W ⊤ hW' := Scheme.Hom.map_appLE q _ _
  rw [← CommRingCat.hom_comp, hc]
  exact he


set_option backward.isDefEq.respectTransparency false in
/-- A prescribed extension point on an affine chart is induced by its
actual chart-coordinate algebra map. -/
theorem exists_affineChartFieldPoint_eq
    {W : Y.Opens} (hW : IsAffineOpen W) (s : Y ⟶ Spec (CommRingCat.of k))
    (q : Spec (CommRingCat.of L) ⟶ Y)
    (hq : q ≫ s = Spec.algebraMap k L) (h : ⊤ ≤ q ⁻¹ᵁ W) :
    ∃ χ : Sec s W →ₐ[k] L, affineChartFieldPoint hW χ.toRingHom = q := by
  let ψ := (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom.comp (q.appLE W ⊤ h).hom
  have hψ : affineChartFieldPoint hW ψ = q := by
    have he := IsAffineOpen.SpecMap_appLE_fromSpec q hW (isAffineOpen_top (Spec (CommRingCat.of L))) h
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at he
    unfold affineChartFieldPoint
    change Spec.map (q.appLE W ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom) ≫ hW.fromSpec = _
    rw [Spec.map_comp, Category.assoc, he, ← Category.assoc, ← Spec.map_comp,
      Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  have hs := IsAffineOpen.SpecMap_appLE_fromSpec s
    (isAffineOpen_top (Spec (CommRingCat.of k))) hW
    (show W ≤ s ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of k)).Opens) from le_top)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at hs
  have hp := congrArg (· ≫ s) hψ
  rw [hq, affineChartFieldPoint, Category.assoc, ← hs, ← Spec.map_comp] at hp
  have hφ := congrArg CommRingCat.Hom.hom (Spec.map_injective hp)
  refine ⟨{ toRingHom := ψ, commutes' := fun r => DFunLike.congr_fun hφ r }, hψ⟩

end
end GonalityDensity

#print axioms GonalityDensity.affineChartFieldPoint_eval
#print axioms GonalityDensity.affineChartFieldPoint_overBase

#print axioms GonalityDensity.affineChartFieldPoint_eval_basicOpen

#print axioms GonalityDensity.exists_affineChartFieldPoint_eq
