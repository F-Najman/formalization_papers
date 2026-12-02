import DensityMordellLangGeneratingSectionRatios
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis

/-!
# Agreement of line bundles from matching section ratios

Families having the same nonvanishing charts and the same transition
functions determine an isomorphism between their line bundles.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

variable {X : Scheme.{u}}

private abbrev resGlobal {M : X.Modules} (U : X.Opens) (s : Γ(M, ⊤)) : Γ(M, U) :=
  M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s

private theorem resGlobal_nat {M : X.Modules} {U V : X.Opens} (h : V ≤ U) (s : Γ(M, ⊤)) :
    M.presheaf.map (homOfLE h).op (resGlobal U s) = resGlobal V s := by
  rw [← Functor.map_comp_apply]
  rfl

variable {A B : InvertibleSheaf X} {a : Γ(A.obj, ⊤)} {b : Γ(B.obj, ⊤)}

private def basisEquiv {U : X.Opens} (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) (h : U ≤ L.obj.nonvanishingLocus s) :
    Γ(X, U) ≃ₗ[Γ(X, U)] Γ(L.obj, U) := by
  have hh : U ≤ L.obj.nonvanishingLocus (resGlobal U s) := by
    rw [resGlobal, nonvanishingLocus_map]
    exact le_inf le_rfl h
  exact LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (resGlobal U s))
    ⟨injective_smul_of_le_nonvanishingLocus hh, surjective_smul_of_le_nonvanishingLocus hh⟩

private theorem basisEquiv_apply {U : X.Opens} (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) (h : U ≤ L.obj.nonvanishingLocus s) (r : Γ(X, U)) :
    basisEquiv L s h r = r • resGlobal U s := rfl

private def basisHomLinear {U : X.Opens}
    (ha : U ≤ A.obj.nonvanishingLocus a) (hb : U ≤ B.obj.nonvanishingLocus b) :
    Γ(A.obj, U) →ₗ[Γ(X, U)] Γ(B.obj, U) :=
  (basisEquiv B b hb).toLinearMap.comp (basisEquiv A a ha).symm.toLinearMap

private theorem basisHomLinear_smul {U : X.Opens}
    (ha : U ≤ A.obj.nonvanishingLocus a) (hb : U ≤ B.obj.nonvanishingLocus b)
    (r : Γ(X, U)) :
    basisHomLinear ha hb (r • resGlobal U a) = r • resGlobal U b := by
  change basisEquiv B b hb ((basisEquiv A a ha).symm (r • resGlobal U a)) = _
  rw [← basisEquiv_apply A a ha, LinearEquiv.symm_apply_apply, basisEquiv_apply]

private theorem basisHomLinear_restrict {U V : X.Opens} (h : V ≤ U)
    (ha : U ≤ A.obj.nonvanishingLocus a) (hb : U ≤ B.obj.nonvanishingLocus b)
    (m : Γ(A.obj, U)) :
    basisHomLinear (h.trans ha) (h.trans hb) (A.obj.presheaf.map (homOfLE h).op m) =
      B.obj.presheaf.map (homOfLE h).op (basisHomLinear ha hb m) := by
  obtain ⟨r, rfl⟩ := (basisEquiv A a ha).surjective m
  rw [basisEquiv_apply, basisHomLinear_smul, Scheme.Modules.map_smul, resGlobal_nat,
    Scheme.Modules.map_smul, resGlobal_nat, basisHomLinear_smul]

set_option backward.isDefEq.respectTransparency false in
private def basisHom {U : X.Opens}
    (ha : U ≤ A.obj.nonvanishingLocus a) (hb : U ≤ B.obj.nonvanishingLocus b) :
    A.obj.over U ⟶ B.obj.over U where
  val :=
    { app := fun V => by
        change ModuleCat.of Γ(X, V.unop.left) Γ(A.obj, V.unop.left) ⟶
          ModuleCat.of Γ(X, V.unop.left) Γ(B.obj, V.unop.left)
        exact ModuleCat.ofHom (basisHomLinear (V.unop.hom.le.trans ha) (V.unop.hom.le.trans hb))
      naturality := by
        intro V W e
        ext m
        exact basisHomLinear_restrict e.unop.left.le
          (V.unop.hom.le.trans ha) (V.unop.hom.le.trans hb) m }

private theorem basisHom_app_smul {U V : X.Opens} (e : V ≤ U)
    (ha : U ≤ A.obj.nonvanishingLocus a) (hb : U ≤ B.obj.nonvanishingLocus b) (r : Γ(X, V)) :
    (basisHom ha hb).val.app (op (Over.mk (homOfLE e))) (r • resGlobal V a) = r • resGlobal V b := by
  change basisHomLinear (e.trans ha) (e.trans hb) (r • resGlobal V a) = _
  exact basisHomLinear_smul (e.trans ha) (e.trans hb) r

set_option backward.isDefEq.respectTransparency false in
/-- Generating families with matching nonvanishing loci and pairwise
section ratios determine an isomorphism of the underlying line bundles. -/
theorem nonempty_iso_of_sectionRatios_eq {A B : InvertibleSheaf X} {I : Type*}
    (a : I → Γ(A.obj, ⊤)) (b : I → Γ(B.obj, ⊤))
    (hCover : ⨆ i, A.obj.nonvanishingLocus (a i) = ⊤)
    (hOpen : ∀ i, A.obj.nonvanishingLocus (a i) = B.obj.nonvanishingLocus (b i))
    (hRatio : ∀ (i j : I) (V : X.Opens) (hi : V ≤ A.obj.nonvanishingLocus (a i)),
      sectionRatio A (a i) (a j) hi =
        sectionRatio B (b i) (b j) (hi.trans (hOpen i).le)) :
    Nonempty (A.obj ≅ B.obj) := by
  let U (i : I) := A.obj.nonvanishingLocus (a i)
  let f (i : I) : A.obj.over (U i) ⟶ B.obj.over (U i) :=
    basisHom (a := a i) (b := b i) le_rfl (hOpen i).le
  have hGlue (i j : I) (V : X.Opens) (hi : V ≤ U i) (hj : V ≤ U j) (m : Γ(A.obj, V)) :
      (f i).val.app (op (Over.mk (homOfLE hi))) m =
      (f j).val.app (op (Over.mk (homOfLE hj))) m := by
    obtain ⟨r, rfl⟩ := (basisEquiv A (a i) hi).surjective m
    let c := sectionRatio A (a j) (a i) hj
    have ha : resGlobal V (a i) = c • resGlobal V (a j) :=
      (sectionRatio_smul A (a j) (a i) hj).symm
    have hb : resGlobal V (b i) = c • resGlobal V (b j) := by
      change resGlobal V (b i) = sectionRatio A (a j) (a i) hj • resGlobal V (b j)
      rw [hRatio j i V hj]
      exact (sectionRatio_smul B (b j) (b i) (hj.trans (hOpen j).le)).symm
    rw [basisEquiv_apply]
    change (basisHom le_rfl (hOpen i).le).val.app (op (Over.mk (homOfLE hi)))
      (r • resGlobal V (a i)) = (basisHom le_rfl (hOpen j).le).val.app (op (Over.mk (homOfLE hj))) _
    rw [basisHom_app_smul, ha, ← mul_smul, basisHom_app_smul, hb, mul_smul]
  let F : A.obj ⟶ B.obj := SheafOfModules.glueOfOpenCover _ _ U hCover f hGlue
  have hF : IsIso F := by
    apply isIso_of_forall_exists_bijective_smul
    intro x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hCover.symm ▸ Opens.mem_top x)
    refine ⟨U i, hi, resGlobal (U i) (a i), fun V j => ?_⟩
    have hApp : F.app (U i) (resGlobal (U i) (a i)) = resGlobal (U i) (b i) := by
      change F.val.app (op (U i)) (resGlobal (U i) (a i)) = _
      rw [SheafOfModules.glueOfOpenCover_app _ _ U hCover f hGlue i (U i) le_rfl]
      have h := basisHom_app_smul (a := a i) (b := b i) (V := U i) le_rfl le_rfl (hOpen i).le 1
      simpa only [one_smul, f] using h
    rw [hApp]
    have hj : V ≤ B.obj.nonvanishingLocus (resGlobal (U i) (b i)) := by
      rw [resGlobal, nonvanishingLocus_map, inf_eq_left.mpr (hOpen i).le]
      exact j.le
    have hW : V ≤ B.obj.nonvanishingLocus (B.obj.presheaf.map j.op (resGlobal (U i) (b i))) := by
      rw [nonvanishingLocus_map]
      exact le_inf le_rfl hj
    exact ⟨injective_smul_of_le_nonvanishingLocus hW, surjective_smul_of_le_nonvanishingLocus hW⟩
  exact ⟨asIso F⟩

end
end GonalityDensity

#print axioms GonalityDensity.nonempty_iso_of_sectionRatios_eq
