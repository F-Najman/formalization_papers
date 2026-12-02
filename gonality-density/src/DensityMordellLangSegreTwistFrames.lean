import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import Mathlib.Algebra.Category.ModuleCat.Presheaf.OfCommRing

/-! # Gluing line-bundle isomorphisms from matching coordinate frames -/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {X : Scheme.{u}} {M N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]

private def sectionFrameEquiv {L : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    (s : Γ(L, ⊤)) (V : X.Opens) (hV : V ≤ L.nonvanishingLocus s) :
    Γ(X, V) ≃ₗ[Γ(X, V)] Γ(L, V) := by
  let ℓ : Γ(X, V) →ₗ[Γ(X, V)] Γ(L, V) :=
    { toFun := fun r ↦ r • L.presheaf.map V.leTop.op s
      map_add' := fun a b ↦ add_smul a b _
      map_smul' := fun a b ↦ mul_smul a b _ }
  refine LinearEquiv.ofBijective ℓ ?_
  change Function.Bijective (fun r : Γ(X, V) ↦ r • L.presheaf.map V.leTop.op s)
  have h := (le_nonvanishingLocus_iff s V.leTop).mp hV V (𝟙 V)
  simpa only [Category.id_comp] using h

private theorem sectionFrameEquiv_apply {L : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    (s : Γ(L, ⊤)) (V : X.Opens) (hV : V ≤ L.nonvanishingLocus s)
    (c : Γ(X, V)) :
    sectionFrameEquiv s V hV c = c • L.presheaf.map V.leTop.op s := rfl

private def matchingFrameEquiv (s : Γ(M, ⊤)) (t : Γ(N, ⊤)) (V : X.Opens)
    (hs : V ≤ M.nonvanishingLocus s) (ht : V ≤ N.nonvanishingLocus t) :
    Γ(M, V) ≃ₗ[Γ(X, V)] Γ(N, V) :=
  (sectionFrameEquiv s V hs).symm.trans (sectionFrameEquiv t V ht)

private theorem matchingFrameEquiv_smul (s : Γ(M, ⊤)) (t : Γ(N, ⊤)) (V : X.Opens)
    (hs : V ≤ M.nonvanishingLocus s) (ht : V ≤ N.nonvanishingLocus t) (c : Γ(X, V)) :
    matchingFrameEquiv s t V hs ht (c • M.presheaf.map V.leTop.op s) =
      c • N.presheaf.map V.leTop.op t := by
  rw [← sectionFrameEquiv_apply s V hs, ← sectionFrameEquiv_apply t V ht]
  exact congrArg (sectionFrameEquiv t V ht) ((sectionFrameEquiv s V hs).symm_apply_apply c)

private theorem map_frame_smul {L : X.Modules} {V W : X.Opens} (j : V ⟶ W)
    (s : Γ(L, ⊤)) (r : Γ(X, W)) :
    L.presheaf.map j.op (r • L.presheaf.map W.leTop.op s) =
      X.presheaf.map j.op r • L.presheaf.map V.leTop.op s := by
  rw [Scheme.Modules.map_smul, ← L.presheaf.map_comp_apply]
  congr 2

private theorem matchingFrameEquiv_restrict
    (s : Γ(M, ⊤)) (t : Γ(N, ⊤)) {V W : X.Opens} (j : V ⟶ W)
    (hs : W ≤ M.nonvanishingLocus s) (ht : W ≤ N.nonvanishingLocus t) (m : Γ(M, W)) :
    N.presheaf.map j.op (matchingFrameEquiv s t W hs ht m) =
      matchingFrameEquiv s t V (j.le.trans hs) (j.le.trans ht) (M.presheaf.map j.op m) := by
  obtain ⟨r, rfl⟩ := (sectionFrameEquiv s W hs).surjective m
  rw [sectionFrameEquiv_apply]
  rw [matchingFrameEquiv_smul, map_frame_smul, map_frame_smul, matchingFrameEquiv_smul]

private theorem matchingFrameEquiv_eq_of_same_transition
    (s s' : Γ(M, ⊤)) (t t' : Γ(N, ⊤)) (V : X.Opens)
    (hs : V ≤ M.nonvanishingLocus s) (ht : V ≤ N.nonvanishingLocus t)
    (hs' : V ≤ M.nonvanishingLocus s') (ht' : V ≤ N.nonvanishingLocus t')
    (r : Γ(X, V))
    (hM : M.presheaf.map V.leTop.op s' = r • M.presheaf.map V.leTop.op s)
    (hN : N.presheaf.map V.leTop.op t' = r • N.presheaf.map V.leTop.op t)
    (m : Γ(M, V)) :
    matchingFrameEquiv s t V hs ht m = matchingFrameEquiv s' t' V hs' ht' m := by
  obtain ⟨a, rfl⟩ := (sectionFrameEquiv s' V hs').surjective m
  rw [sectionFrameEquiv_apply]
  rw [matchingFrameEquiv_smul s' t', hM, ← mul_smul, matchingFrameEquiv_smul s t, mul_smul, hN]

variable {ι : Type u} (U : ι → X.Opens) (hcover : ⨆ i, U i = ⊤)
    (s : ι → Γ(M, ⊤)) (t : ι → Γ(N, ⊤))
    (hs : ∀ i, U i ≤ M.nonvanishingLocus (s i))
    (ht : ∀ i, U i ≤ N.nonvanishingLocus (t i))
    (hTrans : ∀ i j, ∃ r : Γ(X, U i),
      M.presheaf.map (U i).leTop.op (s j) = r • M.presheaf.map (U i).leTop.op (s i) ∧
      N.presheaf.map (U i).leTop.op (t j) = r • N.presheaf.map (U i).leTop.op (t i))

local notation "sh" L => (⟨(L).presheaf, (L).isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
local notation "V[" W "," i "]" => W ⊓ U i
local notation "resL[" W "," i "]" => (homOfLE (inf_le_left : V[W, i] ≤ W))
local notation "F[" W "," i "]" =>
  matchingFrameEquiv (s i) (t i) (V[W, i]) (inf_le_right.trans (hs i)) (inf_le_right.trans (ht i))

include hcover in
private theorem le_iSup_frameCover (W : X.Opens) : W ≤ ⨆ i, V[W, i] := by
  intro x hx
  have h : x ∈ ⨆ i, U i := hcover.symm ▸ Opens.mem_top _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h
  exact Opens.mem_iSup.mpr ⟨i, hx, hi⟩

include hcover hTrans in
private theorem existsUnique_matchingFrameSections (W : X.Opens) (m : Γ(M, W)) :
    ∃! z : Γ(N, W), ∀ i, N.presheaf.map (resL[W, i]).op z =
      F[W, i] (M.presheaf.map (resL[W, i]).op m) := by
  let Z : ι → X.Opens := fun i ↦ V[W, i]
  let localSections (i : ι) : Γ(N, Z i) := F[W, i] (M.presheaf.map (resL[W, i]).op m)
  apply TopCat.Sheaf.existsUnique_gluing' (sh N) Z W (fun i ↦ resL[W, i])
    (le_iSup_frameCover U hcover W) localSections
  intro i j
  let V := Z i ⊓ Z j
  let u : V ⟶ Z i := homOfLE inf_le_left
  let v : V ⟶ Z j := homOfLE inf_le_right
  have hi : V ≤ U i := u.le.trans inf_le_right
  have hj : V ≤ U j := v.le.trans inf_le_right
  have eW : u ≫ resL[W, i] = v ≫ resL[W, j] := Subsingleton.elim _ _
  obtain ⟨r, hM, hN⟩ := hTrans i j
  let h := homOfLE hi
  have hM' : M.presheaf.map V.leTop.op (s j) =
      X.presheaf.map h.op r • M.presheaf.map V.leTop.op (s i) := by
    rw [← map_frame_smul h, ← hM, ← M.presheaf.map_comp_apply]
    congr 2
  have hN' : N.presheaf.map V.leTop.op (t j) =
      X.presheaf.map h.op r • N.presheaf.map V.leTop.op (t i) := by
    rw [← map_frame_smul h, ← hN, ← N.presheaf.map_comp_apply]
    congr 2
  change N.presheaf.map u.op (F[W, i] (M.presheaf.map (resL[W, i]).op m)) =
    N.presheaf.map v.op (F[W, j] (M.presheaf.map (resL[W, j]).op m))
  rw [matchingFrameEquiv_restrict, matchingFrameEquiv_restrict,
    ← M.presheaf.map_comp_apply, ← M.presheaf.map_comp_apply, ← op_comp, ← op_comp, eW]
  exact matchingFrameEquiv_eq_of_same_transition (s i) (s j) (t i) (t j) V
    (hi.trans (hs i)) (hi.trans (ht i)) (hj.trans (hs j)) (hj.trans (ht j)) _ hM' hN' _

include hcover hTrans in
private def matchingFrameSections (W : X.Opens) (m : Γ(M, W)) : Γ(N, W) :=
  Classical.choose (existsUnique_matchingFrameSections U hcover s t hs ht hTrans W m)

include hcover hTrans in
private theorem matchingFrameSections_spec (W : X.Opens) (m : Γ(M, W)) (i : ι) :
    N.presheaf.map (resL[W, i]).op (matchingFrameSections U hcover s t hs ht hTrans W m) =
      F[W, i] (M.presheaf.map (resL[W, i]).op m) :=
  (Classical.choose_spec (existsUnique_matchingFrameSections U hcover s t hs ht hTrans W m)).1 i

local notation "gs" => matchingFrameSections U hcover s t hs ht hTrans
local notation "gs_spec" => matchingFrameSections_spec U hcover s t hs ht hTrans

omit [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N] in
include hcover in
private theorem frameCover_section_ext (W : X.Opens) (a b : Γ(N, W))
    (h : ∀ i, N.presheaf.map (resL[W, i]).op a = N.presheaf.map (resL[W, i]).op b) :
    a = b :=
  TopCat.Sheaf.eq_of_locally_eq' (sh N) (fun i ↦ V[W, i]) W (fun i ↦ resL[W, i])
    (le_iSup_frameCover U hcover W) a b h

include hcover hs ht hTrans in
private def matchingFrameLinearMap (W : X.Opens) : Γ(M, W) →ₗ[Γ(X, W)] Γ(N, W) where
  toFun := gs W
  map_add' a b := by
    apply frameCover_section_ext U hcover W
    intro i
    rw [map_add, gs_spec, gs_spec, gs_spec, map_add, map_add]
  map_smul' r a := by
    apply frameCover_section_ext U hcover W
    intro i
    rw [Scheme.Modules.map_smul, gs_spec, gs_spec, Scheme.Modules.map_smul]
    exact (F[W, i]).map_smul _ _

include hcover hs ht hTrans in
private theorem matchingFrameSections_restrict {W W' : X.Opens} (d : W' ⟶ W) (m : Γ(M, W)) :
    N.presheaf.map d.op (gs W m) = gs W' (M.presheaf.map d.op m) := by
  apply frameCover_section_ext U hcover W'
  intro i
  let e : V[W', i] ⟶ V[W, i] := homOfLE (inf_le_inf d.le le_rfl)
  have he : resL[W', i] ≫ d = e ≫ resL[W, i] := Subsingleton.elim _ _
  rw [gs_spec, ← N.presheaf.map_comp_apply, ← op_comp, he, op_comp, N.presheaf.map_comp_apply,
    gs_spec, matchingFrameEquiv_restrict, ← M.presheaf.map_comp_apply, ← M.presheaf.map_comp_apply,
    ← op_comp, ← op_comp, he]

include U hcover s t hs ht hTrans in
/-- A matching set of local line-bundle frames induces the morphism sending each frame to
its corresponding frame on the same open. -/
def morphismOfMatchingFrames : M ⟶ N :=
  ⟨PresheafOfModulesOfCommRing.homMk (fun W ↦
    ModuleCat.ofHom (matchingFrameLinearMap U hcover s t hs ht hTrans W.unop))
    (fun {W W'} f ↦ by
      ext m
      exact (matchingFrameSections_restrict U hcover s t hs ht hTrans f.unop m).symm)⟩

include hcover hTrans in
private theorem morphismOfMatchingFrames_app (i : ι) (m : Γ(M, U i)) :
    (morphismOfMatchingFrames U hcover s t hs ht hTrans).app (U i) m =
      matchingFrameEquiv (s i) (t i) (U i) (hs i) (ht i) m := by
  let W := U i
  have hj : W ≤ V[W, i] := le_inf le_rfl le_rfl
  have h0 := gs_spec W m i
  have h1 := matchingFrameEquiv_restrict (s i) (t i) (homOfLE hj)
    (inf_le_right.trans (hs i)) (inf_le_right.trans (ht i))
    (M.presheaf.map (resL[W, i]).op m)
  have hM : M.presheaf.map (homOfLE hj).op (M.presheaf.map (resL[W, i]).op m) = m := by
    rw [← M.presheaf.map_comp_apply, ← op_comp]
    have he : homOfLE hj ≫ resL[W, i] = 𝟙 W := Subsingleton.elim _ _
    rw [he, op_id, M.presheaf.map_id]
    rfl
  have hN (z : Γ(N, W)) : N.presheaf.map (homOfLE hj).op (N.presheaf.map (resL[W, i]).op z) = z := by
    rw [← N.presheaf.map_comp_apply, ← op_comp]
    have he : homOfLE hj ≫ resL[W, i] = 𝟙 W := Subsingleton.elim _ _
    rw [he, op_id, N.presheaf.map_id]
    rfl
  change gs W m = _
  exact (hN _).symm.trans ((congrArg (N.presheaf.map (homOfLE hj).op) h0).trans (h1.trans
    (congrArg (matchingFrameEquiv (s i) (t i) W (hs i) (ht i)) hM)))

include hcover hs ht hTrans in
/-- Two invertible sheaves with compatible coordinate ratios in their local frames are
isomorphic. The isomorphism is checked on the actual affine cover. -/
theorem nonempty_iso_of_matchingFrames [M.IsQuasicoherent] [N.IsQuasicoherent]
    (hAffine : ∀ i, IsAffineOpen (U i)) : Nonempty (M ≅ N) := by
  have hiso := Hom.isIso_of_bijective_app (morphismOfMatchingFrames U hcover s t hs ht hTrans)
    hAffine hcover (fun i ↦ by
      convert (matchingFrameEquiv (s i) (t i) (U i) (hs i) (ht i)).bijective using 1
      funext m
      exact morphismOfMatchingFrames_app U hcover s t hs ht hTrans i m)
  exact ⟨asIso (morphismOfMatchingFrames U hcover s t hs ht hTrans)⟩

#print axioms nonempty_iso_of_matchingFrames

end
end GonalityDensity
