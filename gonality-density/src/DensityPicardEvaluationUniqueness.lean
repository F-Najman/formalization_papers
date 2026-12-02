import DensityPicardEvaluationNaturality
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.PicardFunctor.Relative

/-!
# Uniqueness and representative independence of a nonspecial evaluation divisor

A section of a line bundle which is nonzero on every fibre determines a
trivialization of its direct image, when that direct image is a line bundle.
Consequently its zero scheme is the canonical zero scheme of evaluation.
Flat base change and local triviality of a base twist make this construction
independent of the representative of a relative Picard class.
-/

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData

namespace GonalityDensity

universe u

noncomputable section

variable {X S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- A line-bundle map that does not vanish at any residue-field point is invertible. -/
theorem lineBundleMap_isIso_of_residueField_nonzero
    (P L : InvertibleSheaf X) (φ : P.obj ⟶ L.obj)
    (h : ∀ x : X, (Scheme.Modules.pullback (X.fromSpecResidueField x)).map φ ≠ 0) :
    IsIso φ := by
  let I := lineBundleMapZeroIdeal P L φ
  have hI : I = ⊤ := by
    apply (support_eq_bot_iff I).mp
    refine le_antisymm ?_ bot_le
    intro x hx
    let v := X.fromSpecResidueField x
    have hV : (I.comap v).support = ⊤ := by
      rw [eq_top_iff]
      intro t _
      rw [support_comap]
      change v t ∈ I.support
      rwa [Scheme.fromSpecResidueField_apply]
    have hbot : I.comap v = ⊥ := IdealSheafData.support_eq_top_iff.mp hV
    have hv : I ≤ v.ker := by
      rw [← map_bot v, le_map_iff_comap_le, hbot]
    exact (h x ((lineBundleMapZeroIdeal_le_ker_iff v P L φ).mp hv)).elim
  let ψ := InvertibleSheaf.twistedToUnit P L φ
  have htop : ψ.imageIdealSheaf = ⊤ := hI
  have hι : IsIso ψ.imageIdealSheaf.sheafι := by
    rw [htop]
    infer_instance
  have hψ : Epi ψ := by
    rw [← ψ.toImageIdealSheaf_ι]
    infer_instance
  let T := InvertibleSheaf.tensorProduct P L.dual
  let U : InvertibleSheaf X := ⟨SheafOfModules.unit X.ringCatSheaf, inferInstance⟩
  have hmono : Mono ψ := mono_of_epi_between_lineBundles T U ψ
  have hiso : IsIso ψ := isIso_of_mono_of_epi ψ
  let E := InvertibleSheaf.tensorRightDualEquivalence L
  have hmap : IsIso (E.functor.map φ) := by
    have heq : (InvertibleSheaf.tensorProductObjIso P L.dual).inv ≫
        ψ ≫ (InvertibleSheaf.evaluationDualIso L).inv = E.functor.map φ := by
      change (P.tensorProductObjIso L.dual).inv ≫ ψ ≫
        L.evaluationDualIso.inv = φ ▷ L.dual.obj
      simp [ψ, InvertibleSheaf.twistedToUnit]
    rw [← heq]
    exact IsIso.comp_isIso' (P.tensorProductObjIso L.dual).isIso_inv
      (IsIso.comp_isIso' hiso (L.evaluationDualIso).isIso_inv)
  exact isIso_of_reflects_iso φ E.functor

set_option backward.isDefEq.respectTransparency false in
/-- Any fibrewise nonzero section cuts out the canonical Abel evaluation ideal
when the direct image of the line bundle is invertible. -/
theorem lineBundleMapZeroIdeal_eq_abelEvaluationZeroIdeal
    (f : X ⟶ S) (L : InvertibleSheaf X)
    (hN : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S
      ((pushforward f).obj L.obj)) (s : (InvertibleSheaf.trivial X).obj ⟶ L.obj)
    (hs : ∀ p : S, (Scheme.Modules.pullback (f.fiberι p)).map s ≠ 0) :
    lineBundleMapZeroIdeal (InvertibleSheaf.trivial X) L s = abelEvaluationZeroIdeal f L hN := by
  let N : InvertibleSheaf S := ⟨(pushforward f).obj L.obj, hN⟩
  let F := Scheme.Modules.pullback f
  let adj := pullbackPushforwardAdjunction f
  let e := InvertibleSheaf.pullbackTrivialObjIso f
  let θ : (InvertibleSheaf.trivial S).obj ⟶ N.obj :=
    (adj.homEquiv _ _) (e.hom ≫ s)
  have hθ : F.map θ ≫ adj.counit.app L.obj = e.hom ≫ s := by
    exact (adj.homEquiv_counit (g := θ)).symm.trans
      ((adj.homEquiv (InvertibleSheaf.trivial S).obj L.obj).symm_apply_apply (e.hom ≫ s))
  have hθiso : IsIso θ := by
    apply lineBundleMap_isIso_of_residueField_nonzero (InvertibleSheaf.trivial S) N
    intro p hp
    let g := f.fiberι p
    let G := Scheme.Modules.pullback g
    have hc : (Scheme.Modules.pullback (g ≫ f)).map θ = 0 := by
      rw [f.fiber_fac]
      apply (pullback_comp_map_eq_zero_iff _ _ θ).mpr
      rw [hp, Functor.map_zero]
    have hz : G.map (F.map θ) = 0 := (pullback_comp_map_eq_zero_iff g f θ).mp hc
    apply hs p
    have h := congrArg G.map hθ
    rw [G.map_comp, G.map_comp, hz, zero_comp] at h
    exact (comp_eq_zero_iff_of_epi (G.map e.hom)).mp h.symm
  unfold abelEvaluationZeroIdeal
  dsimp only
  apply lineBundleMapZeroIdeal_eq_of_iso (e.symm ≪≫ F.mapIso (asIso θ)) (Iso.refl _)
  change (e.inv ≫ F.map θ) ≫ adj.counit.app L.obj = s ≫ 𝟙 L.obj
  rw [Category.assoc, hθ, e.inv_hom_id_assoc, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Isomorphic line-bundle representatives have the same canonical evaluation ideal. -/
theorem abelEvaluationZeroIdeal_eq_of_iso
    (f : X ⟶ S) (L M : InvertibleSheaf X)
    (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S ((pushforward f).obj L.obj))
    (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S ((pushforward f).obj M.obj))
    (e : L.obj ≅ M.obj) :
    abelEvaluationZeroIdeal f L hL = abelEvaluationZeroIdeal f M hM := by
  let F := Scheme.Modules.pullback f
  let G := Scheme.Modules.pushforward f
  let ε := (pullbackPushforwardAdjunction f).counit
  unfold abelEvaluationZeroIdeal
  dsimp only
  apply lineBundleMapZeroIdeal_eq_of_iso (F.mapIso (G.mapIso e)) e
  exact ε.naturality e.hom

/-- The canonical evaluation ideal commutes with flat base change for
quasi-compact, quasi-separated families with invertible direct images. -/
theorem abelEvaluationZeroIdeal_comap_of_flat {Y T : Scheme.{u}}
    {f : X ⟶ S} {f' : Y ⟶ T} {q : T ⟶ S} {g : Y ⟶ X}
    (w : IsPullback g f' f q) [QuasiCompact f] [QuasiSeparated f] [Flat q]
    (L : InvertibleSheaf X)
    (hN : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S ((pushforward f).obj L.obj))
    (hN' : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T
      ((pushforward f').obj ((Scheme.Modules.pullback g).obj L.obj))) :
    (abelEvaluationZeroIdeal f L hN).comap g =
      abelEvaluationZeroIdeal f' ((InvertibleSheaf.pullback g).obj L) hN' := by
  have := Scheme.Modules.isIso_pushforwardBaseChange_app w L.obj
  exact abelEvaluationZeroIdeal_comap_of_isIso w.toCommSq L hN hN'

/-- Invertibility of a direct image of a line bundle persists under flat base change. -/
theorem isInvertible_pushforward_pullback_of_flat {Y T : Scheme.{u}}
    {f : X ⟶ S} {f' : Y ⟶ T} {q : T ⟶ S} {g : Y ⟶ X}
    (w : IsPullback g f' f q) [QuasiCompact f] [QuasiSeparated f] [Flat q]
    (L : InvertibleSheaf X)
    (hN : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S ((pushforward f).obj L.obj)) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T
      ((pushforward f').obj ((Scheme.Modules.pullback g).obj L.obj)) := by
  let _ := hN
  have := Scheme.Modules.isIso_pushforwardBaseChange_app w L.obj
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T).prop_of_iso
    (asIso ((Scheme.Modules.pushforwardBaseChange w.toCommSq).app L.obj))
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback q _)

set_option backward.isDefEq.respectTransparency false in
/-- Changing a line bundle by a twist pulled back from the base keeps its
canonical evaluation ideal. The equality of classes is the relation used
in the relative Picard presheaf. -/
theorem abelEvaluationZeroIdeal_eq_of_base_twist
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (L M : InvertibleSheaf X) (K : InvertibleSheaf S)
    (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S ((pushforward f).obj L.obj))
    (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S ((pushforward f).obj M.obj))
    (h : LineBundleClass.mk M = LineBundleClass.pullback f (LineBundleClass.mk K) *
      LineBundleClass.mk L) :
    abelEvaluationZeroIdeal f L hL = abelEvaluationZeroIdeal f M hM := by
  obtain ⟨ι, V, hV, e⟩ :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover.mp K.property
  let W (i : ι) := f ⁻¹ᵁ V i
  have hW : ⨆ i, W i = ⊤ := by
    simp only [W, ← Scheme.Hom.preimage_iSup, hV.iSup_eq_top, Scheme.Hom.preimage_top]
  apply IdealSheafData.ext_of_comap_openCover (X.openCoverOfIsOpenCover W hW)
  intro i
  change ι at i
  let g := (W i).ι
  let q := (V i).ι
  let f' := f ∣_ V i
  have w : IsPullback g f' f q := (isPullback_morphismRestrict f (V i)).flip
  let eK : (InvertibleSheaf.trivial (V i).toScheme).obj ≅
      ((InvertibleSheaf.pullback q).obj K).obj :=
    InvertibleSheaf.trivialObjIsoUnit _ ≪≫ (e i).some ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback q).app K.obj
  have hK : LineBundleClass.pullback q (LineBundleClass.mk K) = 1 := by
    rw [LineBundleClass.pullback_mk, ← LineBundleClass.mk_trivial]
    exact LineBundleClass.mk_eq_mk_iff.mpr ⟨eK.symm⟩
  have hML : LineBundleClass.pullback g (LineBundleClass.mk M) =
      LineBundleClass.pullback g (LineBundleClass.mk L) := by
    rw [h, LineBundleClass.pullback_mul, LineBundleClass.pullback_comp, w.w,
      ← LineBundleClass.pullback_comp, hK, LineBundleClass.pullback_one, one_mul]
  simp only [LineBundleClass.pullback_mk] at hML
  obtain ⟨eLM⟩ := LineBundleClass.mk_eq_mk_iff.mp hML.symm
  let hLg := isInvertible_pushforward_pullback_of_flat w L hL
  let hMg := isInvertible_pushforward_pullback_of_flat w M hM
  change (abelEvaluationZeroIdeal f L hL).comap g = (abelEvaluationZeroIdeal f M hM).comap g
  exact (abelEvaluationZeroIdeal_comap_of_flat w L hL hLg).trans
    ((abelEvaluationZeroIdeal_eq_of_iso f' _ _ hLg hMg eLM).trans
      (abelEvaluationZeroIdeal_comap_of_flat w M hM hMg).symm)

/-- The canonical Abel ideal depends only on the relative Picard quotient class,
where a representative has invertible direct image. -/
theorem abelEvaluationZeroIdeal_eq_of_relativePicard_class
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] (L M : InvertibleSheaf X)
    (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S ((pushforward f).obj L.obj))
    (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S ((pushforward f).obj M.obj))
    (h : (QuotientGroup.mk (LineBundleClass.mk M) :
      LineBundleClass X ⧸ (LineBundleClass.pullbackHom f).range) =
      QuotientGroup.mk (LineBundleClass.mk L)) :
    abelEvaluationZeroIdeal f L hL = abelEvaluationZeroIdeal f M hM := by
  obtain ⟨c, hc⟩ := QuotientGroup.eq_iff_div_mem.mp h
  obtain ⟨K, rfl⟩ := LineBundleClass.mk_surjective c
  apply abelEvaluationZeroIdeal_eq_of_base_twist f L M K hL hM
  rw [← LineBundleClass.pullbackHom_apply, hc, div_mul_cancel]

/-- On integral fibres, nonvanishing of canonical evaluation makes its
representative-independent ideal a relative effective Cartier divisor. -/
theorem isRelativeEffectiveCartier_abelEvaluationZeroIdeal_of_fibrewise_nonzero
    [IsLocallyNoetherian X] [IsLocallyNoetherian S] (f : X ⟶ S) [Flat f]
    [∀ p : S, IsIntegral (f.fiber p)] (L : InvertibleSheaf X)
    (hN : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S ((pushforward f).obj L.obj))
    (h : ∀ p : S, (Scheme.Modules.pullback (f.fiberι p)).map
      ((pullbackPushforwardAdjunction f).counit.app L.obj) ≠ 0) :
    (abelEvaluationZeroIdeal f L hN).IsRelativeEffectiveCartier f := by
  let N : InvertibleSheaf S := ⟨(pushforward f).obj L.obj, hN⟩
  let P := (InvertibleSheaf.pullback f).obj N
  let ε := (pullbackPushforwardAdjunction f).counit.app L.obj
  let ψ := InvertibleSheaf.twistedToUnit P L ε
  exact isRelativeEffectiveCartier_imageIdealSheaf_of_fibrewise_nonzero f
    (InvertibleSheaf.tensorProduct P L.dual) ψ fun p ↦
      pullback_twistedToUnit_ne_zero (f.fiberι p) P L ε (h p)

end

end GonalityDensity

#print axioms GonalityDensity.lineBundleMap_isIso_of_residueField_nonzero
#print axioms GonalityDensity.lineBundleMapZeroIdeal_eq_abelEvaluationZeroIdeal
#print axioms GonalityDensity.abelEvaluationZeroIdeal_eq_of_iso
#print axioms GonalityDensity.abelEvaluationZeroIdeal_comap_of_flat
#print axioms GonalityDensity.abelEvaluationZeroIdeal_eq_of_base_twist
#print axioms GonalityDensity.abelEvaluationZeroIdeal_eq_of_relativePicard_class
#print axioms GonalityDensity.isRelativeEffectiveCartier_abelEvaluationZeroIdeal_of_fibrewise_nonzero
