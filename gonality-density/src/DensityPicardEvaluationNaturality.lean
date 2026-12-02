import DensityPicardCanonicalEvaluation
import DensityPicardPushforwardBaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-!
# Base change of the canonical Abel evaluation divisor

The image ideal of a twisted line-bundle map represents its scheme-theoretic
vanishing condition. Testing on closed subschemes avoids choosing local
trivializations or comparing the choices of dual isomorphisms.
-/

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData

namespace GonalityDensity

universe u

noncomputable section

variable {X Y Z : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- An image ideal is zero exactly when the functional is zero. -/
theorem imageIdealSheaf_eq_bot_iff {M : X.Modules} [M.IsQuasicoherent]
    (φ : M ⟶ (show X.Modules from SheafOfModules.unit X.ringCatSheaf)) : φ.imageIdealSheaf = ⊥ ↔ φ = 0 := by
  constructor
  · intro h
    ext U t
    have ht := φ.app_mem_imageIdealSheaf_sections U t
    rw [h] at ht
    have hmem : φ.app U t ∈ (⊥ : Ideal (X.presheaf.obj (.op U))) := by
      simpa only [sections_bot] using ht
    exact (Ideal.mem_bot (R := X.presheaf.obj (.op U))).mp hmem
  · rintro rfl
    ext U r
    rw [Hom.imageIdealSheaf_ideal, Hom.mem_imageIdeal]
    simp only [ideal_bot, Pi.bot_apply, Ideal.mem_bot]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩

/-- The ideal of the zero scheme of a morphism between two invertible sheaves. -/
def lineBundleMapZeroIdeal (P L : InvertibleSheaf X) (φ : P.obj ⟶ L.obj) : X.IdealSheafData :=
  (InvertibleSheaf.twistedToUnit P L φ).imageIdealSheaf

private theorem pullback_twistedToUnit_eq_zero_iff (g : Y ⟶ X)
    (P L : InvertibleSheaf X) (φ : P.obj ⟶ L.obj) :
    (Scheme.Modules.pullback g).map (InvertibleSheaf.twistedToUnit P L φ) ≫
      (Scheme.Modules.pullbackObjUnitIso g).hom = 0 ↔
    (Scheme.Modules.pullback g).map φ = 0 := by
  refine ⟨fun h ↦ not_ne_iff.mp fun hn ↦ pullback_twistedToUnit_ne_zero g P L φ hn h, ?_⟩
  let F := Scheme.Modules.pullback g
  let : MonoidalPreadditive Y.Modules := TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
  intro hz
  change F.map φ = 0 at hz
  have h := Functor.OplaxMonoidal.δ_natural_left F φ L.dual.obj
  rw [hz, MonoidalPreadditive.zero_whiskerRight, comp_zero] at h
  have hδ : Mono (Functor.OplaxMonoidal.δ F L.obj L.dual.obj) :=
    mono_of_mono_fac (Functor.Monoidal.δ_μ F L.obj L.dual.obj)
  have hz' : F.map (φ ▷ L.dual.obj) = 0 :=
    (comp_eq_zero_iff_of_mono _).mp h.symm
  change F.map (InvertibleSheaf.twistedToUnit P L φ) ≫
    (Scheme.Modules.pullbackObjUnitIso g).hom = 0
  simp only [InvertibleSheaf.twistedToUnit_def, F.map_comp, hz', comp_zero, zero_comp]

/-- The scheme-theoretic zero locus tests vanishing after pullback to any scheme. -/
theorem lineBundleMapZeroIdeal_le_ker_iff (g : Y ⟶ X)
    (P L : InvertibleSheaf X) (φ : P.obj ⟶ L.obj) :
    lineBundleMapZeroIdeal P L φ ≤ g.ker ↔ (Scheme.Modules.pullback g).map φ = 0 := by
  rw [← IdealSheafData.map_bot g, IdealSheafData.le_map_iff_comap_le, le_bot_iff]
  unfold lineBundleMapZeroIdeal
  rw [imageIdealSheaf_comap_eq, imageIdealSheaf_eq_bot_iff, pullback_twistedToUnit_eq_zero_iff]

/-- Vanishing after pullback along a composite is iterated pullback vanishing. -/
theorem pullback_comp_map_eq_zero_iff (v : Z ⟶ Y) (g : Y ⟶ X)
    {M N : X.Modules} (φ : M ⟶ N) :
    (Scheme.Modules.pullback (v ≫ g)).map φ = 0 ↔
      (Scheme.Modules.pullback v).map ((Scheme.Modules.pullback g).map φ) = 0 := by
  have hn := (Scheme.Modules.pullbackComp v g).hom.naturality φ
  rw [Functor.comp_map] at hn
  constructor
  · intro h
    rw [h, comp_zero] at hn
    exact (comp_eq_zero_iff_of_mono _).mp hn
  · intro h
    rw [h, zero_comp] at hn
    exact (comp_eq_zero_iff_of_epi _).mp hn.symm

set_option backward.isDefEq.respectTransparency false in
/-- The scheme-theoretic vanishing ideal of a morphism between line bundles
commutes with pullback along any morphism. -/
theorem lineBundleMapZeroIdeal_comap (g : Y ⟶ X)
    (P L : InvertibleSheaf X) (φ : P.obj ⟶ L.obj) :
    (lineBundleMapZeroIdeal P L φ).comap g =
      lineBundleMapZeroIdeal ((InvertibleSheaf.pullback g).obj P)
        ((InvertibleSheaf.pullback g).obj L) ((Scheme.Modules.pullback g).map φ) := by
  apply eq_of_forall_le_ker_iff
  intro T v
  have h : (lineBundleMapZeroIdeal P L φ).comap g ≤ v.ker ↔
      lineBundleMapZeroIdeal P L φ ≤ (v ≫ g).ker := by
    rw [← map_bot v, le_map_iff_comap_le, ← comap_comp, ← le_map_iff_comap_le, map_bot]
  exact h.trans ((lineBundleMapZeroIdeal_le_ker_iff (v ≫ g) P L φ).trans
    ((pullback_comp_map_eq_zero_iff v g φ).trans
      (lineBundleMapZeroIdeal_le_ker_iff v ((InvertibleSheaf.pullback g).obj P)
        ((InvertibleSheaf.pullback g).obj L) ((Scheme.Modules.pullback g).map φ)).symm))

/-- Isomorphic morphisms between line bundles have the same zero scheme. -/
theorem lineBundleMapZeroIdeal_eq_of_iso {P L P' L' : InvertibleSheaf X}
    {φ : P.obj ⟶ L.obj} {φ' : P'.obj ⟶ L'.obj}
    (eP : P.obj ≅ P'.obj) (eL : L.obj ≅ L'.obj)
    (h : eP.hom ≫ φ' = φ ≫ eL.hom) :
    lineBundleMapZeroIdeal P L φ = lineBundleMapZeroIdeal P' L' φ' := by
  apply eq_of_forall_le_ker_iff
  intro T g
  rw [lineBundleMapZeroIdeal_le_ker_iff, lineBundleMapZeroIdeal_le_ker_iff]
  let F := Scheme.Modules.pullback g
  have heP : Epi (F.map eP.hom) := inferInstance
  have heL : Mono (F.map eL.hom) := inferInstance
  have h' : F.map eP.hom ≫ F.map φ' = F.map φ ≫ F.map eL.hom := by
    rw [← F.map_comp, ← F.map_comp, h]
  exact ((comp_eq_zero_iff_of_mono (F.map eL.hom)).symm.trans
    ((congrArg (· = 0) h'.symm).to_iff)).trans (comp_eq_zero_iff_of_epi (F.map eP.hom))

/-- The zero ideal of the canonical evaluation when the direct image is invertible. -/
def abelEvaluationZeroIdeal {S : Scheme.{u}} (f : X ⟶ S) (L : InvertibleSheaf X)
    (hN : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S
      ((pushforward f).obj L.obj)) : X.IdealSheafData :=
  let N : InvertibleSheaf S := ⟨(pushforward f).obj L.obj, hN⟩
  lineBundleMapZeroIdeal ((InvertibleSheaf.pullback f).obj N) L
    ((pullbackPushforwardAdjunction f).counit.app L.obj)

set_option backward.isDefEq.respectTransparency false in
/-- On a base change where the direct-image comparison is invertible, the
canonical evaluation ideal is the pullback of the old one. -/
theorem abelEvaluationZeroIdeal_comap_of_isIso {S T : Scheme.{u}}
    {f : X ⟶ S} {f' : Y ⟶ T} {q : T ⟶ S} {g : Y ⟶ X}
    (w : CommSq g f' f q) (L : InvertibleSheaf X)
    (hN : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S ((pushforward f).obj L.obj))
    (hN' : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T
      ((pushforward f').obj ((Scheme.Modules.pullback g).obj L.obj)))
    [IsIso ((Scheme.Modules.pushforwardBaseChange w).app L.obj)] :
    (abelEvaluationZeroIdeal f L hN).comap g =
      abelEvaluationZeroIdeal f' ((InvertibleSheaf.pullback g).obj L) hN' := by
  let N := (pushforward f).obj L.obj
  let γ := ((Scheme.Modules.pushforwardBaseChange w).app L.obj)
  let e := (Scheme.Modules.pullbackComp f' q).app N ≪≫
    (Scheme.Modules.pullbackCongr w.w.symm).app N ≪≫
    ((Scheme.Modules.pullbackComp g f).app N).symm
  let eP := e.symm ≪≫ (Scheme.Modules.pullback f').mapIso (asIso γ)
  have h := counit_comp_pullback_pushforwardBaseChange w L.obj
  unfold abelEvaluationZeroIdeal
  dsimp only
  refine (lineBundleMapZeroIdeal_comap g _ _ _).trans ?_
  apply lineBundleMapZeroIdeal_eq_of_iso eP (Iso.refl _)
  change eP.hom ≫ (pullbackPushforwardAdjunction f').counit.app
      ((Scheme.Modules.pullback g).obj L.obj) =
    (Scheme.Modules.pullback g).map ((pullbackPushforwardAdjunction f).counit.app L.obj) ≫
      𝟙 ((Scheme.Modules.pullback g).obj L.obj)
  have h' : (Scheme.Modules.pullback f').map γ ≫
      (pullbackPushforwardAdjunction f').counit.app ((Scheme.Modules.pullback g).obj L.obj) =
      e.hom ≫ (Scheme.Modules.pullback g).map
        ((pullbackPushforwardAdjunction f).counit.app L.obj) := h
  calc
    _ = e.inv ≫ ((Scheme.Modules.pullback f').map γ ≫
          (pullbackPushforwardAdjunction f').counit.app
            ((Scheme.Modules.pullback g).obj L.obj)) := Category.assoc _ _ _
    _ = (Scheme.Modules.pullback g).map ((pullbackPushforwardAdjunction f).counit.app L.obj) :=
      (congrArg (fun t ↦ e.inv ≫ t) h').trans (e.inv_hom_id_assoc _)
    _ = _ := (Category.comp_id _).symm

end

end GonalityDensity

#print axioms GonalityDensity.imageIdealSheaf_eq_bot_iff
#print axioms GonalityDensity.lineBundleMapZeroIdeal_le_ker_iff
#print axioms GonalityDensity.lineBundleMapZeroIdeal_comap
#print axioms GonalityDensity.lineBundleMapZeroIdeal_eq_of_iso
#print axioms GonalityDensity.abelEvaluationZeroIdeal_comap_of_isIso
