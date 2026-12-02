import DensityCubeCechBaseChangeComponents
import DensityCubeCechLowDegree
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-! # Recovering genuine sections from surviving Čech cocycles -/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace TensorProduct
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped ChangeOfRings Matrix

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {ι : Type u} (U : ι → X.Opens) (M : X.Modules)

local notation "P" => (sectionsBasePresheafFunctor R).obj M
local notation "C" => (cechComplexFunctor U).obj (P)

/-- A degree-zero cocycle on an actual cover is the restriction family of a global section. -/
theorem exists_section_of_cechZeroCocycle (hCover : ⨆ a, U a = ⊤)
    (c : (C).X 0) (hc : ((C).d 0 1).hom c = 0) :
    ∃ s : Γ(M, ⊤), ∀ a, M.presheaf.map (U a).leTop.op s = cechZeroComponent U (P) c a := by
  let e (a : ι) : Γ(M, U a) := cechZeroComponent U (P) c a
  have hCompat (a b : ι) :
      M.presheaf.map (homOfLE (inf_le_left : U a ⊓ U b ≤ U a)).op (e a) =
        M.presheaf.map (homOfLE (inf_le_right : U a ⊓ U b ≤ U b)).op (e b) := by
    have h := cechOneComponent_d U (P) c a b
    have h₀ : cechOneComponent U (P) (0 : (C).X 1) a b = 0 := by
      unfold cechOneComponent cechTupleComponent
      exact map_zero _
    rw [hc, h₀] at h
    exact (sub_eq_zero.mp h.symm).symm
  let N : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  have hCompat' : TopCat.Presheaf.IsCompatible N.obj U e := fun a b ↦ hCompat a b
  obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing' N U ⊤
    (fun a ↦ (U a).leTop) hCover.symm.le e hCompat'
  exact ⟨s, hs⟩

variable {S : Type u} [CommRing S] [Algebra R S]
    {Y : Scheme.{u}} [Y.Over (Spec (.of S))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R)) (Spec.algebraMap R S))
    [M.IsQuasicoherent] [Finite ι]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))

include H hU in
set_option maxHeartbeats 1600000 in
/-- If a degree-zero Čech cocycle survives scalar extension, the corresponding global section
has a nonzero actual pullback to the scheme-theoretic base change. -/
theorem exists_nonzero_pullbackSection_of_cechZeroSurvives
    (hCover : ⨆ a, U a = ⊤) (c : (C).X 0) (hc : ((C).d 0 1).hom c = 0)
    (hSurvives : ((1 : S) ⊗ₜ[R, algebraMap R S] c :
      (ModuleCat.extendScalars (algebraMap R S)).obj ((C).X 0)) ≠ 0) :
    ∃ s : Γ(M, ⊤), g.pullbackSections M ⊤ s ≠ 0 := by
  obtain ⟨σ, hσ⟩ := exists_section_of_cechZeroCocycle U M hCover c hc
  refine ⟨σ, ?_⟩
  intro hzero
  let E := cechComplexBaseChangeIso H U M hU
  let c' := (E.hom.f 0).hom ((1 : S) ⊗ₜ[R, algebraMap R S] c)
  have hc' : c' ≠ 0 := by
    have hInj := (ModuleCat.mono_iff_injective (E.hom.f 0)).mp inferInstance
    exact fun h ↦ hSurvives (hInj (h.trans (map_zero _).symm))
  apply hc'
  let Q := (sectionsBasePresheafFunctor S).obj ((Scheme.Modules.pullback g).obj M)
  apply cechTupleComponent_ext (fun i ↦ g ⁻¹ᵁ U i) Q
  intro t
  let a := t 0
  let V := U a
  let W := ∏ᶜ fun j ↦ g ⁻¹ᵁ U (t j)
  have hW : W ≤ g ⁻¹ᵁ V := leOfHom (Pi.π _ 0)
  have ht : t = ![a] := by funext i; fin_cases i; rfl
  have relation (v : Fin 1 → ι) (hv : v = ![a]) (hV : ∀ j, V ≤ U (v j)) :
      cechTupleComponent U (P) v V hV c = cechZeroComponent U (P) c a := by
    subst hv
    rfl
  have hV (j : Fin 1) : V ≤ U (t j) := by fin_cases j; exact le_rfl
  have hBC := cechTupleComponent_baseChange_tmul H M U hU 0 t V hV W hW 1 c
  change cechTupleComponent (fun i ↦ g ⁻¹ᵁ U i) Q t W _ c' = _
  refine hBC.trans ?_
  rw [scalePresheaf_one, relation t ht hV, ← hσ]
  have h₁ := g.pullbackSectionsLE_map M ⊤ W (hV := by simp) (U a).leTop hW σ
  have h₂ := g.presheaf_map_pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge
    W.leTop σ
  rw [g.pullbackSectionsLE_top, hzero, map_zero] at h₂
  have h₃ : g.pullbackSectionsLE M V W hW (M.presheaf.map (U a).leTop.op σ) = 0 :=
    h₁.trans h₂.symm
  rw [h₃, cechTupleComponent]
  exact (map_zero _).symm

#print axioms exists_section_of_cechZeroCocycle
#print axioms exists_nonzero_pullbackSection_of_cechZeroSurvives

end
end GonalityDensity
