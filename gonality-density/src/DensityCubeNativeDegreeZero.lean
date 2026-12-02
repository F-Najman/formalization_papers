import DensityCubeCechSectionLift
import DensityCubeUnitCechPullback
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-! # Injective restriction of degree-zero Čech cohomology on a rational face -/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

private theorem mono_homologyMap_natZero_of_kernels
    {k : Type u} [Field k] {K L : CochainComplex (ModuleCat.{u} k) ℕ} (φ : K ⟶ L)
    (h : ∀ z : K.X 0, (K.d 0 1).hom z = 0 → (φ.f 0).hom z = 0 → z = 0) :
    Mono (HomologicalComplex.homologyMap φ 0) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  change (HomologicalComplex.homologyMap φ 0).hom x = 0 at hx
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 0)).mp inferInstance x
  have hπ : (L.homologyπ 0).hom ((HomologicalComplex.cyclesMap φ 0).hom z) = 0 := by
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyπ_naturality,
      ModuleCat.comp_apply, hx]
  have hz : (HomologicalComplex.cyclesMap φ 0).hom z = 0 :=
    (ModuleCat.mono_iff_injective (L.homologyπ 0)).mp inferInstance (hπ.trans (map_zero _).symm)
  have hz₀ : (φ.f 0).hom ((K.iCycles 0).hom z) = 0 := by
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply, hz, map_zero]
  have hd : (K.d 0 1).hom ((K.iCycles 0).hom z) = 0 := by
    rw [← ModuleCat.comp_apply, K.iCycles_d]
    rfl
  have kzero : z = 0 := (ModuleCat.mono_iff_injective (K.iCycles 0)).mp inferInstance
    ((h _ hd hz₀).trans (map_zero _).symm)
  rw [kzero, map_zero]

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [IsIntegral X] [UniversallyClosed (X ↘ Spec (.of k))]
    (g : Y ⟶ X) (hg : g ≫ (X ↘ Spec (.of k)) = Y ↘ Spec (.of k))
    (y : Spec (.of k) ⟶ Y) (hy : y ≫ (Y ↘ Spec (.of k)) = 𝟙 _)
    {ι : Type u} (U : ι → X.Opens) (hCover : ⨆ a, U a = ⊤)

local notation "P" => (sectionsBasePresheafFunctor k).obj (𝟙_ X.Modules)
local notation "Q" => (sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)
local notation "V" => fun i ↦ g ⁻¹ᵁ U i

include hg hy in
private theorem injective_appTop_of_rational_source : Function.Injective g.appTop := by
  let f := X ↘ Spec (.of k)
  have hf : (y ≫ g) ≫ f = 𝟙 _ := by rw [Category.assoc, hg, hy]
  have hSurj := (TauCeti.AlgebraicGeometry.appTop_bijective_of_section hf).surjective
  intro a b hab
  obtain ⟨r, rfl⟩ := hSurj a
  obtain ⟨s, rfl⟩ := hSurj b
  have hEq (t : Γ(Spec (.of k), ⊤)) : y.appTop (g.appTop (f.appTop t)) = t := by
    have he := congrArg Scheme.Hom.appTop hf
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at he
    exact ConcreteCategory.congr_hom he t
  exact congrArg f.appTop ((hEq r).symm.trans ((congrArg y.appTop hab).trans (hEq s)))

include hCover hy in
set_option maxHeartbeats 3300000 in
/-- Restriction along a morphism whose source has a rational point is injective on degree-zero
structure-sheaf Čech cohomology if the target is proper integral over the field. -/
theorem mono_homologyMap_fullCubeUnitCechPullback_natZero :
    Mono (HomologicalComplex.homologyMap (fullCubeUnitCechPullback g hg U) 0) := by
  apply mono_homologyMap_natZero_of_kernels
  intro c hc hZero
  obtain ⟨σ, hσ⟩ := exists_section_of_cechZeroCocycle U (𝟙_ X.Modules) hCover c hc
  have hPres (a : ι) :
      Y.presheaf.map (g ⁻¹ᵁ U a).leTop.op (g.appTop σ) = 0 := by
    have h₁ := cechTupleComponent_fullCubeUnitCechPullback g hg U 0 ![a] (U a)
      (fun i ↦ by fin_cases i; exact le_rfl) (g ⁻¹ᵁ U a) le_rfl c
    rw [hZero] at h₁
    have hz : cechTupleComponent (V) (Q) ![a] (g ⁻¹ᵁ U a)
        (fun i ↦ by fin_cases i; exact le_rfl) 0 = 0 := by
      unfold cechTupleComponent
      exact map_zero _
    have hf : (g.appLE (U a) (g ⁻¹ᵁ U a) le_rfl).hom (cechZeroComponent U (P) c a) = 0 :=
      h₁.symm.trans hz
    rw [← hσ a] at hf
    have hT : g.appLE ⊤ (g ⁻¹ᵁ U a) (by simp) σ = 0 := by
      have hNat := g.map_appLE (le_rfl : g ⁻¹ᵁ U a ≤ g ⁻¹ᵁ U a) (U a).leTop.op
      exact (ConcreteCategory.congr_hom hNat σ).symm.trans hf
    have hNat := g.appLE_map g.preimage_top.ge (g ⁻¹ᵁ U a).leTop.op
    have hTop : g.appLE ⊤ ⊤ g.preimage_top.ge = g.appTop := g.appLE_eq_app
    rw [hTop] at hNat
    exact (ConcreteCategory.congr_hom hNat σ).trans hT
  have hCov : ⨆ a, g ⁻¹ᵁ U a = ⊤ := by
    rw [← g.preimage_iSup, hCover, g.preimage_top]
  have hz : g.appTop σ = 0 := by
    apply TopCat.Sheaf.eq_of_locally_eq' Y.sheaf (V) ⊤ (fun a ↦ (g ⁻¹ᵁ U a).leTop) hCov.ge
    intro a
    exact (hPres a).trans (map_zero _).symm
  have hσ₀ : σ = 0 := injective_appTop_of_rational_source g hg y hy (hz.trans (map_zero _).symm)
  apply cechTupleComponent_ext U (P)
  intro t
  let a := t 0
  let W := ∏ᶜ fun j ↦ U (t j)
  have hW : W ≤ U a := leOfHom (Pi.π _ 0)
  have ht : t = ![a] := by funext j; fin_cases j; rfl
  have hRel (v : Fin 1 → ι) (hv : v = ![a]) (hW' : ∀ j, W ≤ U (v j)) :
      cechTupleComponent U (P) v W hW' c =
        ((P).map (homOfLE hW).op).hom (cechZeroComponent U (P) c a) := by
    subst hv
    exact (cechTupleComponent_restrict U (P) ![a]
      (fun j ↦ by fin_cases j; exact le_rfl) hW c).symm
  rw [hRel t ht _, ← hσ, hσ₀]
  simp only [map_zero]
  exact (map_zero _).symm

#print axioms mono_homologyMap_fullCubeUnitCechPullback_natZero

end
end GonalityDensity
