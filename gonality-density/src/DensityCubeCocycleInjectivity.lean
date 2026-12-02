import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-! # From a two-face cocycle criterion to cohomology injectivity -/

open CategoryTheory Limits

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [Ring R]

private theorem exists_boundary_of_cycle_homology_zero
    (L : CochainComplex (ModuleCat.{u} R) ℕ) (z : L.cycles 1)
    (hz : (L.homologyπ 1).hom z = 0) :
    ∃ y : L.X 0, (L.d 0 1).hom y = (L.iCycles 1).hom z := by
  let S := ShortComplex.mk (L.toCycles 0 1) (L.homologyπ 1) (L.toCycles_comp_homologyπ 0 1)
  have hExact : S.Exact := S.exact_of_g_is_cokernel (L.homologyIsCokernel (i := 0) (j := 1) (by
    exact (ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl)))
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff S).mp hExact z hz
  refine ⟨y, ?_⟩
  simpa only [S, ← ModuleCat.comp_apply, L.toCycles_i] using
    congrArg (fun w ↦ (L.iCycles 1).hom w) hy

private theorem homologyπ_eq_zero_of_iCycles_eq_boundary
    (K : CochainComplex (ModuleCat.{u} R) ℕ) (z : K.cycles 1) (y : K.X 0)
    (h : (K.d 0 1).hom y = (K.iCycles 1).hom z) : (K.homologyπ 1).hom z = 0 := by
  have hz : (K.toCycles 0 1).hom y = z := by
    apply (ModuleCat.mono_iff_injective (K.iCycles 1)).mp inferInstance
    change (K.iCycles 1).hom ((K.toCycles 0 1).hom y) = (K.iCycles 1).hom z
    rwa [← ModuleCat.comp_apply, K.toCycles_i]
  rw [← hz, ← ModuleCat.comp_apply, K.toCycles_comp_homologyπ]
  rfl

private theorem exists_mapped_boundary_of_homologyMap_zero
    {K L : CochainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ L) (z : K.cycles 1)
    (h : (HomologicalComplex.homologyMap φ 1).hom ((K.homologyπ 1).hom z) = 0) :
    ∃ y : L.X 0, (L.d 0 1).hom y = (φ.f 1).hom ((K.iCycles 1).hom z) := by
  have hπ : (L.homologyπ 1).hom ((HomologicalComplex.cyclesMap φ 1).hom z) = 0 := by
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyπ_naturality,
      ModuleCat.comp_apply, h]
  obtain ⟨y, hy⟩ := exists_boundary_of_cycle_homology_zero L _ hπ
  refine ⟨y, ?_⟩
  rw [hy, ← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply]

/-- If a degree-one cocycle whose restrictions to both faces are coboundaries is itself
a coboundary, then the map to the two faces is injective on degree-one cohomology. -/
theorem mono_homologyMap_biprodLift_one_of_coboundary
    {K X Y : CochainComplex (ModuleCat.{u} R) ℕ} [HasBinaryBiproduct X Y] (f : K ⟶ X) (g : K ⟶ Y)
    (h : ∀ x : K.X 1, (K.d 1 2).hom x = 0 →
      (∃ a : X.X 0, (X.d 0 1).hom a = (f.f 1).hom x) →
      (∃ b : Y.X 0, (Y.d 0 1).hom b = (g.f 1).hom x) →
      ∃ c : K.X 0, (K.d 0 1).hom c = x) :
    Mono (HomologicalComplex.homologyMap (biprod.lift f g) 1) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  change (HomologicalComplex.homologyMap (biprod.lift f g) 1).hom x = 0 at hx
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 1)).mp inferInstance x
  have hx₁ : (HomologicalComplex.homologyMap f 1).hom ((K.homologyπ 1).hom z) = 0 := by
    rw [← biprod.lift_fst f g, HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply, hx,
      map_zero]
  have hx₂ : (HomologicalComplex.homologyMap g 1).hom ((K.homologyπ 1).hom z) = 0 := by
    rw [← biprod.lift_snd f g, HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply, hx,
      map_zero]
  have hdz : (K.d 1 2).hom ((K.iCycles 1).hom z) = 0 := by
    rw [← ModuleCat.comp_apply, K.iCycles_d]
    rfl
  obtain ⟨c, hc⟩ := h _ hdz (exists_mapped_boundary_of_homologyMap_zero f z hx₁)
    (exists_mapped_boundary_of_homologyMap_zero g z hx₂)
  exact homologyπ_eq_zero_of_iCycles_eq_boundary K z c hc

#print axioms mono_homologyMap_biprodLift_one_of_coboundary

end
end GonalityDensity
