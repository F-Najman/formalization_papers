import DensityMordellLangSeesawClosed
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.Sections

/-! # Spreading a nonzero section of a trivial proper fibre -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

/-- A nowhere-vanishing global section of an invertible sheaf defines a trivialization. -/
theorem nonempty_iso_unit_of_nonvanishingLocus_eq_top
    {X : Scheme.{u}} (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (s : Γ(M, ⊤)) (h : M.nonvanishingLocus s = ⊤) :
    Nonempty (M ≅ 𝟙_ X.Modules) := by
  let f : 𝟙_ X.Modules ⟶ M := M.unitHomEquivTop.symm s
  have hIso : IsIso f := by
    apply Hom.isIso_iff_isIso_app.mpr
    intro U
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have h₀ : (⊤ : X.Opens) ≤ M.nonvanishingLocus s := h.ge
    have hu := (le_nonvanishingLocus_iff s (𝟙 (⊤ : X.Opens))).mp h₀ U U.leTop
    rw [Category.comp_id] at hu
    have hcmp : (fun r : Γ(X, U) ↦ (f.app U).hom r) =
        fun r ↦ r • M.presheaf.map U.leTop.op s :=
      funext (unitHomEquivTop_symm_val_app M s U)
    change Function.Bijective (fun r : Γ(X, U) ↦ (f.app U).hom r)
    rw [hcmp]
    exact hu
  exact ⟨(asIso f).symm⟩

/-- A nonzero section of a trivial line bundle on a proper integral scheme over a field is
nowhere vanishing. -/
theorem nonvanishingLocus_eq_top_of_trivial_of_ne_zero
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsIntegral X] [UniversallyClosed f] (M : InvertibleSheaf X)
    (hM : LineBundleClass.mk M = 1) (s : Γ(M.obj, ⊤)) (hs : s ≠ 0) :
    M.obj.nonvanishingLocus s = ⊤ := by
  obtain ⟨e⟩ := LineBundleClass.mk_eq_one_iff.mp hM
  have hr : e.hom.app ⊤ s ≠ 0 := by
    intro h₀
    apply hs
    exact (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).injective (h₀.trans (map_zero _).symm)
  let r : Γ(X, ⊤) := e.hom.app ⊤ s
  let := (isField_of_universallyClosed k f).toField
  have hr' : r ≠ 0 := hr
  have hu : IsUnit r := isUnit_iff_ne_zero.mpr hr'
  calc
    M.obj.nonvanishingLocus s = (𝟙_ X.Modules).nonvanishingLocus (e.hom.app ⊤ s) :=
      (nonvanishingLocus_hom_app e s).symm
    _ = X.basicOpen r := nonvanishingLocus_unit r
    _ = ⊤ := X.basicOpen_of_isUnit hu

/-- A global section whose restriction to a trivial fibre is nonzero trivializes the line
bundle over the inverse image of an open neighbourhood of the base point. -/
theorem exists_open_trivialization_of_nonzero_section_on_fibre
    {k : Type u} [Field k] {X Z F : Scheme.{u}} (q : X ⟶ Z) [UniversallyClosed q]
    (z : Z) (i : F ⟶ X) (v : F ⟶ Spec (.of k)) [IsIntegral F] [UniversallyClosed v]
    (hF : Set.range i = q ⁻¹' {z}) (M : InvertibleSheaf X)
    (hTriv : LineBundleClass.mk ((InvertibleSheaf.pullback i).obj M) = 1)
    (s : Γ(M.obj, ⊤)) (hs : i.pullbackSections M.obj ⊤ s ≠ 0) :
    ∃ U : Z.Opens, z ∈ U ∧ Nonempty (((Scheme.Modules.pullback (q ⁻¹ᵁ U).ι).obj M.obj) ≅
      𝟙_ ((q ⁻¹ᵁ U : X.Opens) : Scheme).Modules) := by
  let N := M.obj.nonvanishingLocus s
  have ht := nonvanishingLocus_eq_top_of_trivial_of_ne_zero v ((InvertibleSheaf.pullback i).obj M)
    hTriv (i.pullbackSections M.obj ⊤ s) hs
  have ht' : i ⁻¹ᵁ N = ⊤ := by
    change ((Scheme.Modules.pullback i).obj M.obj).nonvanishingLocus (i.pullbackSections M.obj ⊤ s) =
      ⊤ at ht
    rwa [Scheme.Hom.nonvanishingLocus_pullbackSections] at ht
  have hImage : Set.range i ⊆ (N : Set X) := by
    rintro _ ⟨t, rfl⟩
    change t ∈ i ⁻¹ᵁ N
    rw [ht']
    trivial
  let U : Z.Opens := ⟨(q '' (N : Set X)ᶜ)ᶜ,
    (q.isClosedMap _ N.isOpen.isClosed_compl).isOpen_compl⟩
  have hz : z ∈ U := by
    rintro ⟨x, hx, rfl⟩
    apply hx
    apply hImage
    rw [hF]
    rfl
  have hU : q ⁻¹ᵁ U ≤ N := by
    intro x hx
    by_contra hx'
    exact hx ⟨x, hx', rfl⟩
  let j := (q ⁻¹ᵁ U).ι
  have htop : j ⁻¹ᵁ N = ⊤ := top_unique (fun x _ ↦ hU x.2)
  have hj : ((Scheme.Modules.pullback j).obj M.obj).nonvanishingLocus
      (j.pullbackSections M.obj ⊤ s) = ⊤ := by
    rwa [Scheme.Hom.nonvanishingLocus_pullbackSections]
  exact ⟨U, hz, nonempty_iso_unit_of_nonvanishingLocus_eq_top _ _ hj⟩

#print axioms nonempty_iso_unit_of_nonvanishingLocus_eq_top
#print axioms exists_open_trivialization_of_nonzero_section_on_fibre

end
end GonalityDensity
