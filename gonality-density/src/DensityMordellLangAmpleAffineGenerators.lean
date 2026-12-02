import DensityMordellLangGeneratingSectionRatios
import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.TwistedSections
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic

/-!
# Affine coordinates from sections of an ample power

A common ample power gives finitely many affine nonvanishing charts.
A regular function on each such chart can be extended as a section
after multiplying by a sufficiently high power of the denominator.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Opposite MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

variable {X : Scheme.{u}}

/-- The standard power section viewed in the corresponding invertible sheaf. -/
def linePowerSection (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (r : ℕ) :
    Γ((TauCeti.tensorPow L r).obj, ⊤) :=
  (eqToIso (InvertibleSheaf.tensorPow_obj L r)).inv.app ⊤ (tensorPowSection s r)

theorem nonvanishingLocus_linePowerSection (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
    {r : ℕ} (hr : 0 < r) :
    (TauCeti.tensorPow L r).obj.nonvanishingLocus (linePowerSection L s r) =
      L.obj.nonvanishingLocus s := by
  exact (nonvanishingLocus_hom_app (eqToIso (InvertibleSheaf.tensorPow_obj L r)).symm
    (tensorPowSection s r)).trans (nonvanishingLocus_tensorPowSection s hr)

set_option backward.isDefEq.respectTransparency false in
/-- Some common positive power of an ample class gives a finite cover by affine
nonvanishing loci of sections. -/
theorem exists_finset_affine_cover_of_ample (L : InvertibleSheaf X)
    (hL : (LineBundleClass.mk L).IsAmple) :
    ∃ (r : ℕ) (_ : 0 < r) (T : Finset Γ((TauCeti.tensorPow L r).obj, ⊤)),
      (∀ t ∈ T, IsAffineOpen ((TauCeti.tensorPow L r).obj.nonvanishingLocus t)) ∧
      (⨆ t : T, (TauCeti.tensorPow L r).obj.nonvanishingLocus t.val) = ⊤ := by
  classical
  obtain ⟨r, hr, h⟩ := L.exists_common_power_nonvanishing_cover hL
  choose s hs hA using h
  let t (x : X) : Γ((TauCeti.tensorPow L r).obj, ⊤) :=
    (eqToIso (InvertibleSheaf.tensorPow_obj L r)).inv.app ⊤ (s x)
  let U (x : X) : X.Opens := (TauCeti.tensorPow L r).obj.nonvanishingLocus (t x)
  have hEq (x : X) : U x = (TauCeti.tensorPow L.obj r).nonvanishingLocus (s x) :=
    nonvanishingLocus_hom_app (eqToIso (InvertibleSheaf.tensorPow_obj L r)).symm (s x)
  have hc : (Set.univ : Set X) ⊆ ⋃ x : X, (U x : Set X) := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, (hEq x).symm ▸ hs x⟩
  have : CompactSpace X := hL.compactSpace
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => (U x : Set X)) (fun x => (U x).isOpen) hc
  let T := F.image t
  refine ⟨r, hr, T, ?_, le_antisymm le_top ?_⟩
  · intro w hw
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
    change IsAffineOpen (U x)
    rw [hEq]
    exact hA x
  · intro x _
    have hx := hF (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    exact Opens.mem_iSup.mpr ⟨⟨t y, Finset.mem_image_of_mem _ hy⟩, hxy⟩

/-- Regular functions on a nonvanishing chart are ratios of global power
sections with a fixed powered denominator for every sufficiently high power. -/
theorem eventually_exists_sectionRatio_eq [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
    (a : Γ(X, L.obj.nonvanishingLocus s)) :
    ∀ᶠ r in Filter.atTop, ∀ hr : 0 < r,
      ∃ t : Γ((TauCeti.tensorPow L r).obj, ⊤),
        sectionRatio (TauCeti.tensorPow L r) (linePowerSection L s r) t
          (by rw [nonvanishingLocus_linePowerSection L s hr]) = a := by
  let U := L.obj.nonvanishingLocus s
  let j : U ⟶ ⊤ := homOfLE le_top
  have hCo : IsCompact ((⊤ : X.Opens) : Set X) := by simpa using (isCompact_univ : IsCompact (Set.univ : Set X))
  have hQS : IsQuasiSeparated ((⊤ : X.Opens) : Set X) := by simpa using
    (isQuasiSeparated_univ : IsQuasiSeparated (Set.univ : Set X))
  filter_upwards [eventually_exists_map_eq_tmulRight_tensorPowSection
    (𝟙_ X.Modules) hCo hQS s a] with r h hr
  obtain ⟨t, ht⟩ := h
  let K := TauCeti.tensorPow L r
  let V := TauCeti.tensorPow L.obj r
  let f : (𝟙_ X.Modules) ⊗ V ≅ K.obj := λ_ V ≪≫ (eqToIso (InvertibleSheaf.tensorPow_obj L r)).symm
  refine ⟨f.hom.app ⊤ t, (eq_sectionRatio K _ a ?_).symm⟩
  have h₀ : K.obj.presheaf.map j.op (f.hom.app ⊤ t) = f.hom.app U
      (((𝟙_ X.Modules) ⊗ V).presheaf.map j.op t) :=
    (f.hom.mapPresheaf.naturality_apply j.op t).symm
  have h₁ : K.obj.presheaf.map j.op (linePowerSection L s r) =
      (eqToIso (InvertibleSheaf.tensorPow_obj L r)).inv.app U
        (tensorPowSection (L.obj.presheaf.map j.op s) r) := by
    rw [linePowerSection, ← map_tensorPowSection]
    exact ((eqToIso (InvertibleSheaf.tensorPow_obj L r)).inv.mapPresheaf.naturality_apply j.op _).symm
  rw [h₀, ht, h₁]
  simp only [f, Iso.trans_hom, Hom.comp_app, ConcreteCategory.comp_apply,
    leftUnitor_hom_app_tmulRight]
  rw [Hom.app_smul]
  rfl

end
end GonalityDensity

#print axioms GonalityDensity.exists_finset_affine_cover_of_ample
#print axioms GonalityDensity.eventually_exists_sectionRatio_eq
