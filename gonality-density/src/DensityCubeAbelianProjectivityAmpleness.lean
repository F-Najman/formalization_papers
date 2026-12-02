import TauCeti.AlgebraicGeometry.LineBundle.Ample

/-! # An ampleness criterion for a family of sections with one pullback class -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{u}} [CompactSpace X]
  {I : Type u} (a : I → (X ⟶ Y)) (i₀ : I) (L : InvertibleSheaf Y)

/-- If the pullbacks of one section have affine nonvanishing neighbourhoods covering the
closed points and all pulling-back maps give the same line-bundle class, that class is ample.

For the algebraic group projectivity argument, the pulling-back maps can be the
sections of the product over the rational points of the affine-space parameter. -/
theorem isAmple_pullback_of_affine_nonvanishing_family
    (s : Γ(L.obj, ⊤))
    (hClass : ∀ i, LineBundleClass.pullback (a i) (LineBundleClass.mk L) =
      LineBundleClass.pullback (a i₀) (LineBundleClass.mk L))
    (hOpen : ∀ x : X, IsClosed {x} →
      ∃ i : I, x ∈ (a i) ⁻¹ᵁ L.obj.nonvanishingLocus s ∧
        IsAffineOpen ((a i) ⁻¹ᵁ L.obj.nonvanishingLocus s)) :
    (LineBundleClass.pullback (a i₀) (LineBundleClass.mk L)).IsAmple := by
  have hInv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y L.obj := L.property
  let L₀ := (InvertibleSheaf.pullback (a i₀)).obj L
  rw [LineBundleClass.pullback_mk]
  refine (LineBundleClass.isAmple_iff_forall_isClosed_singleton (LineBundleClass.mk L₀)).mpr ?_
  intro x hx
  obtain ⟨i, hMem, hAff⟩ := hOpen x hx
  let M := (InvertibleSheaf.pullback (a i)).obj L
  have hL : LineBundleClass.mk M = LineBundleClass.mk L₀ := by
    simpa only [LineBundleClass.pullback_mk] using hClass i
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hL
  let s' : Γ(M.obj, ⊤) :=
    (a i).pullbackSectionsLE L.obj ⊤ ⊤ (a i).preimage_top.ge s
  let t : Γ(L₀.obj, ⊤) := e.hom.app ⊤ s'
  have ht : L₀.obj.nonvanishingLocus t = (a i) ⁻¹ᵁ L.obj.nonvanishingLocus s := by
    have h₀ := Scheme.Modules.nonvanishingLocus_hom_app e s'
    have h₁ := (a i).nonvanishingLocus_pullbackSectionsLE
      ((a i).preimage_top.ge : ⊤ ≤ (a i) ⁻¹ᵁ ⊤) s
    exact h₀.trans (h₁.trans (top_inf_eq _))
  exact ⟨1, Nat.one_pos, L₀, (pow_one _).symm, t, ht.symm ▸ hMem, ht.symm ▸ hAff⟩

#print axioms isAmple_pullback_of_affine_nonvanishing_family

end
end GonalityDensity
