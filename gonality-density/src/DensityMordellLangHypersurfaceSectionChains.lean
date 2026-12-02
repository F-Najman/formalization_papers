import DensityMordellLangHypersurfaceCartierChains
import DensityMordellLangCartierSectionSupport
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open Set

namespace GonalityDensity
universe u
noncomputable section

variable {k : Type u} [Field k] [Infinite k] {N : ℕ}
local notation "S" => Spec (CommRingCat.of k)
local notation "P" => Proj (homogeneousSubmodule k (Fin (N + 1) → k))

/-- The projective section of an actual homogeneous form restricted to a factor. -/
def restrictedHomogeneousFormSection {X : Scheme.{u}} (e : X ⟶ P) {b : ℕ}
    (F : homogeneousSubmodule k (Fin (N + 1) → k) b) :
    Γ(((InvertibleSheaf.pullback e).obj (projectiveTwistingLine k N b)).obj, ⊤) := by
  let H := homogeneousSubmodule k (Fin (N + 1) → k)
  let W := (projectiveTwistingLine k N b).obj
  have hTop : (⊤ : X.Opens) ≤ e ⁻¹ᵁ (⊤ : (P).Opens) := by simp
  change Γ((Scheme.Modules.pullback e).obj W, ⊤)
  exact e.pullbackSectionsLE W ⊤ ⊤ hTop (Proj.toTwistingSheaf H (rfl : (b : ℤ) = b) ⊤ F)

set_option backward.isDefEq.respectTransparency false in
/-- The nonvanishing locus of a restricted homogeneous form is the
inverse image of the corresponding projective basic open. -/
theorem nonvanishingLocus_restrictedHomogeneousFormSection {X : Scheme.{u}} (e : X ⟶ P) {b : ℕ}
    (F : homogeneousSubmodule k (Fin (N + 1) → k) b) :
    (((InvertibleSheaf.pullback e).obj (projectiveTwistingLine k N b)).obj.nonvanishingLocus
      (restrictedHomogeneousFormSection e F)) =
        e ⁻¹ᵁ (Proj.basicOpen (homogeneousSubmodule k (Fin (N + 1) → k)) F.val) := by
  let V := Fin (N + 1) → k
  let f := _root_.SymmetricAlgebra.ι k V
  have hCover : (⨆ c : V, Proj.basicOpen (homogeneousSubmodule k V) (f c)) = ⊤ :=
    iSup_basicOpen_ι_eq_top k V id (by simp)
  have hLin : ∀ c : V, f c ∈ homogeneousSubmodule k V 1 := ι_mem_homogeneousSubmodule k V
  let H := homogeneousSubmodule k V
  let W := (projectiveTwistingLine k N b).obj
  have hTop : (⊤ : X.Opens) ≤ e ⁻¹ᵁ (⊤ : (P).Opens) := by simp
  let s := Proj.toTwistingSheaf H (rfl : (b : ℤ) = b) ⊤ F
  change ((Scheme.Modules.pullback e).obj W).nonvanishingLocus
    (e.pullbackSectionsLE W ⊤ ⊤ hTop s) = _
  rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]
  change e ⁻¹ᵁ ((Proj.twistingSheaf H (b : ℤ)).nonvanishingLocus
    (Proj.toTwistingSheaf H (rfl : (b : ℤ) = b) ⊤ F)) = _
  rw [Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf f hLin hCover]

set_option backward.isDefEq.respectTransparency false in
/-- A closed component of the vanishing locus of a nonzero homogeneous section
has a reduced projective model with a bounded chain of linear Cartier sections. -/
theorem projective_cartierCutChain_of_hypersurface_section
    (X : Over S) [IsIntegral X.left]
    (e : X.left ⟶ P) [IsClosedImmersion e]
    (he : e ≫ projToSpec k (Fin (N + 1) → k) = X.hom)
    (d b cap : ℕ) (hDim : topologicalKrullDim X.left ≤ ((d + 1 : ℕ) : WithBot ℕ∞))
    (s : Γ(((InvertibleSheaf.pullback e).obj (projectiveTwistingLine k N b)).obj, ⊤))
    (hs : s ≠ 0) (Z : Closeds X.left)
    (hZ : (Z : Set X.left) ⊆
      (((InvertibleSheaf.pullback e).obj (projectiveTwistingLine k N b)).obj.nonvanishingLocus s :
        Set X.left)ᶜ)
    (hCap : CartierCutChainDegreeBound (d + 1) X
      (LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))) cap) :
    ∃ (Y : Over S) (f : Y.left ⟶ X.left), IsClosedImmersion f ∧
      IsReduced Y.left ∧ f ≫ X.hom = Y.hom ∧ Set.range f = (Z : Set X.left) ∧
      CartierCutChainDegreeBound d Y
        (LineBundleClass.pullback f
          (LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))))
        (b * cap) := by
  let L := (InvertibleSheaf.pullback e).obj (projectiveTwistingLine k N b)
  obtain ⟨I, hI, hClass, hS⟩ := exists_effectiveCartier_containing_sectionZeros L s hs
  have hc : LineBundleClass.mk L =
      (LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))) ^ b := by
    rw [← LineBundleClass.pullback_mk, mk_projectiveTwistingLine,
      LineBundleClass.pullback_zpow, zpow_natCast]
  rw [hc] at hClass
  let Z' : Closeds I.subscheme := ⟨I.subschemeι ⁻¹' (Z : Set X.left),
    Z.isClosed.preimage I.subschemeι.continuous⟩
  let J := Scheme.IdealSheafData.vanishingIdeal Z'
  let Y := Over.mk (J.subschemeι ≫ I.subschemeι ≫ X.hom)
  let f := J.subschemeι ≫ I.subschemeι
  refine ⟨Y, f, inferInstanceAs (IsClosedImmersion (J.subschemeι ≫ I.subschemeι)),
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal Z',
    by simp only [f, Y, Category.assoc]; rfl, ?_, ?_⟩
  · have hJ : Set.range J.subschemeι = (Z' : Set I.subscheme) := by
      rw [J.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    change Set.range (I.subschemeι ∘ J.subschemeι) = _
    rw [Set.range_comp, hJ]
    exact Set.image_preimage_eq_of_subset (by rw [I.range_subschemeι]; exact hZ.trans hS)
  · rw [← LineBundleClass.pullback_comp]
    exact projective_cartierCutChain_of_hypersurface_component X e he d b cap hDim I hI J hClass hCap


set_option backward.isDefEq.respectTransparency false in
/-- The projective closure of a set cut out on an affine chart by a homogeneous
form inherits the projective degree budget when its restricted section is nonzero. -/
theorem projective_cartierCutChain_of_homogeneous_form_closure
    (X : Over S) [IsIntegral X.left]
    (e : X.left ⟶ P) [IsClosedImmersion e]
    (he : e ≫ projToSpec k (Fin (N + 1) → k) = X.hom)
    (d b cap : ℕ) (hDim : topologicalKrullDim X.left ≤ ((d + 1 : ℕ) : WithBot ℕ∞))
    (F : homogeneousSubmodule k (Fin (N + 1) → k) b)
    (hF : ∃ x : X.left, e x ∈ Proj.basicOpen (homogeneousSubmodule k (Fin (N + 1) → k)) F.val)
    (A : Set X.left)
    (hA : ∀ x ∈ A, e x ∉ Proj.basicOpen (homogeneousSubmodule k (Fin (N + 1) → k)) F.val)
    (hCap : CartierCutChainDegreeBound (d + 1) X
      (LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))) cap) :
    ∃ (Y : Over S) (f : Y.left ⟶ X.left), IsClosedImmersion f ∧
      IsReduced Y.left ∧ f ≫ X.hom = Y.hom ∧ Set.range f = closure A ∧
      CartierCutChainDegreeBound d Y
        (LineBundleClass.pullback f
          (LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))))
        (b * cap) := by
  have h₀ : restrictedHomogeneousFormSection e F ≠ 0 := by
    obtain ⟨x, hx⟩ := hF
    intro h
    have hh := nonvanishingLocus_restrictedHomogeneousFormSection e F
    rw [h, Scheme.Modules.nonvanishingLocus_zero] at hh
    exact (show x ∈ (⊥ : X.left.Opens) from hh.symm ▸ hx).elim
  apply projective_cartierCutChain_of_hypersurface_section X e he d b cap hDim
    (restrictedHomogeneousFormSection e F) h₀ ⟨closure A, isClosed_closure⟩ _ hCap
  rw [nonvanishingLocus_restrictedHomogeneousFormSection]
  exact closure_minimal hA (TopologicalSpace.Opens.isOpen _).isClosed_compl

end
end GonalityDensity

#print axioms GonalityDensity.projective_cartierCutChain_of_hypersurface_section
#print axioms GonalityDensity.projective_cartierCutChain_of_homogeneous_form_closure
#print axioms GonalityDensity.nonvanishingLocus_restrictedHomogeneousFormSection
