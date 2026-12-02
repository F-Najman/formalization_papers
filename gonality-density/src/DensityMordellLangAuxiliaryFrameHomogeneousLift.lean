import DensityMordellLangAuxiliaryFrameKernel
import DensityMordellLangCanonicalRestriction
import DensityMordellLangExternalTensorSections

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace GonalityDensity
universe u v
noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Pullback along a scheme isomorphism is bijective on global sections. -/
theorem bijective_pullbackSectionsLE_top_of_isIso {X Y : Scheme.{u}}
    (f : Y ⟶ X) [IsIso f] (M : X.Modules) :
    Function.Bijective (f.pullbackSectionsLE M ⊤ ⊤ (by simp)) := by
  let U := f ''ᵁ (⊤ : Y.Opens)
  have he : U = ⊤ := by
    change f ''ᵁ (⊤ : Y.Opens) = _
    rw [f.image_top_eq_opensRange]
    apply Opens.ext
    rw [Scheme.Hom.coe_opensRange, Set.range_eq_univ.mpr f.surjective]
    rfl
  have hh : (f.pullbackSectionsLE M U ⊤ (f.preimage_image_eq ⊤).ge : Γ(M,U) → _) =
      ((restrictFunctorIsoPullback f).hom.app M).app ⊤ ∘ (M.restrictAppIso f ⊤).inv :=
    funext fun x => (M.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv f ⊤ x).symm
  have hB : Function.Bijective (f.pullbackSectionsLE M U ⊤ (f.preimage_image_eq ⊤).ge) := by
    rw [hh]
    exact (ConcreteCategory.bijective_of_isIso _).comp (ConcreteCategory.bijective_of_isIso _)
  let i : U ⟶ (⊤ : X.Opens) := U.leTop
  have : IsIso i := homOfLE_isIso_of_eq _ he
  have hEq : (f.pullbackSectionsLE M ⊤ ⊤ (by simp) : Γ(M,(⊤ : X.Opens)) → _) =
      f.pullbackSectionsLE M U ⊤ (f.preimage_image_eq ⊤).ge ∘ M.presheaf.map i.op := by
    funext x
    exact (f.pullbackSectionsLE_map M ⊤ ⊤ (by simp) i (f.preimage_image_eq ⊤).ge x).symm
  rw [hEq]
  exact hB.comp (ConcreteCategory.bijective_of_isIso _)

variable {k : Type u} [Field k] {N : ℕ}
local notation "H" => homogeneousSubmodule k (Fin (N + 2) → k)
local notation "P" => Proj H

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Every sufficiently positive section of the restricted projective
polarization on a closed immersion comes from a homogeneous form. -/
theorem exists_surjective_restrictedHomogeneousFormSection {Y : Scheme.{u}}
    (e : Y ⟶ P) [IsClosedImmersion e] :
    ∃ z : ℕ, ∀ m ≥ z, Function.Surjective (restrictedHomogeneousFormSection e (b := m)) := by
  let I := e.ker
  let f : Y ⟶ I.subscheme := e.toImage
  have : IsIso f := inferInstanceAs (IsIso e.toImage)
  have hf : f ≫ I.subschemeι = e := e.toImage_imageι
  obtain ⟨z, hz⟩ := exists_surjective_homogeneousPullback_projective k N I
  refine ⟨z.toNat, fun m hm => ?_⟩
  let W := (projectiveTwistingLine k (N + 1) m).obj
  let a := (Scheme.Modules.pullbackComp f I.subschemeι).app W
  let b := (Scheme.Modules.pullbackCongr hf).app W
  let eqv := a ≪≫ b
  intro q
  obtain ⟨q', hq'⟩ := (ConcreteCategory.bijective_of_isIso (eqv.hom.app ⊤)).surjective q
  obtain ⟨q'', hq''⟩ := (bijective_pullbackSectionsLE_top_of_isIso f
    ((Scheme.Modules.pullback I.subschemeι).obj W)).surjective q'
  have hm' : z ≤ (m : ℤ) := (Int.self_le_toNat z).trans (by exact_mod_cast hm)
  obtain ⟨F, hF⟩ := hz m hm' q''
  refine ⟨F, ?_⟩
  let s : Γ(W, ⊤) := Proj.toTwistingSheaf H (rfl : (m : ℤ) = m) ⊤ F
  have t {X Z : Scheme.{u}} (g : X ⟶ Z) : (⊤ : X.Opens) ≤ g ⁻¹ᵁ (⊤ : Z.Opens) := by simp
  have hq''': f.pullbackSectionsLE ((Scheme.Modules.pullback I.subschemeι).obj W) ⊤ ⊤ (t f)
      (I.subschemeι.pullbackSectionsLE W ⊤ ⊤ (t I.subschemeι) s) = q' := by
    have heq : I.subschemeι.pullbackSectionsLE W ⊤ ⊤ (t I.subschemeι) s = q'' :=
      (Scheme.Hom.pullbackSectionsLE_top I.subschemeι W s).trans hF
    rw [heq]
    exact hq''
  calc
    _ = e.pullbackSectionsLE W ⊤ ⊤ (t e) s := rfl
    _ = b.hom.app ⊤ ((f ≫ I.subschemeι).pullbackSectionsLE W ⊤ ⊤ (t _) s) :=
      (Scheme.Hom.pullbackSectionsLE_congr (f ≫ I.subschemeι) W ⊤ ⊤ (t _) hf s).symm
    _ = b.hom.app ⊤ (a.hom.app ⊤ q') := by
      congr 1
      rw [← hq''']
      exact (Scheme.Hom.pullbackSectionsLE_comp_hom I.subschemeι W ⊤ f ⊤
        (t I.subschemeι) (t f) s).symm
    _ = q := hq'


variable {Y : Scheme.{u}} [Y.Over (Spec (.of k))]

set_option backward.isDefEq.respectTransparency false in
/-- Restricted forms, regarded as an ordinary linear map over the field. -/
def restrictedHomogeneousFormSectionLinear (e : Y ⟶ P) [e.IsOver (Spec (.of k))] (m : ℕ) :
    H m →ₗ[k] Γ(((InvertibleSheaf.pullback e).obj (projectiveTwistingLine k (N + 1) m)).obj, ⊤) :=
  (globalSectionPullbackLinear (k := k) e (Proj.twistingSheaf H (m : ℤ))).comp
    (homogeneousSubmoduleLinearEquivTwistingSheafTop m (Pi.basisFun k (Fin (N + 2)))).toLinearMap

set_option backward.isDefEq.respectTransparency false in
theorem restrictedHomogeneousFormSectionLinear_apply (e : Y ⟶ P) [e.IsOver (Spec (.of k))]
    (m : ℕ) (F : H m) :
    restrictedHomogeneousFormSectionLinear e m F = restrictedHomogeneousFormSection e F := by
  change e.pullbackSections (Proj.twistingSheaf H (m : ℤ)) ⊤
    (Proj.toTwistingSheaf H (rfl : (m : ℤ) = m) ⊤ F) = _
  symm
  exact Scheme.Hom.pullbackSectionsLE_top e (Proj.twistingSheaf H (m : ℤ))
    (Proj.toTwistingSheaf H (rfl : (m : ℤ) = m) ⊤ F)

set_option backward.isDefEq.respectTransparency false in
/-- At sufficiently high twist, restrictions of actual symmetric monomials
span the whole section space on the projective factor. -/
theorem exists_span_restrictedHomogeneousMonomials (e : Y ⟶ P) [IsClosedImmersion e]
    [e.IsOver (Spec (.of k))] :
    ∃ z : ℕ, ∀ m ≥ z, Submodule.span k (Set.range (fun j =>
      restrictedHomogeneousFormSection e
        (((Pi.basisFun k (Fin (N + 2))).symmetricAlgebraHomogeneous m) j))) = ⊤ := by
  obtain ⟨z, hz⟩ := exists_surjective_restrictedHomogeneousFormSection e
  refine ⟨z, fun m hm => ?_⟩
  let L := restrictedHomogeneousFormSectionLinear e m
  let b := (Pi.basisFun k (Fin (N + 2))).symmetricAlgebraHomogeneous m
  have hL : Function.Surjective L := by
    intro x
    obtain ⟨F, hF⟩ := hz m hm x
    exact ⟨F, (restrictedHomogeneousFormSectionLinear_apply e m F).trans hF⟩
  simp_rw [← restrictedHomogeneousFormSectionLinear_apply]
  change Submodule.span k (Set.range (L ∘ b)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq,
    Submodule.map_top, LinearMap.range_eq_top.mpr hL]

end
end GonalityDensity

#print axioms GonalityDensity.exists_surjective_restrictedHomogeneousFormSection
#print axioms GonalityDensity.exists_span_restrictedHomogeneousMonomials
