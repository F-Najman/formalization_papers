import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Serre
import TauCeti.AlgebraicGeometry.IdealSheaf.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections

/-! # Lifting projective sections from a closed subscheme in high degree -/

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.SymmetricAlgebra

namespace GonalityDensity

universe u

noncomputable section

/-- Every ideal sheaf on a locally Noetherian scheme is of finite type. -/
theorem isFiniteType_of_idealSheaf {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) : I.sheaf.IsFiniteType := by
  apply isFiniteType_of_finite_sections
  intro U hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let f : Γ(I.sheaf, U) →ₗ[Γ(X, U)] Γ(X, U) :=
    (I.submodule.toSubmodule.obj (Opposite.op U)).subtype
  exact Module.Finite.of_injective f Subtype.val_injective

/-- Restriction of a vector bundle to a closed subscheme, written as a sheaf map on the original
scheme by tensoring the structure-sheaf quotient and applying the projection formula. -/
def twistedClosedSubschemeRestriction {X : Scheme.{u}} (I : X.IdealSheafData)
    (E : FiniteLocallyFreeSheaf X) :
    E.obj ⟶ (Scheme.Modules.pushforward I.subschemeι).obj
      ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E).obj :=
  (ρ_ E.obj).inv ≫ (tensorLeft E.obj).map I.toPushforwardSubscheme ≫
    (I.tensorPushforwardSubschemeIso E).hom

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing of (H^1(X,I\otimes E)) gives surjectivity on global sections of
the restriction to the closed subscheme. -/
theorem surjective_sections_twistedClosedSubschemeRestriction
    {X : Scheme.{u}} (I : X.IdealSheafData) (E : FiniteLocallyFreeSheaf X)
    (h : Subsingleton (Cohomology (I.sheaf ⊗ E.obj) 1)) :
    Function.Surjective ((twistedClosedSubschemeRestriction I E).app ⊤) := by
  let S := (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft E.obj)
  have hS : S.ShortExact := I.shortExact_tensor_toPushforwardSubscheme E.obj
  have h₁ : Subsingleton (Cohomology S.X₁ 1) :=
    (cohomologyAddEquivOfIso (β_ E.obj I.sheaf) 1).toEquiv.subsingleton_congr.mpr h
  have hs := sections_surjective hS h₁
  let Q := I.tensorPushforwardSubschemeIso E
  intro y
  obtain ⟨z, hz⟩ := hs (Q.inv.app ⊤ y)
  refine ⟨(ρ_ E.obj).hom.app ⊤ z, ?_⟩
  change ((ρ_ E.obj).inv ≫ S.g ≫ Q.hom).app ⊤ ((ρ_ E.obj).hom.app ⊤ z) = y
  calc
    _ = Q.hom.app ⊤ (S.g.app ⊤ z) := by
      have hCancel : (ρ_ E.obj).inv.app ⊤ ((ρ_ E.obj).hom.app ⊤ z) = z := by
        rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id]
        rfl
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hCancel]
      rfl
    _ = y := by
      rw [hz]
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id]
      rfl

section Projective

variable (k : Type u) [Field k] (N : ℕ)

local notation "W" => (Fin (N + 2) → k)
local notation "H" => homogeneousSubmodule k W
local notation "P" => Proj H

/-- The positive twists on the polynomial projective space as vector bundles of rank one. -/
abbrev projectiveTwistingFiniteLocallyFree (m : ℤ) : FiniteLocallyFreeSheaf P :=
  (InvertibleSheaf.toFiniteLocallyFree P).obj ⟨Proj.twistingSheaf H m, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every section of a sufficiently positive projective twist on a closed subscheme
lifts to an ambient homogeneous form of that degree. -/
theorem exists_surjective_homogeneousRestriction_projective
    (I : (Proj H).IdealSheafData) :
    ∃ m₀ : ℤ, ∀ (m : ℕ), m₀ ≤ (m : ℤ) →
      Function.Surjective
        (((twistedClosedSubschemeRestriction I (projectiveTwistingFiniteLocallyFree k N m)).app ⊤) ∘
          (Proj.toTwistingSheaf H (rfl : (m : ℤ) = m) ⊤)) := by
  have hP : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian
    (projToSpec k W)
  have hI := isFiniteType_of_idealSheaf I
  obtain ⟨m₀, hM⟩ := exists_subsingleton_cohomology_tensor_twistingSheaf I.sheaf
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have hvanish := hM (m : ℤ) hm 1 one_pos
  refine (surjective_sections_twistedClosedSubschemeRestriction I
    (projectiveTwistingFiniteLocallyFree k N m) hvanish).comp ?_
  exact (bijective_toTwistingSheaf_top m (Pi.basisFun k (Fin (N + 2)))).surjective

end Projective

#print axioms isFiniteType_of_idealSheaf
#print axioms exists_surjective_homogeneousRestriction_projective

end
end GonalityDensity
