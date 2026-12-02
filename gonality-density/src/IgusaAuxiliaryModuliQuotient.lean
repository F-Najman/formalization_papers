import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.UniversalProperty
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-! # The finite-group quotient of an affine scheme -/

open AlgebraicGeometry CategoryTheory TauCeti

namespace IgusaAuxiliaryModuli

noncomputable section

universe u v

variable {X : Scheme.{u}} {G : Type v} [Group G] (σ : G →* Aut X)

open AffineInvariantQuotient

/-- The spectrum of invariant global functions on the affine scheme. -/
abbrev affineSchemeQuotient : Scheme.{u} :=
  letI := Scheme.globalSectionsMulSemiringAction σ
  AffineInvariantQuotient.quotient Γ(X, ⊤) G

/-- The invariant morphism to the quotient. -/
def affineSchemeQuotientπ : X ⟶ affineSchemeQuotient σ :=
  letI := Scheme.globalSectionsMulSemiringAction σ
  X.toSpecΓ ≫ projection Γ(X, ⊤) G

private theorem toSpecΓ_equivariant (g : G) :
    letI := Scheme.globalSectionsMulSemiringAction σ
    (σ g⁻¹).asIso.hom ≫ X.toSpecΓ = X.toSpecΓ ≫ specComap Γ(X, ⊤) G g := by
  let := Scheme.globalSectionsMulSemiringAction σ
  rw [Scheme.toSpecΓ_naturality, specComap_def]
  rfl

/-- The projection is invariant under the original group action. -/
@[reassoc] theorem affineSchemeQuotientπ_invariant (g : G) :
    (σ g).asIso.hom ≫ affineSchemeQuotientπ σ = affineSchemeQuotientπ σ := by
  let := Scheme.globalSectionsMulSemiringAction σ
  unfold affineSchemeQuotientπ
  have he : (σ g).asIso.hom ≫ X.toSpecΓ =
      X.toSpecΓ ≫ specComap Γ(X, ⊤) G g⁻¹ := by
    simpa only [inv_inv] using toSpecΓ_equivariant σ g⁻¹
  rw [← Category.assoc, he, Category.assoc, specComap_projection]

variable [Finite G] [IsAffine X]

instance affineSchemeQuotientπ_surjective : Surjective (affineSchemeQuotientπ σ) := by
  let := Scheme.globalSectionsMulSemiringAction σ
  unfold affineSchemeQuotientπ
  have : IsIso X.toSpecΓ := inferInstance
  infer_instance

instance affineSchemeQuotientπ_epi : Epi (affineSchemeQuotientπ σ) := by
  let := Scheme.globalSectionsMulSemiringAction σ
  unfold affineSchemeQuotientπ
  have : IsIso X.toSpecΓ := inferInstance
  infer_instance

/-- Two points in any field-valued fibre differ by an element of the group. -/
theorem affineSchemeQuotientπ_geometric_fibre {K : Type u} [Field K]
    (a b : Spec (.of K) ⟶ X) :
    a ≫ affineSchemeQuotientπ σ = b ≫ affineSchemeQuotientπ σ ↔
      ∃ g : G, a ≫ (σ g).asIso.hom = b := by
  let := Scheme.globalSectionsMulSemiringAction σ
  constructor
  · intro h
    have hh : (a ≫ X.toSpecΓ) ≫ projection Γ(X, ⊤) G =
        (b ≫ X.toSpecΓ) ≫ projection Γ(X, ⊤) G := by
      simpa only [Category.assoc, affineSchemeQuotientπ] using h
    obtain ⟨g, hg⟩ := exists_comp_specComap_eq Γ(X, ⊤) G hh
    refine ⟨g⁻¹, (cancel_mono X.toSpecΓ).mp ?_⟩
    rwa [Category.assoc, toSpecΓ_equivariant σ g, ← Category.assoc]
  · rintro ⟨g, rfl⟩
    rw [Category.assoc, affineSchemeQuotientπ_invariant]

/-- Every invariant morphism to a scheme factors uniquely through the affine quotient. -/
theorem affineSchemeQuotient_universal {Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f) :
    ∃! h : affineSchemeQuotient σ ⟶ Y, affineSchemeQuotientπ σ ≫ h = f := by
  let := Scheme.globalSectionsMulSemiringAction σ
  let e := X.isoSpec
  have hei : e.hom = X.toSpecΓ := rfl
  have hw (g : G) : specComap Γ(X, ⊤) G g ≫ e.inv =
      e.inv ≫ (σ g⁻¹).asIso.hom := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, hei, toSpecΓ_equivariant,
      ← hei, Iso.inv_hom_id_assoc]
  obtain ⟨h, hh, _⟩ := existsUnique_desc_of_finite (G := G) (e.inv ≫ f) (by
    intro g
    rw [← Category.assoc, hw, Category.assoc, hf])
  have hfac : affineSchemeQuotientπ σ ≫ h = f := by
    change (e.hom ≫ projection Γ(X, ⊤) G) ≫ h = f
    rw [Category.assoc, hh, Iso.hom_inv_id_assoc]
  exact ⟨h, hfac, fun k hk ↦ (cancel_epi (affineSchemeQuotientπ σ)).mp (hk.trans hfac.symm)⟩

/-- A finite-type structure morphism to an affine base makes the quotient map finite when
all group automorphisms lie over that base. -/
theorem affineSchemeQuotientπ_finite {B : Scheme.{u}} [IsAffine B] (f : X ⟶ B) [LocallyOfFiniteType f]
    (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f) : IsFinite (affineSchemeQuotientπ σ) := by
  let := Scheme.globalSectionsMulSemiringAction σ
  let : Algebra Γ(B, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  have hft : f.appTop.hom.FiniteType := by
    simpa [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] using
      f.finiteType_appLE (isAffineOpen_top B) (isAffineOpen_top X) (by simp)
  have : Algebra.FiniteType Γ(B, ⊤) Γ(X, ⊤) := RingHom.finiteType_algebraMap.mp hft
  have : SMulCommClass G Γ(B, ⊤) Γ(X, ⊤) := ⟨by
    intro g r a
    have he := congrArg Scheme.Hom.appTop (hf g⁻¹)
    rw [Scheme.Hom.comp_appTop] at he
    have hr : (σ g⁻¹).asIso.hom.appTop (f.appTop r) = f.appTop r :=
      congrArg (fun (t : Γ(B, ⊤) ⟶ Γ(X, ⊤)) ↦ t r) he
    change (σ g⁻¹).asIso.hom.appTop (f.appTop r * a) =
      f.appTop r * (σ g⁻¹).asIso.hom.appTop a
    rw [map_mul, hr]⟩
  have := isFinite_projection_of_finiteType Γ(X, ⊤) G Γ(B, ⊤)
  unfold affineSchemeQuotientπ
  have : IsIso X.toSpecΓ := inferInstance
  infer_instance

#print axioms affineSchemeQuotientπ_geometric_fibre
#print axioms affineSchemeQuotient_universal
#print axioms affineSchemeQuotientπ_finite

end
end IgusaAuxiliaryModuli
