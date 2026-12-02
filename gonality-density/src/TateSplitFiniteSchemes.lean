import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.RingTheory.Etale.FiniteEtaleSplit.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Artinian

/-!
# Split finite schemes over a field
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open scoped Pointwise

namespace NajmanSupersingular.YOneModel

noncomputable section

universe u

/-- The field algebra on global sections determined by a structure morphism to the field. -/
abbrev tateFieldSectionsAlgebra {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) : Algebra K Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom.toAlgebra

private def fieldSectionsMap {K : Type u} [Field K] {X Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of K)) (g : X ⟶ Spec (.of K)) (i : X ⟶ Y) (hi : i ≫ f = g) :
    @AlgHom K Γ(Y, ⊤) Γ(X, ⊤) _ _ _ (tateFieldSectionsAlgebra f) (tateFieldSectionsAlgebra g) :=
  by
    letI := tateFieldSectionsAlgebra f
    letI := tateFieldSectionsAlgebra g
    refine ⟨i.appTop.hom, ?_⟩
    intro x
    change (((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop) ≫ i.appTop) x =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop) x
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, hi]

/-- The finite scheme splits if it has at least its degree many rational points. -/
theorem tateFieldSections_isFiniteSplit_of_card {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [IsFinite f] (s : Spec (.of K))
    (h : f.finrank s ≤ Nat.card (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk f)) :
    let := tateFieldSectionsAlgebra f
    Algebra.IsFiniteSplit K Γ(X, ⊤) := by
  let := tateFieldSectionsAlgebra f
  have : IsAffine X := isAffine_of_isAffineHom f
  have hf : algebraMap K Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom := rfl
  have : Module.Finite K Γ(X, ⊤) := f.moduleFinite_appTop hf
  apply Algebra.IsFiniteSplit.of_finrank_le_card_algHom
  rw [← f.finrank_eq_finrank_of_field hf s, ← Nat.card_congr (f.pointsEquivAlgHom hf)]
  exact h

private theorem isFiniteSplit_of_injective_of_finite {K A B : Type*} [Field K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] [Module.Finite K A]
    [Algebra.IsFiniteSplit K B] (i : A →ₐ[K] B) (hi : Function.Injective i) :
    Algebra.IsFiniteSplit K A := by
  classical
  let : Finite (A →ₐ[K] K) := Finite.algHom K A K
  let := Fintype.ofFinite (A →ₐ[K] K)
  let e := AlgHom.pi fun χ : A →ₐ[K] K ↦ χ
  have he : Function.Injective e := by
    intro a b hab
    apply hi
    apply (Algebra.IsFiniteSplit.pi_id_bijective (K := K) (A := B)).injective
    funext ψ
    exact congrFun hab (ψ.comp i)
  have hr := LinearMap.finrank_le_finrank_of_injective (f := e.toLinearMap) he
  apply Algebra.IsFiniteSplit.of_finrank_le_card_algHom
  simpa only [Module.finrank_pi, Nat.card_eq_fintype_card, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hr

/-- A closed subscheme of a finite split scheme over a field has split global sections. -/
theorem tateFieldSections_isFiniteSplit_of_closedImmersion {K : Type u} [Field K]
    {X Y : Scheme.{u}} (f : Y ⟶ Spec (.of K)) [IsFinite f] (g : X ⟶ Spec (.of K))
    (i : X ⟶ Y) [IsClosedImmersion i] (hi : i ≫ f = g)
    (h : let := tateFieldSectionsAlgebra f; Algebra.IsFiniteSplit K Γ(Y, ⊤)) :
    let := tateFieldSectionsAlgebra g
    Algebra.IsFiniteSplit K Γ(X, ⊤) := by
  let := tateFieldSectionsAlgebra f
  let := tateFieldSectionsAlgebra g
  let : Algebra.IsFiniteSplit K Γ(Y, ⊤) := h
  have : IsAffine Y := isAffine_of_isAffineHom f
  exact Algebra.IsFiniteSplit.of_surjective (fieldSectionsMap f g i hi)
    (IsClosedImmersion.isAffine_surjective_of_isAffine i).2

/-- A surjective image of a finite split scheme is split if the finite image is étale over
the field. In particular, this applies to the quotient by sign. -/
theorem tateFieldSections_isFiniteSplit_of_surjective {K : Type u} [Field K]
    {X Y : Scheme.{u}} (f : Y ⟶ Spec (.of K)) [IsFinite f] [Etale f]
    (g : X ⟶ Spec (.of K)) (i : X ⟶ Y) [Surjective i] (hi : i ≫ f = g)
    (h : let := tateFieldSectionsAlgebra g; Algebra.IsFiniteSplit K Γ(X, ⊤)) :
    let := tateFieldSectionsAlgebra f
    Algebra.IsFiniteSplit K Γ(Y, ⊤) := by
  let := tateFieldSectionsAlgebra f
  let := tateFieldSectionsAlgebra g
  let : Algebra.IsFiniteSplit K Γ(X, ⊤) := h
  have : IsAffine Y := isAffine_of_isAffineHom f
  have : Module.Finite K Γ(Y, ⊤) := f.moduleFinite_appTop rfl
  have : IsReduced Y := f.isReduced_of_smooth
  have : IsSchemeTheoreticallyDominant i := IsSchemeTheoreticallyDominant.of_isDominant i
  exact isFiniteSplit_of_injective_of_finite (fieldSectionsMap f g i hi)
    ((isSchemeTheoreticallyDominant_iff_appTop_injective i).mp inferInstance)

/-- Splitting of the coordinate algebra is unchanged by a compatible isomorphism over the field. -/
theorem tateFieldSections_isFiniteSplit_of_iso {K : Type u} [Field K]
    {X Y : Scheme.{u}} (f : Y ⟶ Spec (.of K)) (g : X ⟶ Spec (.of K))
    (e : X ≅ Y) (he : e.hom ≫ f = g)
    (h : let := tateFieldSectionsAlgebra f; Algebra.IsFiniteSplit K Γ(Y, ⊤)) :
    let := tateFieldSectionsAlgebra g
    Algebra.IsFiniteSplit K Γ(X, ⊤) := by
  let := tateFieldSectionsAlgebra f
  let := tateFieldSectionsAlgebra g
  let : Algebra.IsFiniteSplit K Γ(Y, ⊤) := h
  let e' : Γ(Y, ⊤) ≅ Γ(X, ⊤) :=
    { hom := e.hom.appTop
      inv := e.inv.appTop
      hom_inv_id := by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
      inv_hom_id := by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop] }
  have hIso : IsIso e.hom.appTop := e'.isIso_hom
  exact Algebra.IsFiniteSplit.of_algEquiv <|
    AlgEquiv.ofBijective (fieldSectionsMap f g e.hom he)
      (ConcreteCategory.bijective_of_isIso e.hom.appTop)

/-- Splitting the global sections of an affine spectrum splits its algebra of coordinates. -/
theorem tateField_isFiniteSplit_of_SpecSections {K B : Type u} [Field K] [CommRing B] [Algebra K B]
    (h :
      let := tateFieldSectionsAlgebra (Spec.map (CommRingCat.ofHom (algebraMap K B)))
      Algebra.IsFiniteSplit K Γ(Spec (.of B), ⊤)) :
    Algebra.IsFiniteSplit K B := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap K B))
  let := tateFieldSectionsAlgebra f
  have : Algebra.IsFiniteSplit K Γ(Spec (.of B), ⊤) := h
  let e := Scheme.ΓSpecIso (.of B)
  let eA : Γ(Spec (.of B), ⊤) ≃ₐ[K] B :=
    { e.commRingCatIsoToRingEquiv with
      commutes' x := by
        change (((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop) ≫ e.hom) x = (algebraMap K B) x
        rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
        rfl }
  exact Algebra.IsFiniteSplit.of_algEquiv eA

#print axioms tateFieldSections_isFiniteSplit_of_card
#print axioms tateFieldSections_isFiniteSplit_of_closedImmersion
#print axioms tateFieldSections_isFiniteSplit_of_surjective
#print axioms tateFieldSections_isFiniteSplit_of_iso
#print axioms tateField_isFiniteSplit_of_SpecSections

end
end NajmanSupersingular.YOneModel
