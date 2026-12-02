import DensityMordellLangQuotientRound4QuotientSheafTests

/-!
# The projection to a represented relation quotient
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.CategoryTheory

namespace GonalityDensity

noncomputable section

universe u

variable {B : Scheme.{u}} {R X P : Over B} (p₁ p₂ : R ⟶ X)
  (r : (relationQuotientPresheaf p₁ p₂).RepresentableBy P)

/-- The canonical map from the source to a representing quotient scheme. -/
def relationQuotientProjection : X ⟶ P := r.homEquiv.symm (relationQuotientClass p₁ p₂ (𝟙 X))

set_option backward.isDefEq.respectTransparency false in
theorem relationQuotientProjection_homEquiv {T : Over B} (a : T ⟶ X) :
    r.homEquiv (a ≫ relationQuotientProjection p₁ p₂ r) = relationQuotientClass p₁ p₂ a := by
  rw [r.homEquiv_comp, relationQuotientProjection, Equiv.apply_symm_apply,
    relationQuotientClass_map, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical map is surjective since the quotient has fppf local representatives. -/
theorem surjective_relationQuotientProjection : Surjective (relationQuotientProjection p₁ p₂ r).left := by
  let z := r.homEquiv (𝟙 P)
  obtain ⟨ι, V, f, a, _, _, hCover, ha⟩ := exists_fppf_representatives_of_relationQuotient p₁ p₂ z
  have h (i : ι) : a i ≫ relationQuotientProjection p₁ p₂ r = f i := by
    apply r.homEquiv.injective
    rw [relationQuotientProjection_homEquiv, ha]
    exact by
      simpa only [Category.comp_id, z] using (r.homEquiv_comp (f i) (𝟙 P)).symm
  constructor
  intro x
  obtain ⟨i, y, hy⟩ := hCover x
  refine ⟨(a i).left y, ?_⟩
  exact (congrArg (fun f : V i ⟶ P ↦ f.left y) (h i)).trans hy

set_option backward.isDefEq.respectTransparency false in
/-- Equality under the canonical quotient projection is the original relation
on every test scheme. -/
theorem relationQuotientProjection_eq_iff (hR : IsEquivalenceRelation p₁ p₂)
    {T : Over B} (a b : T ⟶ X) :
    a ≫ relationQuotientProjection p₁ p₂ r = b ≫ relationQuotientProjection p₁ p₂ r ↔
      Rel.ofPairHom p₁ p₂ T a b := by
  rw [← r.homEquiv.apply_eq_iff_eq, relationQuotientProjection_homEquiv,
    relationQuotientProjection_homEquiv, relationQuotientClass_eq_iff p₁ p₂ hR]

#print axioms relationQuotientProjection_homEquiv
#print axioms surjective_relationQuotientProjection
#print axioms relationQuotientProjection_eq_iff

end
end GonalityDensity
