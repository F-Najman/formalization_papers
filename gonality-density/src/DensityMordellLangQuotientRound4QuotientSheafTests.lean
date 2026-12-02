import TauCeti.CategoryTheory.Sites.QuotientSheaf
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Quotient sheaves on arbitrary tests and local fppf representatives
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {B : Scheme.{u}} {R X : Over B} (p₁ p₂ : R ⟶ X)

local notation "𝒥" => Scheme.fppfTopology.over B

/-- The fppf sheaf quotient of a scheme by an internal equivalence relation. -/
abbrev schemeRelationQuotientSheaf := quotientSheaf.{u + 1} 𝒥 p₂ p₁

/-- The presheaf of sections of the scheme relation quotient. -/
abbrev relationQuotientPresheaf := (schemeRelationQuotientSheaf p₁ p₂).obj

/-- The class of an actual test-scheme point. -/
def relationQuotientClass {T : Over B} (a : T ⟶ X) :
    (schemeRelationQuotientSheaf p₁ p₂).obj.obj (op T) :=
  (quotientSheaf.π.{u + 1} 𝒥 p₂ p₁).hom.app (op T) ⟨a⟩

set_option backward.isDefEq.respectTransparency false in
theorem relationQuotientClass_eq_uliftYonedaEquiv {T : Over B} (a : T ⟶ X) :
    relationQuotientClass p₁ p₂ a =
      (𝒥).uliftYonedaEquiv ((𝒥).uliftYoneda.{u + 1}.map a ≫ quotientSheaf.π 𝒥 p₂ p₁) := by
  rw [GrothendieckTopology.uliftYonedaEquiv_comp, GrothendieckTopology.uliftYonedaEquiv_uliftYoneda_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem relationQuotientClass_map {T T' : Over B} (a : T ⟶ X) (f : T' ⟶ T) :
    (schemeRelationQuotientSheaf p₁ p₂).obj.map f.op (relationQuotientClass p₁ p₂ a) =
      relationQuotientClass p₁ p₂ (f ≫ a) := by
  rw [relationQuotientClass_eq_uliftYonedaEquiv, relationQuotientClass_eq_uliftYonedaEquiv,
    GrothendieckTopology.uliftYonedaEquiv_naturality, Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Two actual points give equal quotient classes precisely when their pair
admits a witness in the original scheme relation. -/
theorem relationQuotientClass_eq_iff (hR : IsEquivalenceRelation p₁ p₂)
    {T : Over B} (a b : T ⟶ X) :
    relationQuotientClass p₁ p₂ a = relationQuotientClass p₁ p₂ b ↔ Rel.ofPairHom p₁ p₂ T a b := by
  let F := (𝒥).uliftYoneda.{u + 1}
  let q := quotientSheaf.π.{u + 1} 𝒥 p₂ p₁
  have hK := quotientSheaf.kernelPair.{u + 1} (J := 𝒥) hR
  rw [relationQuotientClass_eq_uliftYonedaEquiv, relationQuotientClass_eq_uliftYonedaEquiv,
    Equiv.apply_eq_iff_eq]
  change F.map a ≫ q = F.map b ≫ q ↔ _
  constructor
  · intro h
    let r := hK.lift (F.map a) (F.map b) h
    obtain ⟨s, hs⟩ := F.map_surjective r
    refine ⟨s, F.map_injective ?_, F.map_injective ?_⟩
    · rw [Functor.map_comp, hs]
      exact hK.lift_fst _ _ _
    · rw [Functor.map_comp, hs]
      exact hK.lift_snd _ _ _
  · rintro ⟨r, ha, hb⟩
    rw [← ha, ← hb, F.map_comp, F.map_comp, Category.assoc, Category.assoc, hK.w]

set_option backward.isDefEq.respectTransparency false in
/-- Every section of the actual quotient admits representatives on a small
jointly surjective family of fppf morphisms. -/
theorem exists_fppf_representatives_of_relationQuotient {T : Over B}
    (z : (schemeRelationQuotientSheaf p₁ p₂).obj.obj (op T)) :
    ∃ (ι : Type u) (V : ι → Over B) (f : ∀ i, V i ⟶ T) (a : ∀ i, V i ⟶ X),
      (∀ i, Flat (f i).left) ∧ (∀ i, LocallyOfFinitePresentation (f i).left) ∧
      (∀ x : T.left, ∃ i, x ∈ Set.range (f i).left) ∧
      ∀ i, relationQuotientClass p₁ p₂ (a i) = (schemeRelationQuotientSheaf p₁ p₂).obj.map (f i).op z := by
  let q := quotientSheaf.π.{u + 1} 𝒥 p₂ p₁
  have hSurj : Sheaf.IsLocallySurjective q := quotientSheaf.isLocallySurjective_π
  have hz := Presheaf.imageSieve_mem 𝒥 q.hom z
  rw [GrothendieckTopology.mem_over_iff] at hz
  have : MorphismProperty.IsMultiplicative (@Flat ⊓ @LocallyOfFinitePresentation) := {
    id_mem := fun _ ↦ ⟨inferInstance, inferInstance⟩
    comp_mem := fun _ _ h₁ h₂ ↦ ⟨MorphismProperty.comp_mem @Flat _ _ h₁.1 h₂.1,
      MorphismProperty.comp_mem @LocallyOfFinitePresentation _ _ h₁.2 h₂.2⟩ }
  obtain ⟨𝒰, h𝒰⟩ := (Scheme.mem_grothendieckTopology_iff
    (P := @Flat ⊓ @LocallyOfFinitePresentation)).mp hz
  let V (i : 𝒰.I₀) := Over.mk (𝒰.f i ≫ T.hom)
  let f (i : 𝒰.I₀) : V i ⟶ T := Over.homMk (𝒰.f i) rfl
  have hmem (i : 𝒰.I₀) : Presheaf.imageSieve q.hom z (f i) := by
    have hh := h𝒰 _ _ (Presieve.ofArrows.mk i)
    exact (Sieve.overEquiv_iff _ (𝒰.f i)).mp hh
  let a (i : 𝒰.I₀) := (Presheaf.localPreimage q.hom z (f i) (hmem i)).down
  refine ⟨𝒰.I₀, V, f, a, fun i ↦ (𝒰.map_prop i).1, fun i ↦ (𝒰.map_prop i).2,
    fun x ↦ ⟨𝒰.idx x, 𝒰.covers x⟩, fun i ↦ ?_⟩
  have hh := Presheaf.app_localPreimage q.hom z (f i) (hmem i)
  change q.hom.app _ ⟨(Presheaf.localPreimage q.hom z (f i) (hmem i)).down⟩ = _
  simpa only [ULift.up_down] using hh

#print axioms relationQuotientClass_map
#print axioms relationQuotientClass_eq_iff
#print axioms exists_fppf_representatives_of_relationQuotient

end
end GonalityDensity
