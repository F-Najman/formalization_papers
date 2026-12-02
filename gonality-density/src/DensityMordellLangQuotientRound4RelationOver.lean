import DensityMordellLangQuotientRound4SliceRelation
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Passing between an equivalence relation over a base and its schemes
-/

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.CategoryTheory

namespace GonalityDensity

noncomputable section

universe u

variable {S : Scheme.{u}} {R X : Over S} (p₁ p₂ : R ⟶ X)

set_option backward.isDefEq.respectTransparency false in
/-- On a test over the base, an underlying relation witness is automatically
a morphism over the base. -/
theorem over_rel_ofPairHom_iff_left {T : Over S} (a b : T ⟶ X) :
    Rel.ofPairHom p₁ p₂ T a b ↔ Rel.ofPairHom p₁.left p₂.left T.left a.left b.left := by
  constructor
  · rintro ⟨r, h₁, h₂⟩
    exact ⟨r.left, congrArg Over.Hom.left h₁, congrArg Over.Hom.left h₂⟩
  · rintro ⟨r, h₁, h₂⟩
    have h : r ≫ R.hom = T.hom := by rw [← p₁.w, ← Category.assoc, h₁, a.w]
    exact ⟨Over.homMk r h, Over.OverMorphism.ext h₁, Over.OverMorphism.ext h₂⟩

set_option backward.isDefEq.respectTransparency false in
/-- The forgetful functor takes an internal equivalence relation over a base
to an internal equivalence relation of schemes. -/
theorem isEquivalenceRelation_over_left (h : IsEquivalenceRelation p₁ p₂) :
    IsEquivalenceRelation p₁.left p₂.left := by
  obtain ⟨⟨e⟩⟩ := h
  let F := Over.forget S
  have hpb := (IsPullback.of_isLimit e.isLimit).map F
  let C := PullbackCone.mk (F.map e.c.fst) (F.map e.c.snd) hpb.w
  have hlim : IsLimit C := hpb.isLimit
  refine ⟨⟨{
    right_cancellation := ?_
    r := e.r.left
    reflexivity₁ := congrArg Over.Hom.left e.reflexivity₁
    reflexivity₂ := congrArg Over.Hom.left e.reflexivity₂
    s := e.s.left
    symmetry₁ := congrArg Over.Hom.left e.symmetry₁
    symmetry₂ := congrArg Over.Hom.left e.symmetry₂
    c := C
    isLimit := hlim
    t := e.t.left
    transitivity₁ := congrArg Over.Hom.left e.transitivity₁
    transitivity₂ := congrArg Over.Hom.left e.transitivity₂ }⟩⟩
  intro T a b h₁ h₂
  have hbase : a ≫ R.hom = b ≫ R.hom := by
    rw [← p₁.w, ← Category.assoc, ← Category.assoc, h₁]
  let U := Over.mk (a ≫ R.hom)
  let a' : U ⟶ R := Over.homMk a rfl
  let b' : U ⟶ R := Over.homMk b hbase.symm
  exact congrArg Over.Hom.left (e.right_cancellation a' b'
    (Over.OverMorphism.ext h₁) (Over.OverMorphism.ext h₂))

#print axioms over_rel_ofPairHom_iff_left
#print axioms isEquivalenceRelation_over_left

end
end GonalityDensity
