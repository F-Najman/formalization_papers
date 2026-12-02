import DensityMordellLangQuotientRound4ArithmeticProjection
import TauCeti.CategoryTheory.Sites.QuotientSheaf.Represented

/-!
# Effective quotient data from Cartesian kernel pairs
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Pullback along a faithfully flat quasi-compact map reflects pullback squares
of schemes over its target. -/
theorem isPullback_of_fpqc_pullback {B B' : Scheme.{u}} (g : B' ⟶ B)
    [Surjective g] [Flat g] [QuasiCompact g] {W X Y Z : Over B}
    {a : W ⟶ X} {b : W ⟶ Y} {c : X ⟶ Z} {d : Y ⟶ Z}
    (h : IsPullback ((Over.pullback g).map a) ((Over.pullback g).map b)
      ((Over.pullback g).map c) ((Over.pullback g).map d)) : IsPullback a b c d := by
  let F := Over.pullback g
  have hRef : F.ReflectsIsomorphisms := ⟨fun f hIso ↦ by
    let := hIso
    have hm : IsIso (F.map f).left := (Over.forget B').map_isIso (F.map f)
    have h': (MorphismProperty.isomorphisms Scheme) f.left := by
      exact MorphismProperty.of_isPullback_of_descendsAlong
        (P := MorphismProperty.isomorphisms Scheme)
        (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
        (Over.isPullback_pullback_map_left g f)
        ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hm
    exact @isIso_of_reflects_iso _ _ _ _ _ _ f (Over.forget B) h' inferInstance⟩
  let : ReflectsLimit (cospan c d) F := reflectsLimit_of_reflectsIsomorphisms _ _
  exact IsPullback.of_map_of_faithful F h

set_option backward.isDefEq.respectTransparency false in
/-- An fppf surjection with given scheme-theoretic kernel pair represents the
quotient of that relation on the big fppf site. -/
theorem exists_representableBy_relationQuotient_of_isKernelPair {B : Scheme.{u}}
    {R X P : Over B} {p₁ p₂ : R ⟶ X} (q : X ⟶ P)
    [Flat q.left] [Surjective q.left] [LocallyOfFinitePresentation q.left]
    (h : IsKernelPair q p₁ p₂) :
    ∃ r : (relationQuotientPresheaf p₁ p₂).RepresentableBy P,
      relationQuotientProjection p₁ p₂ r = q := by
  let J := Scheme.fppfTopology.over B
  let F := J.uliftYoneda.{u + 1}
  have hCov : Sieve.generate (Presieve.singleton q) ∈ J P := by
    rw [← Presieve.ofArrows_pUnit.{0}, GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    rw [Presieve.ofArrows_pUnit]
    exact q.left.singleton_mem_fppfPrecoverage
  have : Epi (F.map q) := (Sheaf.isLocallySurjective_iff_epi _).mp
    (Sheaf.isLocallySurjective_uliftYoneda_map_of_mem hCov)
  let I := quotientSheaf.desc (F.map q) (h.map F).w
  have : IsIso I := quotientSheaf.isIso_desc_of_isKernelPair (F.map q) (h.map F)
  let a := (sheafToPresheaf J (Type (u + 1))).mapIso (asIso I)
  let r₀ : (F.obj P).obj.RepresentableBy P :=
    Functor.representableByUliftFunctorEquiv.symm (Functor.RepresentableBy.yoneda P)
  let r := r₀.ofIso a.symm
  refine ⟨r, r.homEquiv.injective ?_⟩
  change r.homEquiv (r.homEquiv.symm (relationQuotientClass p₁ p₂ (𝟙 X))) = r.homEquiv q
  rw [Equiv.apply_symm_apply]
  apply (a.app (op X)).toEquiv.injective
  have he : quotientSheaf.π J p₂ p₁ ≫ I = F.map q := quotientSheaf.π_desc (F.map q) (h.map F).w
  let x : (F.obj X).obj.obj (op X) := (ULift.up (𝟙 X) : ULift.{u + 1} (X ⟶ X))
  have hx := congrArg (fun f : F.obj X ⟶ F.obj P ↦ f.hom.app (op X) x) he
  calc
    _ = r₀.homEquiv q := hx
    _ = _ := ((a.app (op X)).toEquiv.apply_symm_apply (r₀.homEquiv q)).symm

#print axioms isPullback_of_fpqc_pullback
#print axioms exists_representableBy_relationQuotient_of_isKernelPair

end
end GonalityDensity
