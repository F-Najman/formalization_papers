import DensityMordellLangQuotientRound4LimitModel

/-!
# Scheme and morphism models as structured data
-/

open CategoryTheory Limits AlgebraicGeometry

namespace GonalityDensity

universe u

variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} {B : Scheme.{u}}

structure SchemeMapStageModel (c : Cone D) (t : D ⟶ (Functor.const I).obj B) (π : c.pt ⟶ B)
    (ht : ∀ i, c.π.app i ≫ t.app i = π) {X : Over B} {P : Over c.pt}
    (q : (Over.pullback π).obj X ⟶ P) where
  index : I
  target : Over (D.obj index)
  map : (Over.pullback (t.app index)).obj X ⟶ target
  comparison : (Over.pullback (c.π.app index)).obj target ≅ P
  comm : (Over.pullback (c.π.app index)).map map ≫ comparison.hom =
    (Over.pullbackCompIsoOfEq (ht index)).hom.app X ≫ q

theorem nonempty_schemeMapStageModel [IsCofiltered I]
    [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    {c : Cone D} (hc : IsLimit c) (t : D ⟶ (Functor.const I).obj B) (π : c.pt ⟶ B)
    (ht : ∀ i, c.π.app i ≫ t.app i = π) (i₀ : I)
    {X : Over B} [QuasiCompact X.hom] [QuasiSeparated X.hom]
    {P : Over c.pt} [LocallyOfFinitePresentation P.hom] [QuasiCompact P.hom] [QuasiSeparated P.hom]
    (q : (Over.pullback π).obj X ⟶ P) :
    Nonempty (SchemeMapStageModel c t π ht q) := by
  obtain ⟨i, Q, q₀, e, he⟩ := exists_limit_model_and_map hc t π ht i₀ X P q
  exact ⟨⟨i, Q, q₀, e, he⟩⟩

#print axioms nonempty_schemeMapStageModel

end GonalityDensity
