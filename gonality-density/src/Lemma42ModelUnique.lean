import Lemma42GoodModel

/-! # Uniqueness of the marked abelian model and its special inclusion -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "sη" => Spec.algebraMap R K

set_option backward.isDefEq.respectTransparency false in
/-- A specified isomorphism of generic fibres extends to a unique isomorphism
of the two abelian schemes over the DVR. -/
theorem existsUnique_extend_abelianScheme_iso (A B : AbelianScheme (Spec (.of R)))
    (e : (Over.pullback sη).mapGrp.obj (Grp.mk A.toOver) ≅
      (Over.pullback sη).mapGrp.obj (Grp.mk B.toOver)) :
    ∃! c : Grp.mk A.toOver ≅ Grp.mk B.toOver, (Over.pullback sη).mapGrp.map c.hom = e.hom := by
  let F := (Over.pullback sη).mapGrp
  obtain ⟨f, hf, hfu⟩ := existsUnique_extend_abelianScheme_hom A B e.hom
  obtain ⟨g, hg, _⟩ := existsUnique_extend_abelianScheme_hom B A e.inv
  have hfg : f ≫ g = 𝟙 _ := by
    apply (existsUnique_extend_abelianScheme_hom (K := K) A A (𝟙 _)).unique
    · simp [Functor.map_comp, hf, hg]
    · exact F.map_id _
  have hgf : g ≫ f = 𝟙 _ := by
    apply (existsUnique_extend_abelianScheme_hom (K := K) B B (𝟙 _)).unique
    · simp [Functor.map_comp, hf, hg]
    · exact F.map_id _
  refine ⟨⟨f, g, hfg, hgf⟩, hf, fun c hc ↦ ?_⟩
  apply Iso.ext
  exact hfu _ hc

variable [HenselianLocalRing R] [PerfectField (IsLocalRing.ResidueField R)]
  {C : Scheme.{u}} (p : C ⟶ Spec (.of R))
  [IsProper p] [SmoothOfRelativeDimension 1 p] [GeometricallyIntegral p]

attribute [local instance] degreeModel fullModel isClosedImmersion_goodModel_neutral
  hasPicardComponent_baseChange_degree

local notation "s₀" => Spec.algebraMap R (IsLocalRing.ResidueField R)

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism of two models marked by the same generic inclusion preserves
both the integral maps into the relative Jacobian and their special fibres. -/
theorem existsUnique_markedModel_iso (Aη : AbelianVariety K)
    (j : Grp.mk Aη.toOver ⟶ Grp.mk (picardComponent (pullback.fst sη p) 0))
    (M N : ModelOfInclusion p Aη j) :
    ∃! c : Grp.mk M.model.toOver ≅ Grp.mk N.model.toOver,
      M.marking.hom ≫ (Over.pullback sη).mapGrp.map c.hom = N.marking.hom ∧
      c.hom ≫ N.inclusion = M.inclusion ∧
      (((Over.pullback s₀).mapGrp).mapIso c).hom ≫ jacobianFibreHom p s₀ N.inclusion =
        jacobianFibreHom p s₀ M.inclusion := by
  let F := (Over.pullback sη).mapGrp
  let e := M.marking.symm ≪≫ N.marking
  obtain ⟨c, hc, hcu⟩ := existsUnique_extend_abelianScheme_iso M.model N.model e
  have hmark : M.marking.hom ≫ F.map c.hom = N.marking.hom := by
    rw [hc]
    simp [e]
  let J : AbelianScheme (Spec (.of R)) := ⟨picardComponent p 0, inferInstance,
    (goodModel_picard_properties p).2.1 0, (goodModel_picard_properties p).2.2.1,
    (goodModel_picard_properties p).2.2.2⟩
  let P := jacobianFibreIso p sη
  have hcomp : F.map (c.hom ≫ N.inclusion) = F.map M.inclusion := by
    apply (cancel_mono P.inv).mp
    apply (cancel_epi M.marking.hom).mp
    change M.marking.hom ≫ F.map (c.hom ≫ N.inclusion) ≫ P.inv =
      M.marking.hom ≫ F.map M.inclusion ≫ P.inv
    rw [Functor.map_comp, Category.assoc (F.map c.hom) (F.map N.inclusion) P.inv,
      ← Category.assoc M.marking.hom (F.map c.hom), hmark]
    exact N.agrees.trans M.agrees.symm
  have hmodel : c.hom ≫ N.inclusion = M.inclusion :=
    (existsUnique_extend_abelianScheme_hom M.model J (F.map M.inclusion)).unique hcomp rfl
  have hspecial : ((Over.pullback s₀).mapGrp.mapIso c).hom ≫
      jacobianFibreHom p s₀ N.inclusion = jacobianFibreHom p s₀ M.inclusion := by
    change (Over.pullback s₀).mapGrp.map c.hom ≫
      (Over.pullback s₀).mapGrp.map N.inclusion ≫ (jacobianFibreIso p s₀).inv =
      (Over.pullback s₀).mapGrp.map M.inclusion ≫ (jacobianFibreIso p s₀).inv
    rw [← Category.assoc, ← Functor.map_comp, hmodel]
  refine ⟨c, ⟨hmark, hmodel, hspecial⟩, fun c' hc' ↦ hcu c' ?_⟩
  apply (cancel_epi M.marking.hom).mp
  simpa [e] using hc'.1

end
end Lemma42

#print axioms Lemma42.existsUnique_extend_abelianScheme_iso
#print axioms Lemma42.existsUnique_markedModel_iso
