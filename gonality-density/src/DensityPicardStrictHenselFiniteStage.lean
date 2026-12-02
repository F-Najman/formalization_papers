import DensityPicardStrictHenselianBase
import TauCeti.AlgebraicGeometry.Limits.Descent
import Mathlib.CategoryTheory.Limits.Preserves.Over

/-!
# An étale finite-presentation stage for the geometric Jacobian

The underlying finite-presentation scheme over the strict Henselization
admits an étale-neighbourhood model. This is scheme descent of the
underlying object, before proving that its universal Picard section
and group operations descend as well.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

variable (R Ω : Type u) [CommRing R] [Field Ω] [Algebra R Ω]

private abbrev shIndex := (SmallModel (StrictHenselization.Neighbourhood R Ω))ᵒᵖ

private instance : IsCofiltered (shIndex R Ω) := by
  have : IsFiltered (SmallModel (StrictHenselization.Neighbourhood R Ω)) :=
    IsFiltered.of_equivalence (equivSmallModel (StrictHenselization.Neighbourhood R Ω))
  exact inferInstanceAs (IsCofiltered (SmallModel (StrictHenselization.Neighbourhood R Ω))ᵒᵖ)

private abbrev shSchemeDiagram :=
  (StrictHenselization.diagram R Ω).op ⋙
    algSpec (CommRingCat.of R) ⋙ Over.forget (Spec (.of R))

private abbrev shSchemeColimitCone : Cone (shSchemeDiagram R Ω) :=
  (Over.forget (Spec (.of R))).mapCone ((algSpec (CommRingCat.of R)).mapCone
    (colimit.cocone (StrictHenselization.diagram R Ω)).op)

private abbrev shSchemeComparison :
    Spec (CommRingCat.of (StrictHenselization.algebra R Ω)) ⟶
      (shSchemeColimitCone R Ω).pt :=
  Spec.map (CommRingCat.ofHom (StrictHenselization.algebraIsoColimitDiagram R Ω).inv.hom.toRingHom)

private instance : IsIso (shSchemeComparison R Ω) := by
  let G : CommAlgCat.{u} R ⥤ CommRingCat.{u} := forget₂ _ _
  let i := StrictHenselization.algebraIsoColimitDiagram R Ω
  have : IsIso (G.map i.inv) := G.map_isIso i.inv
  exact inferInstanceAs (IsIso (Spec.map (G.map i.inv)))

private abbrev shSchemeCone : Cone (shSchemeDiagram R Ω) :=
  (shSchemeColimitCone R Ω).extend (shSchemeComparison R Ω)

set_option backward.isDefEq.respectTransparency false in
private def isLimit_shSchemeCone : IsLimit (shSchemeCone R Ω) := by
  have : IsFiltered (SmallModel (StrictHenselization.Neighbourhood R Ω)) :=
    IsFiltered.of_equivalence (equivSmallModel (StrictHenselization.Neighbourhood R Ω))
  have : PreservesLimitsOfSize.{u, u} (algSpec (CommRingCat.of R)) := preservesLimitsOfSize_algSpec
  exact IsLimit.extendIso _ (isLimitOfPreserves _ (isLimitOfPreserves _
    (colimit.isColimit (StrictHenselization.diagram R Ω)).op))

private abbrev shSchemeBaseMap : shSchemeDiagram R Ω ⟶
    (Functor.const _).obj (Spec (.of R)) where
  app i := ((algSpec (.of R)).obj (op ((StrictHenselization.diagram R Ω).obj i.unop))).hom
  naturality i j b := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
      Functor.comp_map, Over.forget_map]
    exact Over.w _

private abbrev shStageMap (i : (SmallModel (StrictHenselization.Neighbourhood R Ω))ᵒᵖ) :
    (StrictHenselization.diagram R Ω).obj i.unop →ₐ[R] StrictHenselization.algebra R Ω :=
  (StrictHenselization.algebraIsoColimitDiagram R Ω).inv.hom.comp
    (colimit.ι (StrictHenselization.diagram R Ω) i.unop).hom

private theorem shSchemeCone_π_app (i : (SmallModel (StrictHenselization.Neighbourhood R Ω))ᵒᵖ) :
    (shSchemeCone R Ω).π.app i =
      Spec.map (CommRingCat.ofHom (shStageMap R Ω i).toRingHom) :=
  (Spec.map_comp _ _).symm

private theorem shSchemeCone_π_app_comp_base
    (i : (SmallModel (StrictHenselization.Neighbourhood R Ω))ᵒᵖ) :
    (shSchemeCone R Ω).π.app i ≫ (shSchemeBaseMap R Ω).app i =
      Spec.algebraMap R (StrictHenselization.algebra R Ω) := by
  rw [shSchemeCone_π_app]
  change Spec.map (CommRingCat.ofHom (shStageMap R Ω i).toRingHom) ≫
    Spec.algebraMap R ((StrictHenselization.diagram R Ω).obj i.unop) = _
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact (shStageMap R Ω i).commutes r

private abbrev shOverDiagram := Over.lift (shSchemeDiagram R Ω) (shSchemeBaseMap R Ω)

private abbrev shOverCone : Cone (shOverDiagram R Ω) :=
  Over.liftCone (shSchemeDiagram R Ω) (shSchemeBaseMap R Ω) (shSchemeCone R Ω)
    (Spec.algebraMap R (StrictHenselization.algebra R Ω)) (shSchemeCone_π_app_comp_base R Ω)

private def isLimit_shOverCone : IsLimit (shOverCone R Ω) := by
  have : Nonempty (shIndex R Ω) := IsCofiltered.nonempty
  exact Over.isLimitLiftCone _ _ _ _ _ (isLimit_shSchemeCone R Ω)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem exists_shDiagram_factor_finite_sections
    {ι : Type*} [Finite ι] {X : ι → Scheme.{u}}
    (f : ∀ a, X a ⟶ Spec (.of R)) [∀ a, LocallyOfFinitePresentation (f a)]
    (s : ∀ a, Spec (.of (StrictHenselization.algebra R Ω)) ⟶ X a)
    (hs : ∀ a, s a ≫ f a = Spec.algebraMap R (StrictHenselization.algebra R Ω)) :
    ∃ (j : shIndex R Ω) (t : ∀ a, (shSchemeDiagram R Ω).obj j ⟶ X a),
      ∀ a, (shSchemeCone R Ω).π.app j ≫ t a = s a ∧ t a ≫ f a = (shSchemeBaseMap R Ω).app j := by
  classical
  let J := shIndex R Ω
  let D := shSchemeDiagram R Ω
  let c := shSchemeCone R Ω
  let b := shSchemeBaseMap R Ω
  have hAff : ∀ {i j : J} (m : i ⟶ j), IsAffineHom (D.map m) := by
    intro i j m
    change IsAffineHom (Spec.map (CommRingCat.ofHom
      ((StrictHenselization.diagram R Ω).map m.unop).hom.toRingHom))
    infer_instance
  have hqc (i : J) : CompactSpace (D.obj i) :=
    inferInstanceAs (CompactSpace (Spec (.of ((StrictHenselization.diagram R Ω).obj i.unop))))
  have hqs (i : J) : QuasiSeparatedSpace (D.obj i) :=
    inferInstanceAs (QuasiSeparatedSpace (Spec (.of ((StrictHenselization.diagram R Ω).obj i.unop))))
  have he (a : ι) : c.π ≫ b = (Functor.const J).map (s a ≫ f a) := by
    ext i
    change c.π.app i ≫ b.app i = s a ≫ f a
    exact (shSchemeCone_π_app_comp_base R Ω i).trans (hs a).symm
  choose i t h₁ h₂ using fun a ↦
    Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation D b (f a)
      c (isLimit_shSchemeCone R Ω) (s a) (he a)
  let j₀ : J := IsCofiltered.nonempty.some
  let u (a : ι) : IsCofiltered.min (i a) j₀ ⟶ j₀ := IsCofiltered.minToRight (i a) j₀
  obtain ⟨j, _, v, _⟩ := IsCofiltered.wideCospan u
  let w (a : ι) : j ⟶ i a := v a ≫ IsCofiltered.minToLeft _ _
  refine ⟨j, fun a ↦ D.map (w a) ≫ t a, fun a ↦ ⟨?_, ?_⟩⟩
  · rw [← Category.assoc, c.w, h₁]
  · calc
      (D.map (w a) ≫ t a) ≫ f a =
          D.map (w a) ≫ b.app (i a) := by rw [Category.assoc, h₂]
      _ = b.app j := by
        exact (b.naturality (w a)).trans
          (show b.app j ≫ 𝟙 (Spec (.of R)) = b.app j from Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
/-- Finitely many sections of locally finitely presented schemes over
the strict Henselization come from the same affine étale neighbourhood
of the original base. -/
theorem exists_factor_finite_sections_at_strictHenselization_etaleStage
    {ι : Type*} [Finite ι] {X : ι → Scheme.{u}}
    (f : ∀ a, X a ⟶ Spec (.of R)) [∀ a, LocallyOfFinitePresentation (f a)]
    (s : ∀ a, Spec (.of (StrictHenselization.algebra R Ω)) ⟶ X a)
    (hs : ∀ a, s a ≫ f a = Spec.algebraMap R (StrictHenselization.algebra R Ω)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (g : B →ₐ[R] StrictHenselization.algebra R Ω)
      (t : ∀ a, Spec (.of B) ⟶ X a),
      ∀ a, Spec.map (CommRingCat.ofHom g.toRingHom) ≫ t a = s a ∧
        t a ≫ f a = Spec.algebraMap R B := by
  obtain ⟨j, t, h⟩ := exists_shDiagram_factor_finite_sections R Ω f s hs
  let B := (StrictHenselization.diagram R Ω).obj j.unop
  have hB : Algebra.Etale R B := StrictHenselization.Neighbourhood.etale R Ω
    ((equivSmallModel (StrictHenselization.Neighbourhood R Ω)).inverse.obj j.unop)
  refine ⟨B, inferInstance, inferInstance, hB, shStageMap R Ω j, t, fun a ↦ ⟨?_, (h a).2⟩⟩
  rw [← shSchemeCone_π_app]
  exact (h a).1

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- A finite system of sections and an open covering condition that
commutes with base change descend together to an affine étale neighbourhood
of the strict Henselization. The opens live on a fixed quasi-compact
scheme after base change. -/
theorem exists_etaleStage_of_finite_sections_and_cover
    {ι : Type*} [Finite ι] (X : ι → Over (Spec (.of R)))
    [∀ a, LocallyOfFinitePresentation (X a).hom]
    {Q : Scheme.{u}} (q : Q ⟶ Spec (.of R)) [QuasiCompact q]
    (U : ∀ (T : Over (Spec (.of R))), (∀ a, T ⟶ X a) → ((Over.pullback q).obj T).left.Opens)
    (hU : ∀ {T V : Over (Spec (.of R))} (b : V ⟶ T) (t : ∀ a, T ⟶ X a),
      U V (fun a ↦ b ≫ t a) = ((Over.pullback q).map b).left ⁻¹ᵁ U T t)
    (s : ∀ a, Over.mk (Spec.algebraMap R (StrictHenselization.algebra R Ω)) ⟶ X a)
    (hs : U _ s = ⊤) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (g : B →ₐ[R] StrictHenselization.algebra R Ω)
      (t : ∀ a, Over.mk (Spec.algebraMap R B) ⟶ X a),
      (∀ a, Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (t a).left = (s a).left) ∧
        U _ t = ⊤ := by
  classical
  let C := shOverCone R Ω
  let A := shOverDiagram R Ω
  let G := Over.pullback q
  let F := G ⋙ Over.forget Q
  let D := A ⋙ F
  let c := F.mapCone C
  have hc : IsLimit c := isLimitOfPreserves F (isLimit_shOverCone R Ω)
  have hAff : ∀ {i j : shIndex R Ω} (m : i ⟶ j), IsAffineHom (D.map m) := by
    intro i j m
    apply MorphismProperty.overPullbackMap (P := @IsAffineHom) q (A.map m)
    change IsAffineHom (Spec.map (CommRingCat.ofHom
      ((StrictHenselization.diagram R Ω).map m.unop).hom.toRingHom))
    infer_instance
  have hqc (i : shIndex R Ω) : CompactSpace (D.obj i) := by
    let b := (A.obj i).hom
    have : CompactSpace (A.obj i).left :=
      inferInstanceAs (CompactSpace (Spec (.of ((StrictHenselization.diagram R Ω).obj i.unop))))
    have : QuasiCompact (pullback.fst b q) := inferInstance
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.fst b q)
  obtain ⟨i, t, ht⟩ := exists_shDiagram_factor_finite_sections R Ω (fun a ↦ (X a).hom)
    (fun a ↦ (s a).left) (fun a ↦ Over.w (s a))
  let t' (a : ι) : A.obj i ⟶ X a := Over.homMk (t a) (ht a).2
  have hst : (fun a ↦ C.π.app i ≫ t' a) = s := by
    funext a
    exact Over.OverMorphism.ext (ht a).1
  have hu : c.π.app i ⁻¹ᵁ U (A.obj i) t' = ⊤ := by
    change (G.map (C.π.app i)).left ⁻¹ᵁ U _ t' = ⊤
    rw [← hU, hst]
    exact hs
  obtain ⟨j, m, hm⟩ := AlgebraicGeometry.exists_map_eq_top D c hc _ hu
  let B := (StrictHenselization.diagram R Ω).obj j.unop
  have hB : Algebra.Etale R B := StrictHenselization.Neighbourhood.etale R Ω
    ((equivSmallModel (StrictHenselization.Neighbourhood R Ω)).inverse.obj j.unop)
  let t'' (a : ι) : A.obj j ⟶ X a := A.map m ≫ t' a
  refine ⟨B, inferInstance, inferInstance, hB, shStageMap R Ω j, t'', ?_, ?_⟩
  · intro a
    rw [← shSchemeCone_π_app]
    change (C.π.app j ≫ t'' a).left = (s a).left
    rw [show C.π.app j ≫ t'' a = C.π.app i ≫ t' a from by
      change C.π.app j ≫ A.map m ≫ t' a = _
      rw [← Category.assoc, C.w],
      congrFun hst a]
  · change U (A.obj j) (fun a ↦ A.map m ≫ t' a) = ⊤
    rw [hU]
    exact hm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- A finitely presented scheme over the strict Henselization is a
base change of a finitely presented scheme over an affine étale
neighbourhood of the original base. -/
theorem exists_isPullback_at_strictHenselization_etaleStage
    {X : Scheme.{u}} (f : X ⟶ Spec (.of (StrictHenselization.algebra R Ω)))
    [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (g : B →ₐ[R] StrictHenselization.algebra R Ω)
      (Y : Scheme.{u}) (q : Y ⟶ Spec (.of B))
      (_ : LocallyOfFinitePresentation q) (_ : QuasiCompact q) (_ : QuasiSeparated q)
      (a : X ⟶ Y), IsPullback a f q (Spec.map (CommRingCat.ofHom g.toRingHom)) := by
  classical
  let I := (SmallModel (StrictHenselization.Neighbourhood R Ω))ᵒᵖ
  have : IsFiltered (SmallModel (StrictHenselization.Neighbourhood R Ω)) :=
    IsFiltered.of_equivalence (equivSmallModel (StrictHenselization.Neighbourhood R Ω))
  let hC : IsCofiltered I := inferInstanceAs
    (IsCofiltered (SmallModel (StrictHenselization.Neighbourhood R Ω))ᵒᵖ)
  let D := shSchemeDiagram R Ω
  have hAff : ∀ {i j : I} (b : i ⟶ j), IsAffineHom (D.map b) := by
    intro i j b
    change IsAffineHom (Spec.map (CommRingCat.ofHom
      ((StrictHenselization.diagram R Ω).map b.unop).hom.toRingHom))
    infer_instance
  let i₀ : I := hC.nonempty.some
  have : CompactSpace (D.obj i₀) := inferInstanceAs
    (CompactSpace (Spec (CommRingCat.of ((StrictHenselization.diagram R Ω).obj i₀.unop))))
  have : QuasiSeparatedSpace (D.obj i₀) := inferInstanceAs
    (QuasiSeparatedSpace (Spec (CommRingCat.of ((StrictHenselization.diagram R Ω).obj i₀.unop))))
  obtain ⟨i, Y, q, hq, hqc, hqs, a, hPb⟩ :=
    @IsLimit.exists_isPullback_of_finitePresentation _ _ hC D hAff (shSchemeCone R Ω)
      (isLimit_shSchemeCone R Ω) i₀ inferInstance inferInstance X f inferInstance inferInstance inferInstance
  let B := (StrictHenselization.diagram R Ω).obj i.unop
  have hB : Algebra.Etale R B := StrictHenselization.Neighbourhood.etale R Ω
    ((equivSmallModel (StrictHenselization.Neighbourhood R Ω)).inverse.obj i.unop)
  let g : B →ₐ[R] StrictHenselization.algebra R Ω :=
    (StrictHenselization.algebraIsoColimitDiagram R Ω).inv.hom.comp
      (colimit.ι (StrictHenselization.diagram R Ω) i.unop).hom
  have hg : (shSchemeCone R Ω).π.app i = Spec.map (CommRingCat.ofHom g.toRingHom) := by
    exact (Spec.map_comp _ _).symm
  refine ⟨B, inferInstance, inferInstance, hB, g, Y, q, hq, hqc, hqs, a, ?_⟩
  rw [← hg]
  exact hPb

#print axioms exists_isPullback_at_strictHenselization_etaleStage
#print axioms exists_factor_finite_sections_at_strictHenselization_etaleStage
#print axioms exists_etaleStage_of_finite_sections_and_cover

end
end GonalityDensity
