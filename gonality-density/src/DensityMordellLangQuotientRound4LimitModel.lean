import TauCeti.AlgebraicGeometry.Limits.Descent

/-!
# Simultaneous finite-stage models for a scheme and a morphism
-/

open CategoryTheory Limits AlgebraicGeometry

namespace GonalityDensity

universe u

section

variable {I : Type u} [Category.{u} I] [hcof : IsCofiltered I]
  {D : I ⥤ Scheme.{u}} [haff : ∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]
  [hqc : ∀ i, CompactSpace (D.obj i)] [hqs : ∀ i, QuasiSeparatedSpace (D.obj i)]
  {c : Cone D} (hc : IsLimit c)
  {B : Scheme.{u}} (t : D ⟶ (Functor.const I).obj B) (π : c.pt ⟶ B)
  (ht : ∀ i, c.π.app i ≫ t.app i = π)

include hc hcof haff hqc hqs in
set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- A finitely presented scheme and a morphism from a ground model over an
affine-transition limit admit a simultaneous finite-stage model. -/
theorem exists_limit_model_and_map (i₀ : I) (X : Over B) (P : Over c.pt)
    [QuasiCompact X.hom] [QuasiSeparated X.hom]
    [LocallyOfFinitePresentation P.hom] [QuasiCompact P.hom] [QuasiSeparated P.hom]
    (q : (Over.pullback π).obj X ⟶ P) :
    ∃ (i : I) (Q : Over (D.obj i))
      (q₀ : (Over.pullback (t.app i)).obj X ⟶ Q)
      (e : (Over.pullback (c.π.app i)).obj Q ≅ P),
      (Over.pullback (c.π.app i)).map q₀ ≫ e.hom =
        (Over.pullbackCompIsoOfEq (ht i)).hom.app X ≫ q := by
  obtain ⟨i, Y₀, p, hfp, _, _, _, hP⟩ :=
    hc.exists_isPullback_of_finitePresentation i₀ P.hom
  let Q := Over.mk p
  let e : (Over.pullback (c.π.app i)).obj Q ≅ P :=
    (Over.isoMk hP.isoPullback hP.isoPullback_hom_snd).symm
  let Y := (Over.pullback (t.app i)).obj X
  let a := (Over.pullbackCompIsoOfEq (ht i)).hom.app X
  have : QuasiCompact Y.hom := inferInstanceAs (QuasiCompact (pullback.snd X.hom (t.app i)))
  have : QuasiSeparated Y.hom := inferInstanceAs (QuasiSeparated (pullback.snd X.hom (t.app i)))
  have : LocallyOfFinitePresentation Q.hom := hfp
  obtain ⟨j, f, h⟩ := hc.exists_overPullback_map_comp_eq
    (a ≫ q ≫ e.inv : (Over.pullback (c.π.app i)).obj Y ⟶ _)
  obtain ⟨v, hv⟩ := (Cone.liftsAlong_iff _ f).mp h
  have ht' : D.map f ≫ t.app i = t.app j := by simp [t.naturality f]
  let A := Over.pullbackCompIsoOfEq ht'
  let E := Over.pullbackCompIsoOfEq (c.w f)
  let F := Over.pullback (c.π.app j)
  refine ⟨j, (Over.pullback (D.map f)).obj Q, A.inv.app X ≫ v, E.app Q ≪≫ e, ?_⟩
  change F.map (A.inv.app X ≫ v) ≫ E.hom.app Q ≫ e.hom = _
  rw [Functor.map_comp, Category.assoc, ← Category.assoc (F.map v), hv]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hcmp : F.map (A.inv.app X) ≫ E.hom.app Y ≫ a =
      (Over.pullbackCompIsoOfEq (ht j)).hom.app X :=
    (Over.pullbackCompIsoOfEq_hom_app_eq (c.w f) ht' (ht i) (ht j) X).symm
  exact (reassoc_of% hcmp) q

end

#print axioms exists_limit_model_and_map

end GonalityDensity
