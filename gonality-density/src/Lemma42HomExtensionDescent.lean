import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
import TauCeti.CategoryTheory.Monoidal.Grp.OfMap
import TauCeti.CategoryTheory.Comma.Over

/-! # Descent of a generic homomorphism along a smooth covering morphism -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open scoped Obj

namespace Lemma42

noncomputable section

universe u

variable {R K : Type u} [CommRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "b" => (Spec.algebraMap R K)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction to the generic fibre determines maps from a flat scheme into a
separated scheme. -/
theorem over_hom_ext_generic {T Y : Over (Spec (.of R))} [Flat T.hom] [IsSeparated Y.hom]
    {f g : T ⟶ Y} (h : (Over.pullback b).map f = (Over.pullback b).map g) : f = g := by
  apply Over.OverMorphism.ext
  apply ext_of_genericFiberι_eq R K (IsFractionRing.injective R K) T.hom Y.hom
    ((Over.w f).trans (Over.w g).symm)
  exact (Over.isPullback_pullback_map_left b f).w.symm.trans
    ((congrArg (fun z : (Over.pullback b).obj T ⟶ (Over.pullback b).obj Y ↦
      z.left ≫ genericFiberι R K Y.hom) h).trans (Over.isPullback_pullback_map_left b g).w)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- If a map of generic fibres acquires an extension on a flat surjective
cover locally of finite presentation, it extends uniquely over the original source. -/
theorem existsUnique_extend_generic_hom_of_cover {V A J : Over (Spec (.of R))}
    [Flat A.hom] [IsSeparated J.hom] (d : V ⟶ A)
    [Flat d.left] [Surjective d.left] [LocallyOfFinitePresentation d.left]
    (m : V ⟶ J) (i : (Over.pullback b).obj A ⟶ (Over.pullback b).obj J)
    (hη : (Over.pullback b).map m = (Over.pullback b).map d ≫ i) :
    ∃! n : A ⟶ J, (Over.pullback b).map n = i := by
  let p₁ := pullback.fst d.left d.left
  let p₂ := pullback.snd d.left d.left
  let W := Over.mk (p₁ ≫ V.hom)
  let w₁ : W ⟶ V := Over.homMk p₁ rfl
  let w₂ : W ⟶ V := Over.homMk p₂ (by
    change p₂ ≫ V.hom = p₁ ≫ V.hom
    rw [← Over.w d, ← Category.assoc, ← (pullback.condition (f := d.left) (g := d.left)),
      Category.assoc])
  have hW : Flat W.hom := by
    change Flat (p₁ ≫ V.hom)
    rw [← Over.w d, ← Category.assoc]
    infer_instance
  have hw : w₁ ≫ d = w₂ ≫ d := Over.OverMorphism.ext pullback.condition
  have hpair : w₁ ≫ m = w₂ ≫ m := by
    apply over_hom_ext_generic (R := R) (K := K) (f := w₁ ≫ m) (g := w₂ ≫ m)
    rw [Functor.map_comp, Functor.map_comp, hη, ← Category.assoc, ← Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, hw]
  have hc : ∀ {Z : Scheme.{u}} (a c : Z ⟶ V.left),
      a ≫ d.left = c ≫ d.left → a ≫ m.left = c ≫ m.left := by
    intro Z a c h
    let l := pullback.lift a c h
    have hl₁ : l ≫ p₁ = a := pullback.lift_fst _ _ _
    have hl₂ : l ≫ p₂ = c := pullback.lift_snd _ _ _
    have hp : p₁ ≫ m.left = p₂ ≫ m.left := congrArg Over.Hom.left hpair
    rw [← hl₁, ← hl₂, Category.assoc, Category.assoc, hp]
  let n' := EffectiveEpi.desc d.left m.left hc
  have hn' : d.left ≫ n' = m.left := EffectiveEpi.fac d.left m.left hc
  let n : A ⟶ J := Over.homMk n' (by
    apply (cancel_epi d.left).mp
    rw [← Category.assoc, hn', Over.w m, Over.w d])
  have hn : d ≫ n = m := Over.OverMorphism.ext hn'
  let D := (Over.pullback b).map d
  have hDpb := (Over.isPullback_pullback_map_left b d).flip
  have : Flat D.left := MorphismProperty.of_isPullback (P := @Flat) hDpb inferInstance
  have : Surjective D.left := MorphismProperty.of_isPullback (P := @Surjective) hDpb inferInstance
  have : LocallyOfFinitePresentation D.left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hDpb inferInstance
  have : Epi D := Over.epi_of_epi_left D
  have hmap : (Over.pullback b).map n = i := by
    apply (cancel_epi D).mp
    change (Over.pullback b).map d ≫ (Over.pullback b).map n = _
    rw [← Functor.map_comp, hn, hη]
  exact ⟨n, hmap, fun n₁ hn₁ ↦ over_hom_ext_generic (R := R) (K := K) (hn₁.trans hmap.symm)⟩

set_option backward.isDefEq.respectTransparency false in
/-- An extension of a generic homomorphism between flat group schemes is a
homomorphism if the target is separated. -/
theorem isMonHom_of_isMonHom_generic (A J : Grp (Over (Spec (.of R))))
    [Flat A.X.hom] [IsSeparated J.X.hom] (i : A.X ⟶ J.X)
    (h : IsMonHom (M := ((Over.pullback b).mapGrp.obj A).X)
      (N := ((Over.pullback b).mapGrp.obj J).X) ((Over.pullback b).map i)) : IsMonHom i := by
  let F := Over.pullback b
  obtain ⟨h₁, h₂⟩ := (F.isMonHom_map_iff_map_eq i).mp h
  have : Flat (𝟙_ (Over (Spec (.of R)))).hom := inferInstanceAs (Flat (𝟙 (Spec (.of R))))
  have : Flat (A.X ⊗ A.X).hom := by
    change Flat (pullback.fst A.X.hom A.X.hom ≫ A.X.hom)
    infer_instance
  exact ⟨over_hom_ext_generic (R := R) (K := K) h₁, over_hom_ext_generic (R := R) (K := K) h₂⟩

#print axioms over_hom_ext_generic
#print axioms existsUnique_extend_generic_hom_of_cover
#print axioms isMonHom_of_isMonHom_generic

end
end Lemma42
