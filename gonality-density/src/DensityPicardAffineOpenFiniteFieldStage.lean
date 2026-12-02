import TauCeti.FieldTheory.IntermediateField.FilteredColimit
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.CategoryTheory.Limits.Preserves.Over
import TauCeti.CategoryTheory.Comma.Over

/-!
# Affine opens appear over finite field extensions

For a quasi-separated scheme over a field, an affine open after an
algebraic field extension descends to a finite subextension. The stage
comparison remains surjective and respects projection to the original
scheme.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti Scheme

namespace GonalityDensity

noncomputable section

universe u

variable (k L : Type u) [Field k] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]

private abbrev finiteFieldIndex := (TauCeti.IntermediateField.FiniteSubextension k L)ᵒᵖ

private abbrev finiteFieldSpecDiagram :=
  (TauCeti.IntermediateField.finiteSubextensionDiagram k L).op ⋙ Scheme.Spec

private abbrev finiteFieldSpecCone : Cone (finiteFieldSpecDiagram k L) :=
  Scheme.Spec.mapCone (TauCeti.IntermediateField.finiteSubextensionCocone k L).op

private abbrev finiteFieldSpecBaseMap : finiteFieldSpecDiagram k L ⟶
    (Functor.const _).obj (Spec (.of k)) where
  app i := Spec.algebraMap k i.unop.val
  naturality i j m := by
    change Spec.map (CommRingCat.ofHom (_root_.IntermediateField.inclusion
      (leOfHom m.unop)).toRingHom) ≫ Spec.algebraMap k j.unop.val =
        Spec.algebraMap k i.unop.val ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp]
    congr 1

omit [Algebra.IsAlgebraic k L] in
private theorem finiteFieldSpecCone_π_app_comp_base (i : finiteFieldIndex k L) :
    (finiteFieldSpecCone k L).π.app i ≫ (finiteFieldSpecBaseMap k L).app i =
      Spec.algebraMap k L := by
  change Spec.algebraMap i.unop.val L ≫ Spec.algebraMap k i.unop.val = _
  rw [← Spec.map_comp]
  congr 1

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- An affine open of a quasi-separated scheme over an algebraic
extension is the preimage of an affine open at a finite field stage. -/
theorem exists_affineOpen_at_finite_algebraic_subextension
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [QuasiSeparated f]
    (U : (pullback (Spec.algebraMap k L) f).Opens) (hU : IsAffineOpen U) :
    ∃ E : TauCeti.IntermediateField.FiniteSubextension k L,
      ∃ V : (pullback (Spec.algebraMap k E.val) f).Opens, IsAffineOpen V ∧
        ∃ g : pullback (Spec.algebraMap k L) f ⟶ pullback (Spec.algebraMap k E.val) f,
          Surjective g ∧
            g ≫ pullback.snd (Spec.algebraMap k E.val) f =
              pullback.snd (Spec.algebraMap k L) f ∧ g ⁻¹ᵁ V = U := by
  let D := finiteFieldSpecDiagram k L
  let c := finiteFieldSpecCone k L
  let t := finiteFieldSpecBaseMap k L
  let c' := Over.liftCone D t c (Spec.algebraMap k L) (finiteFieldSpecCone_π_app_comp_base k L)
  have : IsCofiltered (finiteFieldIndex k L) :=
    inferInstanceAs (IsCofiltered (TauCeti.IntermediateField.FiniteSubextension k L)ᵒᵖ)
  have : Nonempty (finiteFieldIndex k L) := IsCofiltered.nonempty
  have hc : IsLimit c :=
    isLimitOfPreserves _ (TauCeti.IntermediateField.isColimitFiniteSubextensionCocone k L).op
  have hc' : IsLimit c' := Over.isLimitLiftCone _ _ _ _ _ hc
  let F := Over.pullback f ⋙ Over.forget X
  let D' := Over.lift D t ⋙ F
  let C := F.mapCone c'
  have hC : IsLimit C := isLimitOfPreserves F hc'
  have hD' {i j : finiteFieldIndex k L} (a : i ⟶ j) : IsAffineHom (D'.map a) := by
    apply MorphismProperty.overPullbackMap (P := @IsAffineHom) f ((Over.lift D t).map a)
    change IsAffineHom (Spec.map (CommRingCat.ofHom
      (_root_.IntermediateField.inclusion (leOfHom a.unop)).toRingHom))
    infer_instance
  have hQS (i : finiteFieldIndex k L) : QuasiSeparatedSpace (D'.obj i) := by
    have : QuasiSeparated (pullback.fst (Spec.algebraMap k i.unop.val) f) := inferInstance
    exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst (Spec.algebraMap k i.unop.val) f)
  obtain ⟨i, V, hV, hg⟩ := AlgebraicGeometry.exists_isAffineOpen_preimage_eq D' C hC U hU
  let g := C.π.app i
  let a := c'.π.app i
  have ha : Surjective a.left := by
    change Surjective (Spec.algebraMap i.unop.val L)
    exact ⟨fun y ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  have hp := Over.isPullback_pullback_map_left f a
  have hsurj : Surjective g := MorphismProperty.of_isPullback hp.flip ha
  exact ⟨i.unop, V, hV, g, hsurj, Over.w ((Over.pullback f).map a), hg⟩

#print axioms exists_affineOpen_at_finite_algebraic_subextension

end
end GonalityDensity
