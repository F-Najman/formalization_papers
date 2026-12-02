import TauCeti.AlgebraicGeometry.Limits.Descent
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.FieldTheory.IntermediateField.FilteredColimit

/-!
# Finitely presented schemes and projections over finite subextensions
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]

local notation "B" => Spec (CommRingCat.of k)
local notation "BΩ" => Spec (CommRingCat.of Ω)
local notation "Stage" => (TauCeti.IntermediateField.FiniteSubextension k Ω)ᵒᵖ

abbrev quotientFiniteExtensionDiagram : Stage ⥤ Scheme.{u} :=
  (TauCeti.IntermediateField.finiteSubextensionDiagram k Ω).op ⋙ Scheme.Spec

abbrev quotientFiniteExtensionCone : Cone (quotientFiniteExtensionDiagram k Ω) :=
  Scheme.Spec.mapCone (TauCeti.IntermediateField.finiteSubextensionCocone k Ω).op

local notation "D" => quotientFiniteExtensionDiagram k Ω
local notation "K" => quotientFiniteExtensionCone k Ω

def quotientFiniteExtensionLimit : IsLimit K :=
  isLimitOfPreserves Scheme.Spec
    (TauCeti.IntermediateField.isColimitFiniteSubextensionCocone k Ω).op

omit [Algebra.IsAlgebraic k Ω] in
private theorem finiteExtensionMap_isAffine {i j : Stage} (f : i ⟶ j) : IsAffineHom ((D).map f) := by
  change IsAffineHom (Spec.map _)
  infer_instance

private instance finiteExtension_compact (i : Stage) : CompactSpace ((D).obj i) :=
  inferInstanceAs (CompactSpace (Spec (CommRingCat.of i.unop.val)))

private instance finiteExtension_quasiSeparated (i : Stage) : QuasiSeparatedSpace ((D).obj i) :=
  inferInstanceAs (QuasiSeparatedSpace (Spec (CommRingCat.of i.unop.val)))

attribute [local instance] finiteExtensionMap_isAffine

set_option backward.isDefEq.respectTransparency false in
/-- Every finitely presented scheme over an algebraic extension has a model
over a finite subextension, with the exact scheme-theoretic base change. -/
theorem exists_finiteExtension_model (P : Over BΩ)
    [LocallyOfFinitePresentation P.hom] [QuasiCompact P.hom] [QuasiSeparated P.hom] :
    ∃ (i : Stage) (Q : Over ((D).obj i)),
      LocallyOfFinitePresentation Q.hom ∧ QuasiCompact Q.hom ∧ QuasiSeparated Q.hom ∧
        Nonempty ((Over.pullback ((K).π.app i)).obj Q ≅ P) := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty Stage)
  obtain ⟨i, Y, p, hfp, hqc, hqs, a, h⟩ :=
    (quotientFiniteExtensionLimit k Ω).exists_isPullback_of_finitePresentation i₀ P.hom
  let Q := Over.mk p
  refine ⟨i, Q, hfp, hqc, hqs, ⟨(Over.isoMk h.isoPullback ?_).symm⟩⟩
  exact h.isoPullback_hom_snd

set_option backward.isDefEq.respectTransparency false in
/-- An arrow between two models over one finite extension which is defined
over an algebraic extension descends to another finite extension. -/
theorem exists_finiteExtension_lift {i : Stage} {X Y : Over ((D).obj i)}
    [QuasiCompact X.hom] [QuasiSeparated X.hom] [LocallyOfFinitePresentation Y.hom]
    (q : (Over.pullback ((K).π.app i)).obj X ⟶ (Over.pullback ((K).π.app i)).obj Y) :
    ∃ (j : Stage) (f : j ⟶ i), (K).LiftsAlong q f :=
  (quotientFiniteExtensionLimit k Ω).exists_overPullback_map_comp_eq q

abbrev quotientStageStructure (i : Stage) : (D).obj i ⟶ B := Spec.algebraMap k i.unop.val

omit [Algebra.IsAlgebraic k Ω] in
theorem quotientStageStructure_comp {i j : Stage} (f : i ⟶ j) :
    (D).map f ≫ quotientStageStructure k Ω j = quotientStageStructure k Ω i := by
  exact Spec.map_algHom_comp_map_algebraMap
    (IntermediateField.inclusion (leOfHom f.unop) : j.unop.val →ₐ[k] i.unop.val)

omit [Algebra.IsAlgebraic k Ω] in
theorem quotientStageProjection_comp (i : Stage) :
    (K).π.app i ≫ quotientStageStructure k Ω i = Spec.algebraMap k Ω :=
  Spec.algebraMap_comp_algebraMap k i.unop.val Ω

#print axioms quotientFiniteExtensionLimit
#print axioms exists_finiteExtension_model
#print axioms exists_finiteExtension_lift
#print axioms quotientStageStructure_comp
#print axioms quotientStageProjection_comp

end
end GonalityDensity
