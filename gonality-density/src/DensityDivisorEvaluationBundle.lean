import DensityAffinePushforwardBaseChange
import DensityGrassmannianEvaluation
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Finite

/-! # Restriction of sections to a finite flat divisor -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry Scheme Scheme.Modules

namespace GonalityDensity

set_option autoImplicit false
set_option Elab.async false

noncomputable section

universe u

section Restriction

variable {k : Type u} [Field k] {C H D : Scheme.{u}}
  (c : C ⟶ Spec (.of k)) (h : H ⟶ Spec (.of k))
  (L : InvertibleSheaf C)

local notation "Y" => pullback h c
local notation "p" => pullback.fst h c
local notation "g" => pullback.snd h c

/-- The vector space of global sections of the fixed invertible sheaf. -/
abbrev curveEvaluationSections : ModuleCat.{u} k :=
  moduleSpecΓFunctor.obj ((pushforward c).obj L.obj)

/-- The pulled-back global-section bundle maps canonically to the relative sections. -/
def curveEvaluationSource :
    (Scheme.Modules.pullback h).obj (tilde (curveEvaluationSections c L)) ⟶
      (pushforward p).obj ((Scheme.Modules.pullback g).obj L.obj) :=
  (Scheme.Modules.pullback h).map (((pushforward c).obj L.obj).fromTildeΓ) ≫
    (pushforwardBaseChange (IsPullback.of_hasPullback h c).flip.toCommSq).app L.obj

set_option backward.isDefEq.respectTransparency false in
instance [QuasiCompact c] [QuasiSeparated c] : IsIso (curveEvaluationSource c h L) := by
  have : ((pushforward c).obj L.obj).IsQuasicoherent := inferInstance
  have htilde : IsIso ((pushforward c).obj L.obj).fromTildeΓ := inferInstance
  have hbc : IsIso
      ((pushforwardBaseChange (IsPullback.of_hasPullback h c).flip.toCommSq).app L.obj) :=
    isIso_pushforwardBaseChange_app (IsPullback.of_hasPullback h c).flip L.obj
  have : IsIso ((Scheme.Modules.pullback h).map ((pushforward c).obj L.obj).fromTildeΓ) :=
    Functor.map_isIso _ _
  unfold curveEvaluationSource
  infer_instance

variable (i : D ⟶ Limits.pullback h c)

/-- The sheaf map that restricts relative sections along the divisor embedding. -/
def relativeDivisorRestriction :
    (pushforward p).obj ((Scheme.Modules.pullback g).obj L.obj) ⟶
      (pushforward (i ≫ pullback.fst h c)).obj ((Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback g).obj L.obj)) :=
  (pushforward p).map ((pullbackPushforwardAdjunction i).unit.app ((Scheme.Modules.pullback g).obj L.obj)) ≫
    (pushforwardComp i p).hom.app ((Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback g).obj L.obj))

variable [IsFinite (i ≫ pullback.fst h c)] [Flat (i ≫ pullback.fst h c)] [LocallyOfFinitePresentation (i ≫ pullback.fst h c)]

/-- The vector bundle of sections of the restriction to the finite flat divisor. -/
def divisorEvaluationBundle : FiniteLocallyFreeSheaf H :=
  (FiniteLocallyFreeSheaf.pushforward (i ≫ pullback.fst h c)).obj ((InvertibleSheaf.toFiniteLocallyFree D).obj
    ((InvertibleSheaf.pullback i).obj ((InvertibleSheaf.pullback g).obj L)))

/-- The evaluation quotient before asserting its epimorphism property. -/
def divisorEvaluation :
    (Scheme.Modules.pullback h).obj (tilde (curveEvaluationSections c L)) ⟶
      (divisorEvaluationBundle c h L i).obj :=
  curveEvaluationSource c h L ≫ relativeDivisorRestriction c h L i

theorem divisorEvaluationBundle_rank (x : H) :
    (divisorEvaluationBundle c h L i).rank x = (i ≫ p).finrank x :=
  rank_pushforward_invertible_apply (i ≫ pullback.fst h c)
    ((InvertibleSheaf.pullback i).obj ((InvertibleSheaf.pullback g).obj L)) x

set_option backward.isDefEq.respectTransparency false in
theorem epi_divisorEvaluation [QuasiCompact c] [QuasiSeparated c]
    [Epi (relativeDivisorRestriction c h L i)] : Epi (divisorEvaluation c h L i) :=
  inferInstanceAs (Epi (curveEvaluationSource c h L ≫ relativeDivisorRestriction c h L i))

end Restriction

section FiniteSections

variable {k : Type u} [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  (j : C ⟶ projectiveLine k) [IsFinite j] [j.IsOver (Spec (.of k))] (L : InvertibleSheaf C)

set_option backward.isDefEq.respectTransparency false in
include j in
/-- A line bundle on a curve finite over the projective line has finitely many sections. -/
theorem finite_curveEvaluationSections :
    Module.Finite k (curveEvaluationSections (C ↘ Spec (.of k)) L) := by
  have hF : Module.Finite k (Cohomology L.obj 0) :=
    finite_cohomology_of_isFinite_to_projectiveLine k j L.obj 0
  let F := (pushforward (C ↘ Spec (.of k))).obj L.obj
  have hs : (C ↘ Spec (.of k)).IsOver (Spec (.of k)) := ⟨by simp⟩
  let e := ((C ↘ Spec (.of k)).cohomologyZeroPushforwardBaseLinearEquiv (R := k) L.obj).symm.trans
    ((cohomologyZeroBaseLinearEquiv k (Spec (.of k)) F).trans F.globalSectionsModuleSpecΓLinearEquiv)
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

end FiniteSections

#print axioms curveEvaluationSource
#print axioms divisorEvaluation
#print axioms divisorEvaluationBundle_rank
#print axioms epi_divisorEvaluation
#print axioms finite_curveEvaluationSections

end
end GonalityDensity
