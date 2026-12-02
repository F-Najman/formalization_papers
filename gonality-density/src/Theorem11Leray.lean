import Theorem11HorizontalDivisor
import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Linear
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite

/-! # Finiteness of first cohomology by a projective modification -/

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry Scheme.Modules

namespace Theorem11
noncomputable section

universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X)

private def edge (M : Y.Modules) : Cohomology ((pushforward f).obj M) 1 →+ Cohomology M 1 :=
  Sheaf.H.lerayEdge ((Opens.map f.base).sheafAdjunctionContinuous AddCommGrpCat.{u} _ _)
      (f.base.pullbackConstantSheafIso (AddCommGrpCat.of (ULift.{u} ℤ))).inv ((Scheme.Modules.toSheaf Y).obj M) 1

/-- The degree-one Leray edge map, linear over the common base ring. -/
def lerayOneLinear (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    [f.IsOver (Spec (.of R))] (M : Y.Modules) :
    Cohomology ((pushforward f).obj M) 1 →ₗ[R] Cohomology M 1 where
  __ := edge f M
  map_smul' r x := by
    have hr : f.appTop (baseRingToGlobalSections R X r) = baseRingToGlobalSections R Y r := by
      rw [baseRingToGlobalSections_apply, baseRingToGlobalSections_apply,
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, HomIsOver.comp_over]
    change edge f M (r • x) = r • edge f M x
    simp only [base_smul_cohomology, cohomology_smul]
    rw [← hr, ← pushforward_map_globalSectionsSmul]
    exact Sheaf.H.lerayEdge_naturality ((Opens.map f.base).sheafAdjunctionContinuous AddCommGrpCat.{u} _ _)
      (f.base.pullbackConstantSheafIso (AddCommGrpCat.of (ULift.{u} ℤ))).inv
      ((Scheme.Modules.toSheaf Y).map
        (M.globalSectionsSmul (f.appTop (baseRingToGlobalSections R X r)))) x

theorem lerayOneLinear_injective (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    [Y.Over (Spec (.of R))] [f.IsOver (Spec (.of R))] (M : Y.Modules) :
    Function.Injective (lerayOneLinear f R M) := by
  change Function.Injective (edge f M)
  exact Sheaf.H.lerayEdge_one_injective ((Opens.map f.base).sheafAdjunctionContinuous AddCommGrpCat.{u} _ _)
      (f.base.pullbackConstantSheafIso (AddCommGrpCat.of (ULift.{u} ℤ))).inv ((Scheme.Modules.toSheaf Y).obj M)

/-- Over a Noetherian ring, first cohomology of a direct image from a projective
scheme is finite for quasi-coherent coefficients of finite type. -/
theorem finite_h1_pushforward_of_projective (R : Type u) [CommRing R] [IsNoetherianRing R]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [f.IsOver (Spec (.of R))]
    [Y.IsProjectiveOver R] (M : Y.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    Module.Finite R (Cohomology ((pushforward f).obj M) 1) :=
  Module.Finite.of_injective (lerayOneLinear f R M) (lerayOneLinear_injective f R M)

#print axioms finite_h1_pushforward_of_projective

end
end Theorem11
