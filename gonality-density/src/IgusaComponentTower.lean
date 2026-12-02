import IgusaComponentBranch
import IgusaBranchProjection
import TauCeti.AlgebraicGeometry.Scheme.FunctionField

/-! # The Igusa function-field tower over its constant field -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaPrimitiveChart IgusaPrimitiveDivisor IgusaFullLevelUniversal IgusaPrincipalMass

namespace IgusaComponentTower
noncomputable section
universe u

variable (K : Type u) [Field K] (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    (x : fullLevelScheme K N) (p : ℕ) [Fact p.Prime] [CharP K p]

private abbrev S := component K N hN hlevel x
private abbrev E := (componentFamily K N hN hlevel x).curve
private abbrev h := componentChar K N hN hlevel x p

abbrev X (n : ℕ) := componentPrimitive K N hN hlevel x p n
abbrev f (n : ℕ) := primitiveForget (E K N hN hlevel x) p (h K N hN hlevel x p) n

instance levelOver (n : ℕ) : (X K N hN hlevel x p n).Over (Spec (.of K)) :=
  ⟨componentPrimitiveMap K N hN hlevel x p n ≫ componentInclusion K N hN hlevel x ≫
    (fullLevelSchemeOver K N hN hlevel).hom⟩

instance forget_over (n : ℕ) : (f K N hN hlevel x p n).IsOver (Spec (.of K)) := by
  constructor
  change _ ≫ (structureMap _ _ _ n ≫ _) = structureMap _ _ _ (n+1) ≫ _
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (IgusaChartAction.residualForget _ _ _ n)))

abbrev B (n : ℕ) := IgusaComponentBranch.branchRing K N hN hlevel x p n

/-- The canonical projection from the local primitive spectrum to the integral global level. -/
abbrev j (n : ℕ) : Spec (B K N hN hlevel x p n) ⟶ X K N hN hlevel x p n :=
  IgusaBranchProjection.fromRing (FamilyPullback.canonical (E K N hN hlevel x) (IgusaComponentBranch.localMap K N hN hlevel x)) p
    (h K N hN hlevel x p) n

instance j_dominant (n : ℕ) : IsDominant (j K N hN hlevel x p n) := by
  let g := IgusaComponentBranch.localMap K N hN hlevel x
  have : IsReduced (componentFamily K N hN hlevel x).base := inferInstanceAs (IsReduced (S K N hN hlevel x))
  exact @IgusaBranchProjection.dominant _ _ _ g _ _ (FamilyPullback.canonical _ g) p _ _ _
    (IgusaComponentBranch.localMap_dominant K N hN hlevel x) (IgusaComponentBranch.localMap_qc K N hN hlevel x) n

instance j_preimmersion (n : ℕ) : IsPreimmersion (j K N hN hlevel x p n) :=
  @IgusaBranchProjection.preimmersion _ _ _ _ _ _ (FamilyPullback.canonical _ _) p _ _
    (IgusaComponentBranch.localMap_preimmersion K N hN hlevel x) n

abbrev stepAlgebra (n : ℕ) : Algebra (B K N hN hlevel x p n) (B K N hN hlevel x p (n+1)) :=
  (primitiveForget (IgusaComponentBranch.family K N hN hlevel x) p
    (IgusaComponentBranch.charLocal K N hN hlevel x p) n).appTop.hom.toAlgebra

/-- The arithmetic transition on local functions lies over the actual modular forgetful map. -/
abbrev j_forget (n : ℕ) :=
  IgusaBranchProjection.forget_appTop
    (FamilyPullback.canonical (E K N hN hlevel x) (IgusaComponentBranch.localMap K N hN hlevel x))
    p (h K N hN hlevel x p) n

/-- The place defined by the closed point of the branch ring lies over the original marked point. -/
theorem j_center (n : ℕ) [IsLocalRing (B K N hN hlevel x p n)] :
    componentInclusion K N hN hlevel x
      (componentPrimitiveMap K N hN hlevel x p n (j K N hN hlevel x p n (closedPoint _))) = x := by
  let g := IgusaComponentBranch.localMap K N hN hlevel x
  let F := E K N hN hlevel x
  let Q := FamilyPullback.canonical F g
  let A := IgusaComponentBranch.stalkBase K N x
  have hA : IsLocalRing A := inferInstanceAs (IsLocalRing ((fullLevelScheme K N).presheaf.stalk x))
  have hc := @IgusaBranchProjection.center _ A _ g F (F.baseChange g) Q p _ (h K N hN hlevel x p) hA
    n (inferInstanceAs (IsLocalRing (B K N hN hlevel x p n)))
  let i := componentInclusion K N hN hlevel x
  have hi : g ≫ i = (fullLevelScheme K N).fromSpecStalk x := Scheme.Opens.fromSpecStalkOfMem_ι _ _ _
  exact (congrArg i hc).trans ((congrArg (fun m => m (closedPoint A)) hi).trans Scheme.fromSpecStalk_closedPoint)

/-- The primitive levels are one-variable function fields over the ground field. -/
theorem oneVariable (n : ℕ) [IsIntegral (X K N hN hlevel x p n)] :
    IsFunctionField K (X K N hN hlevel x p n).functionField := by
  let i := componentPrimitiveMap K N hN hlevel x p n
  let m := componentInclusion K N hN hlevel x ≫ (fullLevelSchemeOver K N hN hlevel).hom
  have : SmoothOfRelativeDimension 1 m := component_smooth K N hN hlevel x
  have : LocallyOfFiniteType m := (component_finiteType_quasiSeparated K N hN hlevel x).1
  have : IsFinite i := (componentPrimitive_finite_flat K N hN hlevel x p n).1
  have : Surjective i := IgusaPrimitiveDivisor.surjective _ _ _ _
  have : LocallyOfFiniteType ((X K N hN hlevel x p n) ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (i ≫ m))
  apply (isFunctionField_functionField_iff K).mpr
  rw [i.topologicalKrullDim_eq_of_isClosedMap_of_surjective i.isClosedMap]
  exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension m

end
end IgusaComponentTower
