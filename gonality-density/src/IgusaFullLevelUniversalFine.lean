import IgusaPrincipalMassQuotient
import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree

/-!
# Fine moduli for full level away from the characteristic

For level three use the universal level-three normal form. For higher level the first
basis vector determines a point of exact order, giving a retract of the represented
problem of simultaneous full level and a point of exact order.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry

namespace IgusaFullLevelUniversal

noncomputable section

universe u

section Retract

variable {B : Scheme.{u}} {P Q : ModuliProblem B} {V : EllObj B}
  (η : P ⟶ Q) (R : (P ⊗ Q).RepresentableBy V)

private def graphHom {X : EllObj B} (α : P.obj (op X)) : X ⟶ V :=
  R.homEquiv.symm (α, η.app (op X) α)

private theorem homEquiv_graphHom {X : EllObj B} (α : P.obj (op X)) :
    R.homEquiv (graphHom η R α) = (α, η.app (op X) α) :=
  R.homEquiv.apply_symm_apply _

private def graphProjection : V ⟶ V :=
  graphHom η R (R.homEquiv (𝟙 V)).1

private theorem comp_graphProjection {X : EllObj B} (f : X ⟶ V) :
    f ≫ graphProjection η R = graphHom η R (R.homEquiv f).1 := by
  apply R.homEquiv.injective
  have hf := R.homEquiv_comp f (𝟙 V)
  rw [Category.comp_id] at hf
  rw [R.homEquiv_comp, graphProjection, homEquiv_graphHom, homEquiv_graphHom, hf]
  change (P.map f.op (R.homEquiv (𝟙 V)).1, Q.map f.op (η.app _ (R.homEquiv (𝟙 V)).1)) =
    (P.map f.op (R.homEquiv (𝟙 V)).1, η.app _ (P.map f.op (R.homEquiv (𝟙 V)).1))
  exact Prod.ext rfl (congrArg
    (fun m : P.obj (op V) ⟶ Q.obj (op X) ↦ m (R.homEquiv (𝟙 V)).1)
    (η.naturality f.op)).symm

private theorem graphHom_comp_graphProjection {X : EllObj B} (α : P.obj (op X)) :
    graphHom η R α ≫ graphProjection η R = graphHom η R α := by
  rw [comp_graphProjection, homEquiv_graphHom]

private abbrev graphBaseι :
    equalizer (graphProjection η R).base (𝟙 V.base) ⟶ V.base :=
  equalizer.ι _ _

/-- The family cut out by requiring that the auxiliary marking be the one specified by
the original marking. -/
def graphFamily : EllObj B :=
  V.baseChangeFunctor.obj (Over.mk (graphBaseι η R))

private abbrev graphι : graphFamily η R ⟶ V :=
  V.baseChangeFunctorHom (Over.mk (graphBaseι η R))

private theorem graphι_comp_graphProjection :
    graphι η R ≫ graphProjection η R = graphι η R := by
  have hidem : graphProjection η R ≫ graphProjection η R = graphProjection η R :=
    graphHom_comp_graphProjection η R _
  apply EllObj.hom_ext_of_comp (graphProjection η R)
  · rw [Category.assoc, hidem]
  · change graphBaseι η R ≫ (graphProjection η R).base = graphBaseι η R
    rw [equalizer.condition, Category.comp_id]

private theorem graphMap_fixed {X : EllObj B} (f : X ⟶ graphFamily η R) :
    graphHom η R (R.homEquiv (f ≫ graphι η R)).1 = f ≫ graphι η R := by
  rw [← comp_graphProjection, Category.assoc, graphι_comp_graphProjection]

private def graphLift {X : EllObj B} (α : P.obj (op X)) : X ⟶ graphFamily η R :=
  let f := graphHom η R α
  let h := equalizer.lift f.base (by
    rw [Category.comp_id, ← EllObj.comp_base, graphHom_comp_graphProjection])
  EllObj.Hom.lift (graphι η R) f h (equalizer.lift_ι _ _)

private theorem graphLift_comp_graphι {X : EllObj B} (α : P.obj (op X)) :
    graphLift η R α ≫ graphι η R = graphHom η R α :=
  EllObj.Hom.lift_comp _ _ _ _

/-- If a moduli problem defines an auxiliary marking and the simultaneous moduli problem is
represented by an elliptic family, the original problem is represented by the subfamily on
which the auxiliary marking equals the prescribed one. -/
def graphRepresentableBy : P.RepresentableBy (graphFamily η R) where
  homEquiv :=
    { toFun := fun f ↦ (R.homEquiv (f ≫ graphι η R)).1
      invFun := graphLift η R
      left_inv := fun f ↦ by
        have hf : graphLift η R (R.homEquiv (f ≫ graphι η R)).1 ≫ graphι η R =
            f ≫ graphι η R :=
          (graphLift_comp_graphι η R _).trans (graphMap_fixed η R f)
        apply EllObj.hom_ext_of_comp (graphι η R)
        · exact hf
        · apply (cancel_mono (graphBaseι η R)).mp
          exact congrArg EllObj.Hom.base hf
      right_inv := fun α ↦ by
        change (R.homEquiv (graphLift η R α ≫ graphι η R)).1 = α
        rw [graphLift_comp_graphι, homEquiv_graphHom] }
  homEquiv_comp f g := by
    change (R.homEquiv ((f ≫ g) ≫ graphι η R)).1 =
      P.map f.op (R.homEquiv (g ≫ graphι η R)).1
    rw [Category.assoc, R.homEquiv_comp]
    rfl

end Retract

variable (K : Type u) [Field K] (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0)

private abbrev Base := Spec (.of K)

include hN in
omit [NeZero N] in
private theorem invertibleLevel (s : Base K) : (N : (Base K).residueField s) ≠ 0 :=
  (Spec.natCast_residueField_ne_zero_iff s).mpr hN

private abbrev fullToPoint :
    ModuliProblem.gamma (Base K) N ⟶ ModuliProblem.gammaOneNaive (Base K) N :=
  ModuliProblem.gammaToGammaNaive (Base K) N (invertibleLevel K N hN) ≫
    ModuliProblem.gammaNaiveToGammaOneNaive (Base K) N

private abbrev simultaneous (h₄ : 4 ≤ N) :=
  (ModuliProblem.gammaRelRepData (Base K) N).tensorRepresentableBy
    (ModuliProblem.gammaOneNaiveRepresentableBy (B := Base K) h₄)

/-- Full level N ≥ 3, invertible over the field, is a fine moduli problem. -/
def fineFullLevel (h₃ : 3 ≤ N) :
    Σ U : EllObj (Base K), (ModuliProblem.gamma (Base K) N).RepresentableBy U := by
  by_cases h : N = 3
  · subst N
    exact ⟨EllObj.universalLevelThree (Base K),
      (ModuliProblem.gammaNaiveThreeRepresentableBy (Base K)).ofIso
        (ModuliProblem.gammaIsoGammaNaive (Base K) 3 (invertibleLevel K 3 hN)).symm⟩
  · have h₄ : 4 ≤ N := by omega
    exact ⟨_, graphRepresentableBy (fullToPoint K N hN) (simultaneous K N h₄)⟩

#print axioms fineFullLevel

end

end IgusaFullLevelUniversal
