import DensityMordellLangSpreadSmoothProper
import DensityMordellLangDivisionUnramified
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-! # Commutativity extends from the generic fibre of a smooth proper group -/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- For flat test schemes and separated targets, injective scalar extension detects
equality of morphisms over the base. -/
theorem overHom_eq_of_genericFiber_map_eq
    {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    (hRK : Function.Injective (algebraMap R K))
    {X Y : Over (Spec (.of R))} [Flat X.hom] [IsSeparated Y.hom]
    {f g : X ⟶ Y}
    (h : (Over.pullback (Spec.algebraMap R K)).map f =
      (Over.pullback (Spec.algebraMap R K)).map g) : f = g := by
  apply Over.OverMorphism.ext
  refine ext_of_genericFiberι_eq R K hRK X.hom Y.hom (f.w.trans g.w.symm) ?_
  have h' := congrArg (fun t ↦ t.left ≫ pullback.fst Y.hom (Spec.algebraMap R K)) h
  simpa only [Over.pullback_map_left, pullback.lift_fst] using h'

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A flat separated group model with commutative generic fibre is commutative. -/
theorem isCommMonObj_of_commutative_genericFibre
    {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    (hRK : Function.Injective (algebraMap R K))
    (G : Grp (Over (Spec (.of R)))) [Flat G.X.hom] [IsSeparated G.X.hom]
    [IsCommMonObj (((Over.pullback (Spec.algebraMap R K)).mapGrp.obj G).X)] :
    IsCommMonObj G.X := by
  let F := Over.pullback (Spec.algebraMap R K)
  have hXt : Flat (G.X ⊗ G.X).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  refine ⟨?_⟩
  apply overHom_eq_of_genericFiber_map_eq hRK
  let : GrpObj (F.obj G.X) := Functor.grpObjObj (F := F)
  have hComm : IsCommMonObj (F.obj G.X) :=
    inferInstanceAs (IsCommMonObj (((Over.pullback (Spec.algebraMap R K)).mapGrp.obj G).X))
  change F.map ((β_ G.X G.X).hom ≫ μ[G.X]) = F.map μ[G.X]
  let m := Functor.LaxMonoidal.μ F G.X G.X
  have hm : Epi m := inferInstanceAs (Epi (Functor.LaxMonoidal.μ F G.X G.X))
  have hβ : m ≫ F.map (β_ G.X G.X).hom = (β_ (F.obj G.X) (F.obj G.X)).hom ≫ m := by
    dsimp only [m]
    rw [Functor.map_braiding, Functor.Monoidal.μ_δ_assoc]
  have hμ : m ≫ F.map μ[G.X] = μ[F.obj G.X] := rfl
  apply (cancel_epi m).mp
  rw [Functor.map_comp, ← Category.assoc, hβ, Category.assoc, hμ, hComm.mul_comm]

set_option backward.isDefEq.respectTransparency false in
/-- An abelian generic fibre makes a smooth proper group model commutative. -/
theorem isCommMonObj_of_abelian_genericFibre
    {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    (hRK : Function.Injective (algebraMap R K)) (A : AbelianVariety K)
    (G : Grp (Over (Spec (.of R)))) [Smooth G.X.hom] [IsProper G.X.hom]
    (e : Grp.mk A.toOver ≅ (Over.pullback (Spec.algebraMap R K)).mapGrp.obj G) :
    IsCommMonObj G.X := by
  let H := (Over.pullback (Spec.algebraMap R K)).mapGrp.obj G
  let e' : A.toOver ≅ H.X := (Grp.forget _).mapIso e
  have hI : GeometricallyIntegral H.X.hom :=
    (structureMorphismProperty_iff_of_overIso @GeometricallyIntegral e').mp A.geometricallyIntegral
  have hP : IsProper H.X.hom :=
    (structureMorphismProperty_iff_of_overIso @IsProper e').mp A.isProper
  have hComm : IsCommMonObj H.X := isCommMonObj_of_isProper_of_geometricallyIntegral H.X
  exact isCommMonObj_of_commutative_genericFibre hRK G

#print axioms isCommMonObj_of_abelian_genericFibre

end
end GonalityDensity
