import Lemma42MarkedFamily
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel

/-! # The specified reduction takes values in the Jacobian of the special curve -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

variable {C S U : Scheme.{u}} (f : C ⟶ S) (s : U ⟶ S)
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  [HasPicardScheme f] [HasPicardComponent f 0]
  [HasPicardComponent (pullback.fst s f) 0] [IsClosedImmersion (picardComponentι f 0).left]

set_option backward.isDefEq.respectTransparency false in
/-- Use the degree comparison that also commutes with the maps into the full Picard scheme. -/
def jacobianFibreIso :
    Grp.mk (picardComponent (pullback.fst s f) 0) ≅
      (Over.pullback s).mapGrp.obj (Grp.mk (picardComponent f 0)) := by
  let e : (Grp.mk (picardComponent (pullback.fst s f) 0)).X ≅ ((Over.pullback s).mapGrp.obj (Grp.mk (picardComponent f 0))).X := picardDegreeComponentBaseChangeIso f s 0
  have : IsMonHom (N := ((Over.pullback s).mapGrp.obj (Grp.mk (picardComponent f 0))).X) e.hom :=
    isMonHom_picardDegreeComponentBaseChangeIso_hom_zero f s
  exact Grp.mkIso' e

/-- The restriction of the given homomorphism, with codomain the Jacobian of the fibre. -/
def jacobianFibreHom {G : Grp (Over S)} (i : G ⟶ Grp.mk (picardComponent f 0)) :
    (Over.pullback s).mapGrp.obj G ⟶ Grp.mk (picardComponent (pullback.fst s f) 0) :=
  (Over.pullback s).mapGrp.map i ≫ (jacobianFibreIso f s).inv

set_option backward.isDefEq.respectTransparency false in
theorem jacobianFibreHom_comp_picard {G : Grp (Over S)} (i : G ⟶ Grp.mk (picardComponent f 0)) :
    (jacobianFibreHom f s i).hom.hom ≫ picardComponentι (pullback.fst s f) 0 =
      baseChangedPicardMorphism f s (i.hom.hom ≫ picardComponentι f 0) := by
  change (((Over.pullback s).map i.hom.hom) ≫ (picardDegreeComponentBaseChangeIso f s 0).inv) ≫ _ =
    (Over.pullback s).map _ ≫ _
  rw [Category.assoc, picardDegreeComponentBaseChangeIso_inv_comp_ι, Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Passing to the intrinsic Jacobian of the fibre preserves scheme-theoretic
kernel finiteness. -/
theorem finiteKernel_jacobianFibreHom {G : Grp (Over S)} (i : G ⟶ Grp.mk (picardComponent f 0))
    (h : IsFinite (kernel ((Over.pullback s).mapGrp.map i)).X.hom) :
    IsFinite (kernel (jacobianFibreHom f s i)).X.hom := by
  let e := kernelCompMono ((Over.pullback s).mapGrp.map i) (jacobianFibreIso f s).inv
  let a := (Grp.forget (Over U)).mapIso e
  have : IsIso a.hom.left := (Over.forget U).map_isIso a.hom
  change IsFinite ((Grp.forget (Over U)).obj (kernel
    ((Over.pullback s).mapGrp.map i ≫ (jacobianFibreIso f s).inv))).hom
  rw [← Over.w a.hom]
  exact inferInstanceAs (IsFinite (a.hom.left ≫ (kernel ((Over.pullback s).mapGrp.map i)).X.hom))

end
end Lemma42

#print axioms Lemma42.jacobianFibreHom_comp_picard
#print axioms Lemma42.finiteKernel_jacobianFibreHom
