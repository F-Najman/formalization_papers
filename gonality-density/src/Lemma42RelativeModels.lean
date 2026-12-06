import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.RelativeGroupLawGrpObj
import Nyll.AbelianVarieties.Basic

/-! # Relative group laws attached to specified Mathlib group schemes -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open GoodReductionJacobian

namespace Lemma42

noncomputable section

universe u

variable {R : Type u} [CommRing R]

/-- View the specified group scheme as the same group law on relative points. -/
abbrev pointLaw (A : Grp (Over (Spec (.of R)))) : RelativeGroupLaw R A.X.hom :=
  @relativeGroupLawOfGrpObj R _ A.X.left A.X.hom A.grp

theorem pointLaw_commutative (A : Grp (Over (Spec (.of R)))) [IsCommMonObj A.X] :
    (pointLaw A).IsCommutative := by
  let : GrpObj (Over.mk A.X.hom) := A.grp
  intro T t x y
  exact relativeGroupLawOfGrpObj_mul_comm_of_isCommMonObj (R := R)
    (f := A.X.hom) (inferInstanceAs (IsCommMonObj A.X)) _ _ _

/-- The properties of an abelian scheme give the precise NYLL hypotheses on
its structure morphism. -/
theorem pointLaw_properties (A : Grp (Over (Spec (.of R))))
    [Smooth A.X.hom] [IsProper A.X.hom] [GeometricallyConnected A.X.hom] :
    AbelianSchemePropertyBundle R A.X.hom :=
  ⟨inferInstance, inferInstance, A.X.hom.isConnected_preimage_singleton, ⟨pointLaw A⟩⟩

end
end Lemma42

#print axioms Lemma42.pointLaw_properties
