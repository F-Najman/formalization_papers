import Theorem11ProperCohomology
import Theorem11FiniteProjective
import Theorem11HighPowerLift
import Theorem11LiftedEmbeddingComparison

/-! # A relative finite pencil on every smooth proper good-reduction model -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace Theorem11
noncomputable section
universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))]
local notation "f" => (X ↘ Spec (CommRingCat.of R))
variable [IsProper (X ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))]
  [GeometricallyIntegral (X ↘ Spec (.of R))]

/-- Every smooth proper geometrically integral relative curve over a DVR admits a finite
map to the relative projective line. -/
theorem exists_finite_pencil_goodModel :
    ∃ j : X ⟶ projectiveLine R, IsFinite j ∧ j.IsOver (Spec (.of R)) := by
  let k := IsLocalRing.ResidueField R
  let s := Spec.algebraMap R k
  let C := (specialFiber R f).left
  let c := (specialFiber R f).hom
  let _ : C.Over (Spec (.of k)) := ⟨c⟩
  have : IsProper (C ↘ Spec (.of k)) := inferInstanceAs (IsProper (pullback.snd f s))
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd f s))
  have : GeometricallyIntegral (C ↘ Spec (.of k)) := inferInstanceAs (GeometricallyIntegral (pullback.snd f s))
  obtain ⟨a, ha⟩ := exists_lineBundle_positive_on_fieldFibres f
  obtain ⟨A, rfl⟩ := LineBundleClass.mk_surjective a
  have hpos := ha k s
  have hamp := isAmple_of_pos_eulerDegree (C := C) k _ hpos
  obtain ⟨n, hn⟩ := exists_bound_surjective_pullbackSections_specialFiberι R A
    (fun m ↦ finite_h1_goodModel ((InvertibleSheaf.toFiniteLocallyFree X).obj (TauCeti.tensorPow A m))) hpos
  exact exists_finite_pencil_of_eventually_surjective_sections A hamp n hn

/-- A smooth proper relative curve of dimension one with geometrically integral
fibres over a discrete valuation ring is projective over that ring. -/
theorem isProjectiveOver_goodModel : X.IsProjectiveOver R := by
  obtain ⟨j, _, _⟩ := exists_finite_pencil_goodModel (R := R) (X := X)
  exact isProjectiveOver_of_finite_pencil j

#print axioms exists_finite_pencil_goodModel
#print axioms isProjectiveOver_goodModel
end
end Theorem11
