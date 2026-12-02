import DensityPicardUniformNonspecialOpen

/-!
# The actual Picard scheme over a separably closed field

The nonspecial divisor chart is an actual represented open of the fppf
relative Picard functor on all tests. The ground-field twists of that chart
give a scheme representing the Picard functor over a separably closed field.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.Modules
open Module (finrank)

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] [IsSepClosed k] {C : Scheme.{u}}
  [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyIntegral (C ↘ Spec (.of k))]
  (π : C ⟶ projectiveLine k) [IsFinite π] [π.IsOver (Spec (.of k))]

local notation "S" => Spec (CommRingCat.of k)
local notation "f" => C ↘ Spec (CommRingCat.of k)

include π in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- A smooth proper geometrically integral curve finite over the projective
line over a separably closed field has an actual relative Picard scheme. -/
theorem hasPicardScheme_of_finite_to_projectiveLine_of_isSepClosed :
    HasPicardScheme f := by
  have : GeometricallyConnected f := inferInstance
  have : ConnectedSpace ↥C := GeometricallyConnected.connectedSpace_of_subsingleton f
  let d := finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1)
  obtain ⟨H, ⟨r⟩⟩ := degreeDivisor_isRepresentable_of_finite_to_projectiveLine π d
  have hgenus (x : S) : residueFibreGenus f x = d := by
    let K := (S).residueField x
    obtain ⟨a, ha⟩ := Spec.map_surjective ((S).fromSpecResidueField x)
    let : Algebra k K := a.hom.toAlgebra
    let _ := (f).fiberOverSpecResidueField x
    have ha' : Spec.algebraMap k K = (S).fromSpecResidueField x := ha
    have h : IsPullback ((f).fiberι x) ((f).fiber x ↘ Spec (.of K)) f
        (Spec.algebraMap k K) := by
      rw [ha']
      exact IsPullback.of_hasPullback f ((S).fromSpecResidueField x)
    exact finrank_cohomology_one_trivial_eq_of_isPullback_of_smooth h
  apply hasPicardScheme_of_nonspecial_open_chart (C := C) (nonspecialDegreeDivisorOpen_class π r)
  · intro T
    exact nonspecialDegreeDivisorOpen_class_injective π r
  · intro T z
    exact exists_open_nonspecialDegreeDivisor_lift_of_finite_to_projectiveLine π r hgenus z
  · intro K _ _ _
    dsimp only
    intro L h₀ h₁
    let s := Spec.algebraMap k K
    let Y := pullback s f
    let : Y.Over (Spec (.of K)) := ⟨pullback.fst s f⟩
    have hbase : IsPullback (pullback.snd s f) (Y ↘ Spec (.of K)) f s :=
      (IsPullback.of_hasPullback s f).flip
    have hd : finrank K (Cohomology (InvertibleSheaf.trivial Y).obj 1) = d :=
      finrank_cohomology_one_trivial_eq_of_isPullback_of_smooth hbase
    exact exists_nonspecialDegreeDivisorOpen_lift_of_fieldBase π r hd L ⟨h₀, h₁⟩

#print axioms hasPicardScheme_of_finite_to_projectiveLine_of_isSepClosed

end
end GonalityDensity
