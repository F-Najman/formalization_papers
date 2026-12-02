import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Finiteness
import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Regular
import TauCeti.AlgebraicGeometry.Scheme.Place.Hom
import TauCeti.AlgebraicGeometry.Scheme.Place.Proper
import TauCeti.FieldTheory.FunctionField.Place.Extension.Eisenstein
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental

/-!
# Total ramification from a singleton fibre

For Section 7 of Filip Najman's *Lower bounds for the gonality and the minimum density
degree of modular curves*, the fundamental identity turns uniqueness above a base place into
total ramification over algebraically closed constants. The same implication applies directly
to the fibre of a finite map of proper regular curves.
-/

open AlgebraicGeometry CategoryTheory Order TauCeti TauCeti.AlgebraicGeometry

namespace IgusaUniquePlace

section Field

variable {k F L : Type*} [Field k] [IsAlgClosed k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
  [FiniteDimensional F L]

/-- Over algebraically closed constants, the only place in a fibre of a finite function-field
extension is totally ramified. -/
theorem isTotallyRamified_of_unique_restrict (hF : IsFunctionField k F) (P : Place k L)
    (hP : ∀ Q : Place k L, Q.restrict k F = P.restrict k F → Q = P) :
    P.IsTotallyRamified F := by
  classical
  have hL : IsFunctionField k L := hF.finite_extension
  have hrel := P.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict k F
  rw [Module.finrank_self, one_mul, P.degree_eq_one_of_isAlgClosed_of_isFunctionField hL,
    (P.restrict k F).degree_eq_one_of_isAlgClosed_of_isFunctionField hF, mul_one] at hrel
  have hsum := Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
    k F hF (P.restrict k F) (s := {P}) (fun Q ↦ by
      rw [Finset.mem_singleton]
      exact ⟨fun h ↦ h ▸ rfl, hP Q⟩)
  simpa only [Place.isTotallyRamified_iff, Finset.sum_singleton, ← hrel, mul_one] using hsum

end Field

section Curve

universe u

private theorem coheight_apply (k : Type u) [Field k] {X Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsIntegral X]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] (x : X) :
    coheight (f x) = coheight x := by
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  exact f.coheight_apply_eq k (Y ↘ Spec (.of k)) x

private theorem functionFieldMap_finite (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [X.IsCurveOver k] [Y.IsCurveOver k]
    (f : X ⟶ Y) [IsDominant f] [f.IsOver (Spec (.of k))] :
    f.functionFieldMap.hom.Finite :=
  f.finite_functionFieldMap_of_topologicalKrullDim_eq k
    ((Scheme.IsCurveOver.topologicalKrullDim_eq_one k (X := X)).trans
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k (X := Y)).symm)

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [X.IsCurveOver k] [Y.IsCurveOver k] [IsRegular X] [IsRegular Y]
  (f : X ⟶ Y) [IsFinite f] [IsDominant f] [f.IsOver (Spec (.of k))]

/-- The place of a point on the source restricts to the place of its image. -/
theorem restrict_toPlace (x : CodimensionOnePoint X) :
    let : Algebra Y.functionField X.functionField := f.functionFieldMap.hom.toAlgebra
    let : IsScalarTower k Y.functionField X.functionField :=
      .of_algebraMap_eq fun r ↦ (f.functionFieldMap_algebraMap k r).symm
    let : FiniteDimensional Y.functionField X.functionField :=
      RingHom.finite_algebraMap.mp (functionFieldMap_finite k f)
    let : IsDiscreteValuationRing (Y.presheaf.stalk (f (x : X))) :=
      CodimensionOnePoint.isDiscreteValuationRing_stalk
        (⟨f x, (coheight_apply k f x).trans x.property⟩ : CodimensionOnePoint Y)
    (X.toPlace (k := k) (x : X)).restrict k Y.functionField = Y.toPlace (k := k) (f x) := by
  let : Algebra Y.functionField X.functionField := f.functionFieldMap.hom.toAlgebra
  have : IsScalarTower k Y.functionField X.functionField :=
    .of_algebraMap_eq fun r ↦ (f.functionFieldMap_algebraMap k r).symm
  have : FiniteDimensional Y.functionField X.functionField :=
    RingHom.finite_algebraMap.mp (functionFieldMap_finite k f)
  let : IsDiscreteValuationRing (Y.presheaf.stalk (f (x : X))) :=
    CodimensionOnePoint.isDiscreteValuationRing_stalk
      (⟨f x, (coheight_apply k f x).trans x.property⟩ : CodimensionOnePoint Y)
  apply (Place.restrict_eq_iff_integers_le k Y.functionField _ _).mpr
  intro z hz
  obtain ⟨a, rfl⟩ := (Y.mem_toPlace_integers_iff_exists_stalk (k := k) (f x) z).mp hz
  exact f.functionFieldMap_algebraMap_mem_toPlace_integers (k := k) x a

/-- A singleton point fibre of a finite dominant map of regular proper curves over algebraically
closed constants gives a totally ramified function-field place. -/
theorem isTotallyRamified_toPlace_of_unique_fibre [IsAlgClosed k] (x : CodimensionOnePoint X)
    (hx : ∀ z : X, f z = f x → z = x) :
    let : Algebra Y.functionField X.functionField := f.functionFieldMap.hom.toAlgebra
    (X.toPlace (k := k) (x : X)).IsTotallyRamified Y.functionField := by
  let : Algebra Y.functionField X.functionField := f.functionFieldMap.hom.toAlgebra
  have : IsScalarTower k Y.functionField X.functionField :=
    .of_algebraMap_eq fun r ↦ (f.functionFieldMap_algebraMap k r).symm
  have : FiniteDimensional Y.functionField X.functionField :=
    RingHom.finite_algebraMap.mp (functionFieldMap_finite k f)
  apply isTotallyRamified_of_unique_restrict (Scheme.IsCurveOver.isFunctionField (k := k))
  intro Q hQ
  obtain ⟨z, rfl⟩ := CodimensionOnePoint.toPlace_surjective
    (Scheme.IsCurveOver.valuativeCriterion_existence k X)
    (Scheme.IsCurveOver.coheight_le_one (k := k)) Q
  have : Y.IsSeparated := Scheme.IsSeparated.of_isSeparated (Y ↘ Spec (.of k))
  have hz : f z = f x := by
    rw [restrict_toPlace k f z, restrict_toPlace k f x] at hQ
    exact congrArg Subtype.val
      (CodimensionOnePoint.toPlace_injective (k := k)
        (a₁ := ⟨f z, (coheight_apply k f z).trans z.property⟩)
        (a₂ := ⟨f x, (coheight_apply k f x).trans x.property⟩) hQ)
  have heq : z = x := Subtype.ext (hx z hz)
  rw [heq]

end Curve

section Normalization

noncomputable section

/-- The generic morphism used to normalize a curve in an extension of its function field. -/
abbrev normalizationGenericMap {Y : Scheme.{u}} [IsIntegral Y]
    (L : Type u) [Field L] [Algebra Y.functionField L] : Spec (.of L) ⟶ Y :=
  Spec.map (CommRingCat.ofHom (algebraMap Y.functionField L)) ≫
    Y.fromSpecStalk (genericPoint Y)

local instance {Y : Scheme.{u}} [IsIntegral Y]
    (L : Type u) [Field L] [Algebra Y.functionField L] :
    IsDominant (normalizationGenericMap (Y := Y) L) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap Y.functionField L))
  have : Surjective g :=
    ⟨fun y ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ y⟩⟩
  exact inferInstanceAs (IsDominant (g ≫ Y.fromSpecStalk (genericPoint Y)))

variable (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  [hY : Y.IsCurveOver k] (L : Type u) [Field L] [Algebra Y.functionField L]
  [FiniteDimensional Y.functionField L]

include hY in
private theorem normalization_finite :
    IsFinite (normalizationGenericMap (Y := Y) L).fromNormalization :=
  isFinite_fromNormalization_of_locallyOfFiniteType (Y ↘ Spec (.of k)) L

local instance : (normalizationGenericMap (Y := Y) L).normalization.Over (Spec (.of k)) :=
  ⟨(normalizationGenericMap (Y := Y) L).fromNormalization ≫ Y ↘ Spec (.of k)⟩

local instance :
    (normalizationGenericMap (Y := Y) L).fromNormalization.IsOver (Spec (.of k)) :=
  ⟨rfl⟩

local instance : (normalizationGenericMap (Y := Y) L).normalization.IsCurveOver k := by
  let g := normalizationGenericMap (Y := Y) L
  let f := g.fromNormalization
  have : IsFinite f := normalization_finite k L
  have : Surjective f := surjective_of_isDominant_of_isClosed_range f
    (f.isClosedMap.isClosed_range)
  have hproper : IsProper (g.normalization ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (f ≫ Y ↘ Spec (.of k)))
  refine Scheme.isCurveOver_iff.mpr ⟨inferInstance, hproper, ?_⟩
  rw [f.topologicalKrullDim_eq_of_isClosedMap_of_surjective f.isClosedMap]
  exact Scheme.IsCurveOver.topologicalKrullDim_eq_one k

include hY in
private theorem normalization_regular :
    IsRegular (normalizationGenericMap (Y := Y) L).normalization := by
  have := Scheme.IsCurveOver.isNoetherian k Y
  have := normalization_finite k (Y := Y) L
  exact isRegular_normalization_of_field
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k (X := Y)).le
    (normalizationGenericMap (Y := Y) L)

include hY in
private theorem normalization_coheight_eq_one (y : CodimensionOnePoint Y)
    (x : (normalizationGenericMap (Y := Y) L).normalization)
    (hx : (normalizationGenericMap (Y := Y) L).fromNormalization x = y) :
    coheight x = 1 := by
  have := normalization_finite k (Y := Y) L
  exact (coheight_apply k _ x).symm.trans ((congrArg coheight hx).trans y.property)

/-- In the normalization of a regular proper curve in a finite extension, the point in a
singleton fibre over a codimension-one point gives a totally ramified function-field place. -/
theorem isTotallyRamified_toPlace_of_unique_normalization_fibre
    [IsAlgClosed k] [IsRegular Y] (y : CodimensionOnePoint Y)
    (x : (normalizationGenericMap (Y := Y) L).normalization)
    (hx : (normalizationGenericMap (Y := Y) L).fromNormalization x = y)
    (hunique : ∀ z : (normalizationGenericMap (Y := Y) L).normalization,
      (normalizationGenericMap (Y := Y) L).fromNormalization z = y → z = x) :
    let g := normalizationGenericMap (Y := Y) L
    let f := g.fromNormalization
    let : Algebra Y.functionField g.normalization.functionField := f.functionFieldMap.hom.toAlgebra
    let : IsRegular g.normalization := normalization_regular k L
    let : IsDiscreteValuationRing (g.normalization.presheaf.stalk x) :=
      CodimensionOnePoint.isDiscreteValuationRing_stalk
        (⟨x, normalization_coheight_eq_one k L y x hx⟩ : CodimensionOnePoint g.normalization)
    (g.normalization.toPlace (k := k) x).IsTotallyRamified Y.functionField := by
  have := normalization_finite k (Y := Y) L
  have := normalization_regular k (Y := Y) L
  exact isTotallyRamified_toPlace_of_unique_fibre k
    (normalizationGenericMap (Y := Y) L).fromNormalization
    ⟨x, normalization_coheight_eq_one k L y x hx⟩ (fun z hz ↦ hunique z (hz.trans hx))

end
end Normalization

end IgusaUniquePlace
