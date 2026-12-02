import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import IgusaBranchProjection
import IgusaChartActionSpecialize
import IgusaChartDifferentPlaceScheme
import IgusaChartActionDifferent
import TauCeti.FieldTheory.FunctionField.Place.Degree

/-! # Passing from the primitive local algebra to the place of the curve -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaChartAction IgusaDifferentPlace IgusaPrimitiveChart

namespace IgusaComponentPlace

noncomputable section

universe u

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

/-- The residue field of a local DVR chart on a one-variable integral scheme
over an algebraically closed field is algebraically closed. -/
theorem localModel_residueField_isAlgClosed
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} [IsIntegral X]
    [X.Over (Spec (.of K))] {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (j : Spec (.of R) ⟶ X) [IsDominant j] [IsPreimmersion j]
    (hX : IsFunctionField K X.functionField) :
    IsAlgClosed (ResidueField R) := by
  let x := j (closedPoint R)
  let _ := stalk_isDiscreteValuationRing_of_localModel j
  let P := X.toPlace (k := K) x
  let e1 := P.residueFieldEquivOfDegreeEqOne
    (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hX)
  let e2 := X.toPlaceResidueFieldAlgEquiv (k := K) x
  let e3 := ResidueField.mapEquiv (stalkRingEquivLocalModel j)
  exact IsAlgClosed.of_ringEquiv K _ (e1.toRingEquiv.trans (e2.symm.toRingEquiv.trans e3))

section Local

variable {K : Type u} [Field K]
  {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]
  (f : X ⟶ Y) [IsDominant f] [f.IsOver (Spec (.of K))]
  (jB : Spec (.of B) ⟶ Y) [IsDominant jB] [IsPreimmersion jB]
  (jC : Spec (.of C) ⟶ X) [IsDominant jC] [IsPreimmersion jC]
  (h : jC ≫ f = Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ jB)
  {d : ℕ} (H : DvrDifferent B C d)

/-- The invariants of the two actual scheme places attached to the local charts. -/
def HasWildPlace
    {K : Type u} [Field K] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    {B C : Type u} [CommRing B] [CommRing C]
    (f : X ⟶ Y) [IsDominant f] [f.IsOver (Spec (.of K))]
    (jB : Spec (.of B) ⟶ Y) [IsDominant jB] [IsPreimmersion jB]
    (jC : Spec (.of C) ⟶ X) [IsDominant jC] [IsPreimmersion jC] (d : ℕ) : Prop :=
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := functionField_isScalarTower_of_isOver f K
  ∃ (hB : IsDomain B) (hC : IsDomain C)
    (vB : @IsDiscreteValuationRing B _ hB) (vC : @IsDiscreteValuationRing C _ hC)
    (_ : FiniteDimensional Y.functionField X.functionField)
    (_ : Algebra.IsSeparable Y.functionField X.functionField),
    let _ : IsDomain B := hB
    let _ : IsDomain C := hC
    let _ : IsDiscreteValuationRing B := vB
    let _ : IsDiscreteValuationRing C := vC
    let _ := stalk_isDiscreteValuationRing_of_localModel jB
    let _ := stalk_isDiscreteValuationRing_of_localModel jC
    let Q := Y.toPlace (k := K) (jB (closedPoint B))
    let P := X.toPlace (k := K) (jC (closedPoint C))
    P.restrict K Y.functionField = Q ∧
      P.IsTotallyRamified Y.functionField ∧ P.degree = 1 ∧
      P.relativeDegree K Y.functionField = 1 ∧ P.differentExponent K Y.functionField = d

include h in
/-- A DVR model with the computed different, over an algebraically closed ground
field, gives the restriction, both degrees and the different exponent. -/
theorem hasWildPlace_of_localModel [IsAlgClosed K]
    (hX : IsFunctionField K X.functionField)
    (hres : let _ := H.lowerDomain
      let _ := H.lowerDvr
      IsAlgClosed (ResidueField B)) :
    HasWildPlace (K := K) f jB jC d := by
  let _ := H.lowerDomain
  let _ := H.upperDomain
  let _ := H.lowerDvr
  let _ := H.upperDvr
  let _ := H.faithful
  let _ := H.finite
  let _ := H.separable
  let _ : Module.IsTorsionFree B C := FaithfulSMul.to_isTorsionFree B C
  let _ := hres
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := functionField_isScalarTower_of_isOver f K
  let _ := finiteDimensional_functionField_of_localModel f jB jC h
  let _ := functionField_isSeparable_of_localModel f jB jC h
  let _ := stalk_isDiscreteValuationRing_of_localModel jB
  let _ := stalk_isDiscreteValuationRing_of_localModel jC
  let P := X.toPlace (k := K) (jC (closedPoint C))
  obtain ⟨htot, hdiff⟩ :=
    toPlace_totallyRamified_and_differentExponent_of_localFractionRings f jB jC K h H.ideal_eq
  exact ⟨H.lowerDomain, H.upperDomain, H.lowerDvr, H.upperDvr,
    finiteDimensional_functionField_of_localModel f jB jC h,
    functionField_isSeparable_of_localModel f jB jC h,
    restrict_toPlace_eq_of_localModel f jB jC K h, htot,
    P.degree_eq_one_of_isAlgClosed_of_isFunctionField hX,
    Place.relativeDegree_eq_one_of_isTotallyRamified K Y.functionField htot, hdiff⟩

omit [Algebra B C] in
/-- A ring-valued local comparison supplies the same place invariants. -/
theorem hasWildPlace_of_ringMap [IsAlgClosed K]
    (q : CommRingCat.of B ⟶ CommRingCat.of C)
    (hq : jC ≫ f = Spec.map q ≫ jB) {d : ℕ}
    (Hq : let _ := q.hom.toAlgebra
      DvrDifferent B C d)
    (hX : IsFunctionField K X.functionField)
    (hY : IsFunctionField K Y.functionField) :
    HasWildPlace (K := K) f jB jC d := by
  let _ : Algebra B C := q.hom.toAlgebra
  have H' : DvrDifferent B C d := Hq
  let _ := H'.lowerDomain
  let _ := H'.lowerDvr
  have hres : IsAlgClosed (ResidueField B) := localModel_residueField_isAlgClosed jB hY
  have h' : jC ≫ f = Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ jB := by
    have e : CommRingCat.ofHom (algebraMap B C) = q := CommRingCat.hom_ext rfl
    rwa [e]
  exact hasWildPlace_of_localModel f jB jC h' H' hX hres

end Local

/-- The ring-map adapter with bundled affine coordinate rings. -/
theorem hasWildPlace_of_bundledRingMap
    {K : Type u} [Field K] [IsAlgClosed K] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y]
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    {B C : CommRingCat.{u}} (f : X ⟶ Y) [IsDominant f] [f.IsOver (Spec (.of K))]
    (jB : Spec B ⟶ Y) [IsDominant jB] [IsPreimmersion jB]
    (jC : Spec C ⟶ X) [IsDominant jC] [IsPreimmersion jC]
    (q : B ⟶ C) (hq : jC ≫ f = Spec.map q ≫ jB) {d : ℕ}
    (Hq : let _ := q.hom.toAlgebra
      DvrDifferent B C d)
    (hX : IsFunctionField K X.functionField)
    (hY : IsFunctionField K Y.functionField) :
    HasWildPlace (K := K) (B := B) (C := C) f jB jC d :=
  hasWildPlace_of_ringMap f jB jC q hq Hq hX hY

private theorem hasWildPlace_of_affineLocalScheme
    {K : Type u} [Field K] [IsAlgClosed K] {X Y U V : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y]
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    [IsAffine U] [IsAffine V] (f : X ⟶ Y)
    [IsDominant f] [f.IsOver (Spec (.of K))]
    (ju : U ⟶ Y) (jv : V ⟶ X) (t : V ⟶ U)
    [IsDominant (U.isoSpec.inv ≫ ju)] [IsPreimmersion (U.isoSpec.inv ≫ ju)]
    [IsDominant (V.isoSpec.inv ≫ jv)] [IsPreimmersion (V.isoSpec.inv ≫ jv)]
    (hs : jv ≫ f = t ≫ ju) {d : ℕ}
    (H : let _ := t.appTop.hom.toAlgebra
      DvrDifferent Γ(U, ⊤) Γ(V, ⊤) d)
    (hX : IsFunctionField K X.functionField) (hY : IsFunctionField K Y.functionField) :
    HasWildPlace (K := K) (B := Γ(U, ⊤)) (C := Γ(V, ⊤)) f
      (U.isoSpec.inv ≫ ju) (V.isoSpec.inv ≫ jv) d := by
  apply hasWildPlace_of_bundledRingMap f (U.isoSpec.inv ≫ ju) (V.isoSpec.inv ≫ jv)
    t.appTop _ H hX hY
  rw [Category.assoc, hs, ← Category.assoc, ← Scheme.isoSpec_inv_naturality, Category.assoc]

section Family

open IgusaPrimitiveDivisor

variable {K : Type u} [Field K] [IsAlgClosed K] {S : Scheme.{u}} [IsReduced S]
  {A : Type u} [CommRing A] {g : Spec (.of A) ⟶ S} [IsDominant g] [QuasiCompact g]
  [IsPreimmersion g] {F : EllipticCurveGeom S} {E : EllipticCurveGeom (Spec (.of A))}
  (Q : FamilyPullback E F g) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ)

private abbrev familyLower := (primitiveIdeal F p hS n).subscheme
private abbrev familyUpper := (primitiveIdeal F p hS (n + 1)).subscheme
private abbrev hA := Scheme.natCast_eq_zero_of_hom g hS

variable [IsIntegral (familyLower (F := F) p hS n)] [IsIntegral (familyUpper (F := F) p hS n)]
  [(familyLower (F := F) p hS n).Over (Spec (.of K))] [(familyUpper (F := F) p hS n).Over (Spec (.of K))]
  [IsDominant (primitiveForget F p hS n)] [(primitiveForget F p hS n).IsOver (Spec (.of K))]

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A pointed local family pullback realizes the wild different at the actual scheme place. -/
theorem hasWildPlace_of_familyPullback
    (H : PrimitiveForgetDifferent E p (hA (g := g) p hS) n)
    (hX : IsFunctionField K (familyUpper (F := F) p hS n).functionField)
    (hY : IsFunctionField K (familyLower (F := F) p hS n).functionField) :
    HasWildPlace (K := K) (primitiveForget F p hS n)
      (IgusaBranchProjection.fromRing Q p hS n) (IgusaBranchProjection.fromRing Q p hS (n + 1))
      ((p - 1) * p ^ (n + 1) * p ^ (n + 1)) := by
  let U := (primitiveIdeal E p (hA (g := g) p hS) n).subscheme
  let V := (primitiveIdeal E p (hA (g := g) p hS) (n + 1)).subscheme
  let X := familyUpper (F := F) p hS n
  let Y := familyLower (F := F) p hS n
  let f : X ⟶ Y := primitiveForget F p hS n
  let ju : U ⟶ Y := primitiveProjection Q p hS n
  let jv : V ⟶ X := primitiveProjection Q p hS (n + 1)
  let t : V ⟶ U := primitiveForget E p (hA (g := g) p hS) n
  let hUfin : IsFinite (structureMap E p (hA (g := g) p hS) n) :=
    (finite_flat E p (hA (g := g) p hS) n).1
  let hVfin : IsFinite (structureMap E p (hA (g := g) p hS) (n + 1)) :=
    (finite_flat E p (hA (g := g) p hS) (n + 1)).1
  let jU : IsAffine U := isAffine_of_isAffineHom (structureMap E p (hA (g := g) p hS) n)
  let jV : IsAffine V := isAffine_of_isAffineHom (structureMap E p (hA (g := g) p hS) (n + 1))
  let a := IgusaBranchProjection.dominant Q p hS n
  let b := IgusaBranchProjection.preimmersion Q p hS n
  let c := IgusaBranchProjection.dominant Q p hS (n + 1)
  let d := IgusaBranchProjection.preimmersion Q p hS (n + 1)
  have hc : jv ≫ f = t ≫ ju := primitiveProjection_forget Q p hS n
  have H' := H.unpack
  exact @hasWildPlace_of_affineLocalScheme K _ _ X Y U V _ _ _ _ jU jV f _ _
    ju jv t a b c d hc _ H' hX hY

/-- The family place comparison for one-dimensional schemes of finite type over the ground field. -/
theorem hasWildPlace_of_familyPullback_of_dimension
    (H : PrimitiveForgetDifferent E p (hA (g := g) p hS) n)
    [LocallyOfFiniteType ((familyUpper (F := F) p hS n) ↘ Spec (.of K))]
    [LocallyOfFiniteType ((familyLower (F := F) p hS n) ↘ Spec (.of K))]
    (hX : topologicalKrullDim (familyUpper (F := F) p hS n) = 1)
    (hY : topologicalKrullDim (familyLower (F := F) p hS n) = 1) :
    HasWildPlace (K := K) (primitiveForget F p hS n)
      (IgusaBranchProjection.fromRing Q p hS n) (IgusaBranchProjection.fromRing Q p hS (n + 1))
      ((p - 1) * p ^ (n + 1) * p ^ (n + 1)) :=
  hasWildPlace_of_familyPullback Q p hS n H
    ((isFunctionField_functionField_iff K).mpr hX)
    ((isFunctionField_functionField_iff K).mpr hY)

omit [(familyLower (F := F) p hS n).Over (Spec (.of K))]
  [(familyUpper (F := F) p hS n).Over (Spec (.of K))]
  [(primitiveForget F p hS n).IsOver (Spec (.of K))] in
set_option maxHeartbeats 1500000 in
/-- Over a smooth one-dimensional base, the finite primitive levels are one-variable
function fields with the structure morphisms given by their projections. -/
theorem hasWildPlace_of_familyPullback_of_smoothBase
    (m : S ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 m]
    (H : PrimitiveForgetDifferent E p (hA (g := g) p hS) n) :
    let _ : (familyLower (F := F) p hS n).Over (Spec (.of K)) :=
      ⟨structureMap F p hS n ≫ m⟩
    let _ : (familyUpper (F := F) p hS n).Over (Spec (.of K)) :=
      ⟨structureMap F p hS (n + 1) ≫ m⟩
    let _ : (primitiveForget F p hS n).IsOver (Spec (.of K)) := ⟨
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) (Over.w (residualForget F p hS n)))⟩
    HasWildPlace (K := K) (primitiveForget F p hS n)
      (IgusaBranchProjection.fromRing Q p hS n) (IgusaBranchProjection.fromRing Q p hS (n + 1))
      ((p - 1) * p ^ (n + 1) * p ^ (n + 1)) := by
  let _ : Smooth m := SmoothOfRelativeDimension.smooth 1 m
  let _ : (familyLower (F := F) p hS n).Over (Spec (.of K)) :=
    ⟨structureMap F p hS n ≫ m⟩
  let _ : (familyUpper (F := F) p hS n).Over (Spec (.of K)) :=
    ⟨structureMap F p hS (n + 1) ≫ m⟩
  let _ : (primitiveForget F p hS n).IsOver (Spec (.of K)) := ⟨
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) (Over.w (residualForget F p hS n)))⟩
  have hfinite (i : ℕ) : IsFinite (structureMap F p hS i) := (finite_flat F p hS i).1
  let _ : IsFinite (structureMap F p hS n) := hfinite n
  let _ : IsFinite (structureMap F p hS (n + 1)) := hfinite (n + 1)
  let _ : LocallyOfFiniteType ((familyLower (F := F) p hS n) ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (structureMap F p hS n ≫ m))
  let _ : LocallyOfFiniteType ((familyUpper (F := F) p hS n) ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (structureMap F p hS (n + 1) ≫ m))
  let _ : Nonempty S :=
    ⟨structureMap F p hS n (genericPoint (familyLower (F := F) p hS n))⟩
  have hdim (i : ℕ) : topologicalKrullDim ((primitiveIdeal F p hS i).subscheme) = 1 := by
    let _ : IsFinite (structureMap F p hS i) := hfinite i
    let _ : Surjective (structureMap F p hS i) := IgusaPrimitiveDivisor.surjective F p hS i
    rw [(structureMap F p hS i).topologicalKrullDim_eq_of_isClosedMap_of_surjective
      (structureMap F p hS i).isClosedMap]
    exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension m
  exact hasWildPlace_of_familyPullback_of_dimension Q p hS n H (hdim (n + 1)) (hdim n)


end Family

end
end IgusaComponentPlace
