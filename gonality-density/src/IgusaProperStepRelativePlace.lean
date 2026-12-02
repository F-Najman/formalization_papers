import IgusaProperStepLocal

/-! # The place of a transition at a marked point -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaChartAction IgusaComponentPlace IgusaDifferentPlace

namespace IgusaFullLevelUniversal

noncomputable section

universe u

section Place

variable (K : Type u) [Field K] {X Y S : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  (s : X ⟶ Y) [IsDominant s] [s.IsOver (Spec (.of K))]
  (g : Y ⟶ S) (b : S) (d : ℕ)

/-- The relative place over the marked base point has the stated different exponent,
and restricts to the rational place of the lower marked point. -/
def HasMarkedRelativePlace : Prop :=
  let _ := s.functionFieldMap.hom.toAlgebra
  let _ := functionField_isScalarTower_of_isOver s K
  ∃ (w : X) (z : Y)
    (_ : IsDiscreteValuationRing (X.presheaf.stalk w))
    (_ : IsDiscreteValuationRing (Y.presheaf.stalk z))
    (_ : FiniteDimensional Y.functionField X.functionField)
    (_ : Algebra.IsSeparable Y.functionField X.functionField),
    let P := X.toPlace (k := K) w
    let Q := Y.toPlace (k := K) z
    s w = z ∧ g z = b ∧ P.restrict K Y.functionField = Q ∧
      P.IsTotallyRamified Y.functionField ∧ P.degree = 1 ∧
      P.relativeDegree K Y.functionField = 1 ∧ P.differentExponent K Y.functionField = d

variable [IsAlgClosed K] {R T : CommRingCat.{u}}
  (iB : Spec R ⟶ Y) [IsDominant iB] [IsPreimmersion iB]
  (iA : Spec T ⟶ X) [IsDominant iA] [IsPreimmersion iA]
  (q : R ⟶ T) (hq : iA ≫ s = Spec.map q ≫ iB)
  (H : let _ := q.hom.toAlgebra
    DvrDifferent R T d)

include hq H in
/-- Compatible local DVR charts give the marked relative place of an actual
morphism of schemes. -/
theorem hasMarkedRelativePlace_of_charts
    (hX : IsFunctionField K X.functionField) (hY : IsFunctionField K Y.functionField)
    (hB : let _ : Algebra R T := q.hom.toAlgebra
      let _ := H.lowerDomain
      let _ := H.lowerDvr
      g (iB (closedPoint R)) = b)
    (hA : let _ : Algebra R T := q.hom.toAlgebra
      let _ := H.upperDomain
      let _ := H.upperDvr
      g (s (iA (closedPoint T))) = b)
    (hunique : ∀ z z' : Y, g z = b → g z' = b → z = z') :
    HasMarkedRelativePlace K s g b d := by
  let _ := s.functionFieldMap.hom.toAlgebra
  let _ := functionField_isScalarTower_of_isOver s K
  have H' := hasWildPlace_of_bundledRingMap s iB iA q hq H hX hY
  obtain ⟨hR, hT, hDR, hDT, hfd, hsep, hData⟩ := H'
  let _ := hR
  let _ := hT
  let _ := hDR
  let _ := hDT
  let w := iA (closedPoint T)
  let z := iB (closedPoint R)
  have hw : IsDiscreteValuationRing (X.presheaf.stalk w) :=
    stalk_isDiscreteValuationRing_of_localModel iA
  have hz : IsDiscreteValuationRing (Y.presheaf.stalk z) :=
    stalk_isDiscreteValuationRing_of_localModel iB
  exact ⟨w, z, hw, hz, hfd, hsep, hunique (s w) z hA hB, hB, hData⟩

end Place

section Normalization

variable {K : Type u} [Field K] [IsAlgClosed K] {A B S Y : Scheme.{u}}
  [IsIntegral A] [IsIntegral B] [QuasiSeparatedSpace Y]
  (f : A ⟶ S) (g : B ⟶ S) (j : S ⟶ Y)
  (t : A ⟶ B) [IsDominant t] (ht : t ≫ g = f)
  [IsFinite f] [IsFinite g] [IsFinite t] [IsOpenImmersion j]
  (mA : A ⟶ Spec (.of K)) [LocallyOfFiniteType mA]
  (mB : B ⟶ Spec (.of K)) [LocallyOfFiniteType mB]
  (mY : Y ⟶ Spec (.of K))
  {R T : CommRingCat.{u}} (lB : Spec R ⟶ B) [IsDominant lB] [IsPreimmersion lB]
  (lA : Spec T ⟶ A) [IsDominant lA] [IsPreimmersion lA]
  (q : R ⟶ T) (hq : lA ≫ t = Spec.map q ≫ lB) {d : ℕ}
  (H : let _ := q.hom.toAlgebra
    DvrDifferent R T d)

local notation "ZA" => coverNormalization f j
local notation "ZB" => coverNormalization g j
local notation "s" => coverNormalizationMapOf f g j t ht
local notation "qA" => coverNormalizationMap f j
local notation "qB" => coverNormalizationMap g j

include mA mB hq in
set_option maxHeartbeats 1300000 in
/-- The different of the affine DVR charts gives the marked relative place of the
actual proper normalization transition. -/
theorem coverNormalizationMapOf_markedRelativePlace
    (hZA : let _ : (ZA).Over (Spec (.of K)) := ⟨qA ≫ mY⟩
      IsFunctionField K (ZA).functionField)
    (hZB : let _ : (ZB).Over (Spec (.of K)) := ⟨qB ≫ mY⟩
      IsFunctionField K (ZB).functionField)
    (b : S)
    (hB : let _ : Algebra R T := q.hom.toAlgebra
      let _ := H.lowerDomain
      let _ := H.lowerDvr
      g (lB (closedPoint R)) = b)
    (hA : let _ : Algebra R T := q.hom.toAlgebra
      let _ := H.upperDomain
      let _ := H.upperDvr
      f (lA (closedPoint T)) = b)
    (hunique : ∀ z z' : ZB, qB z = j b → qB z' = j b → z = z') :
    let _ : (ZA).Over (Spec (.of K)) := ⟨qA ≫ mY⟩
    let _ : (ZB).Over (Spec (.of K)) := ⟨qB ≫ mY⟩
    let _ : IsDominant s := coverNormalizationMapOf_dominant f g j t ht
    let _ : (s).IsOver (Spec (.of K)) := ⟨(Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ mY) (coverNormalizationMapOf_comp f g j t ht))⟩
    HasMarkedRelativePlace K s qB (j b) d := by
  let _ : (ZA).Over (Spec (.of K)) := ⟨qA ≫ mY⟩
  let _ : (ZB).Over (Spec (.of K)) := ⟨qB ≫ mY⟩
  have : IsDominant s := coverNormalizationMapOf_dominant f g j t ht
  have : (s).IsOver (Spec (.of K)) := ⟨(Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ mY) (coverNormalizationMapOf_comp f g j t ht))⟩
  let _ : Algebra R T := q.hom.toAlgebra
  have H' : DvrDifferent R T d := H
  let _ := H'.lowerDomain
  let _ := H'.upperDomain
  let _ := H'.lowerDvr
  let _ := H'.upperDvr
  obtain ⟨iA, iB, _, _, _, _, hiA, hiB, hi⟩ :=
    coverNormalizationMapOf_compatible_charts f g j t ht mA mB lB lA q hq
  have hB' : qB (iB (closedPoint R)) = j b :=
    (congrArg (fun k : Spec R ⟶ Y ↦ k (closedPoint R)) hiB).trans (congrArg j hB)
  have hA' : qB (s (iA (closedPoint T))) = j b :=
    (congrArg (fun k : ZA ⟶ Y ↦ k (iA (closedPoint T))) (coverNormalizationMapOf_comp f g j t ht)).trans
      ((congrArg (fun k : Spec T ⟶ Y ↦ k (closedPoint T)) hiA).trans (congrArg j hA))
  exact hasMarkedRelativePlace_of_charts K s qB (j b) d iB iA q hi H hZA hZB hB' hA' hunique

end Normalization

#print axioms hasMarkedRelativePlace_of_charts
#print axioms coverNormalizationMapOf_markedRelativePlace

end

end IgusaFullLevelUniversal
