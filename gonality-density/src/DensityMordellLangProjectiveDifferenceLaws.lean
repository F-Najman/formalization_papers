import DensityMordellLangPolarizedMorphismForms
import DensityMordellLangActualProjectiveHeight

/-! # Complete systems of difference formulas on a symmetric abelian embedding -/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "U" => 𝟙_ (Over (Spec (CommRingCat.of k)))
local notation "T" => Additive (U ⟶ J.toOver)

private theorem abelianHeight_segreCoordinates_ne_zero (D : AbelianProjectiveHeightData J) (x y : T) :
    segreCoordinates (D.coordinates x) (D.coordinates y) ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (D.coordinates_nonzero x)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (D.coordinates_nonzero y)
  exact Function.ne_iff.mpr ⟨(i,j),mul_ne_zero hi hj⟩

set_option backward.isDefEq.respectTransparency false in
private theorem abelianHeight_segrePair (D : AbelianProjectiveHeightData J) (x y : T) :
    rationalProjectiveSegrePair J D.embedding D.overBase x y =
      polynomialProjectivePoint (segreCoordinates (D.coordinates x) (D.coordinates y))
        (abelianHeight_segreCoordinates_ne_zero D x y) := by
  unfold rationalProjectiveSegrePair
  have h := polynomialProjectivePoint_segre (D.coordinates x) (D.coordinates y)
    (D.coordinates_nonzero x) (D.coordinates_nonzero y) (abelianHeight_segreCoordinates_ne_zero D x y)
  refine (congrArg (· ≫ Proj.segre k) ?_).trans h
  apply pullback.hom_ext
  · simpa only [pullback.lift_fst] using (D.representsPoint x).symm
  · simpa only [pullback.lift_snd] using (D.representsPoint y).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- Fixed Segre forms of degree 2m compute the degree-m power coordinates
of the pair (x+y,x−y) in the actual rational point group. -/
theorem exists_projectiveSumDifferenceForms (D : AbelianProjectiveHeightData J) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : (Fin m → D.index × D.index) → MvPolynomial (D.index × D.index) k,
      (∀ j, (P j).IsHomogeneous (2*m)) ∧ ∀ x y : T, ∃ c : k, c ≠ 0 ∧
        (fun j ↦ MvPolynomial.aeval (segreCoordinates (D.coordinates x) (D.coordinates y)) (P j)) =
          c • projectivePowerCoordinates m (segreCoordinates (D.coordinates (x+y)) (D.coordinates (x-y))) := by
  let := D.finiteIndex
  let := D.nontrivialIndex
  let := D.closedEmbedding
  let f := abelianSegrePairEmbedding J D.embedding D.overBase
  let s := abelianSumDifference J
  have : IsClosedImmersion f := isClosedImmersion_abelianSegrePairEmbedding J D.embedding D.overBase
  have hClass := abelianSumDifference_pullback_abelianSegrePairEmbedding J D.embedding D.overBase
    D.symmetricClass (segreTwistClassRelation k D.index)
  obtain ⟨m,hm,p,_,he⟩ := exists_projectiveForms_of_polarizedMorphism f (s.left ≫ f) 2 (by decide) hClass
  refine ⟨m,hm,fun j ↦ (p j).val,fun j ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mp (p j).property,?_⟩
  intro x y
  let v := D.coordinates
  let pts (a b : T) := (lift a.toMul b.toMul).left
  have hs (a b : T) : pts a b ≫ f =
      polynomialProjectivePointOver (k := k) (segreCoordinates (v a) (v b)) (abelianHeight_segreCoordinates_ne_zero D a b) := by
    rw [polynomialProjectivePointOver_self]
    exact (eval_abelianSegrePairEmbedding J D.embedding D.overBase a b).trans (abelianHeight_segrePair D a b)
  apply he k (pts x y) _ (abelianHeight_segreCoordinates_ne_zero D x y) _ (abelianHeight_segreCoordinates_ne_zero D (x+y) (x-y)) (hs x y)
  change (lift x.toMul y.toMul).left ≫ (abelianSumDifference J).left ≫ f = _
  rw [← Category.assoc, ← Over.comp_left, lift_comp_abelianSumDifference J x y]
  exact hs (x+y) (x-y)

/-- Select either the sum or the difference of two point-group elements. -/
def sumOrDifference {G : Type*} [AddGroup G] (sum : Bool) (x y : G) : G :=
  if sum then x+y else x-y

/-- Slicing the pair presentation by a nonzero coordinate in the other
factor gives a complete finite family of laws for either output. -/
theorem exists_projectiveSumOrDifferenceLaws (D : AbelianProjectiveHeightData J) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : Bool → D.index → (Fin m → D.index) → MvPolynomial (D.index × D.index) k,
      (∀ s i j, (P s i j).IsHomogeneous (2*m)) ∧ ∀ (s : Bool) (x y : T), ∃ (i : D.index) (c : k), c ≠ 0 ∧
        (fun j ↦ MvPolynomial.aeval (segreCoordinates (D.coordinates x) (D.coordinates y)) (P s i j)) =
          c • projectivePowerCoordinates m (D.coordinates (sumOrDifference s x y)) := by
  classical
  obtain ⟨m,hm,P,hP,he⟩ := exists_projectiveSumDifferenceForms D
  let word (s : Bool) (i : D.index) (j : Fin m → D.index) (z : Fin m) :=
    if s then (j z,i) else (i,j z)
  refine ⟨m,hm,fun s i j ↦ P (word s i j),fun s i j ↦ hP _,?_⟩
  intro s x y
  obtain ⟨c,hc,h⟩ := he x y
  let other := D.coordinates (sumOrDifference (!s) x y)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (D.coordinates_nonzero (sumOrDifference (!s) x y))
  refine ⟨i,c * other i ^ m,mul_ne_zero hc (pow_ne_zero _ hi),?_⟩
  funext j
  change MvPolynomial.aeval _ (P (word s i j)) = _
  rw [congrFun h (word s i j)]
  cases s <;> simp [projectivePowerCoordinates,segreCoordinates,Finset.prod_mul_distrib,
    Pi.smul_apply,smul_eq_mul,word,other,sumOrDifference] <;> ring

/-- For each pair of input points a member of this fixed finite family
represents their difference. Evaluating a constant coordinate on the sum
factor leaves a nonzero common projective scalar on the difference. -/
theorem exists_projectiveDifferenceLaws (D : AbelianProjectiveHeightData J) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : D.index → (Fin m → D.index) → MvPolynomial (D.index × D.index) k,
      (∀ i j, (P i j).IsHomogeneous (2*m)) ∧ ∀ x y : T, ∃ (i : D.index) (c : k), c ≠ 0 ∧
        (fun j ↦ MvPolynomial.aeval (segreCoordinates (D.coordinates x) (D.coordinates y)) (P i j)) =
          c • projectivePowerCoordinates m (D.coordinates (x-y)) := by
  obtain ⟨m,hm,P,hP,he⟩ := exists_projectiveSumOrDifferenceLaws D
  exact ⟨m,hm,P false,hP false,he false⟩

end GonalityDensity

#print axioms GonalityDensity.exists_projectiveDifferenceLaws
