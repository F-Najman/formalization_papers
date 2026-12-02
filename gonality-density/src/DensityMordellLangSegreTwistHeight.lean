import DensityMordellLangAbelianPolarization
import DensityMordellLangMordellWeilFromTwists

/-! # The degree-one Segre class relation gives finite generation on actual sections -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type u} [Field k]

local notation "S" => Spec (.of k)
local notation "PGrad[" α "]" => MvPolynomial.homogeneousSubmodule α k
local notation "P[" α "]" => Proj PGrad[α]
local notation "baseMap[" α "]" => Proj.toSpecCoeff PGrad[α]
local notation "twist[" α "]" => LineBundleClass.mk (polynomialProjectiveTwist k α 1)

/-- The degree-one Segre class is the product of the degree-one classes from the factors. -/
abbrev SegreTwistClassRelation (F J : Type u) [Field F] : Prop :=
  let L := LineBundleClass.mk (polynomialProjectiveTwist F J 1)
  let p := Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule J F)
  LineBundleClass.pullback (Proj.segre (σ := J) (τ := J) F)
      (LineBundleClass.mk (polynomialProjectiveTwist F (J × J) 1)) =
    LineBundleClass.pullback (pullback.fst p p) L *
      LineBundleClass.pullback (pullback.snd p p) L

variable (A : AbelianVariety k)

local notation "G" => A.toOver
local notation "Q" => G ⊗ G
local notation "f" => (G).hom
local notation "p" => fst (G) (G)
local notation "q" => snd (G) (G)
local notation "UnitK" => 𝟙_ (Over (Spec (.of k)))

/-- Embed the double product by the chosen closed embedding in each factor and then by Segre. -/
def abelianSegrePairEmbedding (i : A.toScheme ⟶ P[σ]) (hi : i ≫ baseMap[σ] = f) :
    (Q).left ⟶ P[σ × σ] :=
  cubeProductMap i i hi hi ≫ Proj.segre k

theorem isClosedImmersion_abelianSegrePairEmbedding
    (i : A.toScheme ⟶ P[σ]) [IsClosedImmersion i] (hi : i ≫ baseMap[σ] = f) :
    IsClosedImmersion (abelianSegrePairEmbedding A i hi) := by
  have : IsClosedImmersion (cubeProductMap i i hi hi) :=
    isClosedImmersion_cubeProductMap i i hi hi
  exact inferInstanceAs (IsClosedImmersion (cubeProductMap i i hi hi ≫ Proj.segre k))

/-- The Segre pair embedding pulls the degree-one class back to the product of the
two classes obtained from the original embedding. -/
theorem segrePairEmbedding_pullback_twistOne
    (i : A.toScheme ⟶ P[σ]) (hi : i ≫ baseMap[σ] = f)
    (hSegre : SegreTwistClassRelation k σ) :
    LineBundleClass.pullback (abelianSegrePairEmbedding A i hi) (twist[(σ × σ)]) =
      LineBundleClass.pullback (p).left (LineBundleClass.pullback i (twist[σ])) *
        LineBundleClass.pullback (q).left (LineBundleClass.pullback i (twist[σ])) := by
  have hSegre' : LineBundleClass.pullback (Proj.segre (σ := σ) (τ := σ) k)
      (twist[(σ × σ)]) =
      LineBundleClass.pullback (pullback.fst (baseMap[σ]) (baseMap[σ])) (twist[σ]) *
      LineBundleClass.pullback (pullback.snd (baseMap[σ]) (baseMap[σ])) (twist[σ]) := hSegre
  rw [abelianSegrePairEmbedding, ← LineBundleClass.pullback_comp, hSegre',
    LineBundleClass.pullback_mul, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
    cubeProductMap_fst, cubeProductMap_snd, Over.fst_left, Over.snd_left,
    ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp]

/-- The two components of this scheme morphism are the sum and the difference. -/
def abelianSumDifference : Q ⟶ Q := lift ((p) * (q)) ((p) * (q)⁻¹)

/-- On two rational sections, sum-and-difference has the expected two coordinates. -/
theorem lift_comp_abelianSumDifference
    (x y : Additive (UnitK ⟶ (G))) :
    lift x.toMul y.toMul ≫ abelianSumDifference A =
      lift (x + y).toMul (x - y).toMul := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [abelianSumDifference, MonObj.comp_mul]
  · simp [abelianSumDifference, MonObj.comp_mul, GrpObj.comp_inv, div_eq_mul_inv]

set_option maxHeartbeats 3300000 in
/-- The actual pair embedding sends two sections to the Segre point used by the height. -/
theorem eval_abelianSegrePairEmbedding
    (i : A.toScheme ⟶ P[σ]) (hi : i ≫ baseMap[σ] = f)
    (x y : Additive (UnitK ⟶ (G))) :
    (lift x.toMul y.toMul).left ≫ abelianSegrePairEmbedding A i hi =
      rationalProjectiveSegrePair A i hi x y := by
  rw [abelianSegrePairEmbedding, rationalProjectiveSegrePair, ← Category.assoc]
  apply congrArg (· ≫ Proj.segre k)
  apply pullback.hom_ext
  · rw [Category.assoc, cubeProductMap_fst, ← Category.assoc,
      Over.lift_left, pullback.lift_fst, pullback.lift_fst]
  · rw [Category.assoc, cubeProductMap_snd, ← Category.assoc,
      Over.lift_left, pullback.lift_snd, pullback.lift_snd]

/-- The Segre polarization obeys the degree-one parallelogram identity under sum and difference. -/
theorem abelianSumDifference_pullback_abelianSegrePairEmbedding
    [Finite σ]
    (i : A.toScheme ⟶ P[σ]) [IsClosedImmersion i] (hi : i ≫ baseMap[σ] = f)
    (hSym : LineBundleClass.pullback (ι[(G)]).left (LineBundleClass.pullback i (twist[σ])) =
      LineBundleClass.pullback i (twist[σ]))
    (hSegre : SegreTwistClassRelation k σ) :
    LineBundleClass.pullback ((abelianSumDifference A).left ≫ abelianSegrePairEmbedding A i hi)
        (twist[(σ × σ)]) =
      (LineBundleClass.pullback (abelianSegrePairEmbedding A i hi) (twist[(σ × σ)])) ^ 2 := by
  let L := LineBundleClass.pullback i (twist[σ])
  have hCube := cubicalLineBundleClass_of_projectiveEmbedding A i hi L
  have h := abelianPullbackClass_parallelogram A L hSym hCube (Q)
    (Additive.ofMul (p)) (Additive.ofMul (q))
  have he := congrArg Additive.toMul h
  have hPar :
      LineBundleClass.pullback ((p) * (q)).left L *
          LineBundleClass.pullback ((p) * (q)⁻¹).left L =
        (LineBundleClass.pullback (p).left L * LineBundleClass.pullback (q).left L) ^ 2 := by
    change LineBundleClass.pullback ((p) * (q)).left L *
      LineBundleClass.pullback ((p) / (q)).left L =
      (LineBundleClass.pullback (p).left L * LineBundleClass.pullback (q).left L) ^ (2 : ℕ) at he
    simpa only [div_eq_mul_inv] using he
  have ha : (abelianSumDifference A).left ≫ (p).left = ((p) * (q)).left := by
    change (abelianSumDifference A ≫ (p)).left = _
    rw [abelianSumDifference, lift_fst]
  have hb : (abelianSumDifference A).left ≫ (q).left = ((p) * (q)⁻¹).left := by
    change (abelianSumDifference A ≫ (q)).left = _
    rw [abelianSumDifference, lift_snd]
  rw [← LineBundleClass.pullback_comp, segrePairEmbedding_pullback_twistOne A i hi hSegre,
    LineBundleClass.pullback_mul]
  change LineBundleClass.pullback ((abelianSumDifference A).left)
      (LineBundleClass.pullback (p).left L) *
      LineBundleClass.pullback ((abelianSumDifference A).left)
        (LineBundleClass.pullback (q).left L) = _
  rw [LineBundleClass.pullback_comp _ (p).left L, LineBundleClass.pullback_comp _ (q).left L,
    ha, hb]
  exact hPar

section NumberField

variable [NumberField k] [Fintype σ] [Nontrivial σ]

/-- Finite generation of the actual rational point group follows from a symmetric projective
embedding and the degree-one Segre class identity. The actual sum and difference morphisms
provide the two class comparisons. -/
theorem moduleFinite_rationalPointGroup_of_symmetricPolynomialEmbedding_segreClass
    (i : A.toScheme ⟶ P[σ]) [IsClosedImmersion i] (hi : i ≫ baseMap[σ] = f)
    (hSym : LineBundleClass.pullback (ι[(G)]).left (LineBundleClass.pullback i (twist[σ])) =
      LineBundleClass.pullback i (twist[σ]))
    (hSegre : SegreTwistClassRelation k σ) :
    Module.Finite ℤ (Additive (UnitK ⟶ (G))) := by
  let emb := abelianSegrePairEmbedding A i hi
  let ψ := abelianSumDifference A
  have hEmb : IsClosedImmersion emb := isClosedImmersion_abelianSegrePairEmbedding A i hi
  apply moduleFinite_rationalPointGroup_of_SegreClassRelation A i hi emb (ψ.left ≫ emb) ?_
    (abelianSumDifference_pullback_abelianSegrePairEmbedding A i hi hSym hSegre)
  intro x y
  refine ⟨(lift x.toMul y.toMul).left, eval_abelianSegrePairEmbedding A i hi x y, ?_⟩
  rw [← Category.assoc, ← Over.comp_left, lift_comp_abelianSumDifference A x y]
  exact eval_abelianSegrePairEmbedding A i hi (x + y) (x - y)

end NumberField

#print axioms lift_comp_abelianSumDifference
#print axioms eval_abelianSegrePairEmbedding
#print axioms abelianSumDifference_pullback_abelianSegrePairEmbedding
#print axioms moduleFinite_rationalPointGroup_of_symmetricPolynomialEmbedding_segreClass

end
end GonalityDensity
