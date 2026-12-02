import DensityCubeProjectiveEmbedding
import DensityMordellLangSegreTwistHeight

/-! # Symmetric polynomial embeddings of abelian varieties -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type u} [Field k] (A : AbelianVariety k)

local notation "PGrad[" α "]" => MvPolynomial.homogeneousSubmodule α k
local notation "P[" α "]" => Proj PGrad[α]
local notation "baseMap[" α "]" => Proj.toSpecCoeff PGrad[α]
local notation "twist[" α "]" => LineBundleClass.mk (polynomialProjectiveTwist k α 1)
local notation "G" => A.toOver
local notation "Q" => (G) ⊗ (G)
local notation "f" => (G).hom
local notation "eInv" => (ι[(G)]).left

/-- The graph of inversion, in the chosen product of the underlying group objects. -/
def abelianInversionGraph : G ⟶ Q := lift (𝟙 G) ι[G]

private theorem abelianInversionGraph_fst :
    (abelianInversionGraph A).left ≫ (fst (G) (G)).left = 𝟙 A.toScheme := by
  change Over.Hom.left (abelianInversionGraph A ≫ fst (G) (G)) = 𝟙 A.toScheme
  rw [abelianInversionGraph, lift_fst, Over.id_left]

private theorem abelianInversionGraph_snd :
    (abelianInversionGraph A).left ≫ (snd (G) (G)).left = eInv := by
  change (abelianInversionGraph A ≫ snd (G) (G)).left = _
  rw [abelianInversionGraph, lift_snd]

private theorem isClosedImmersion_abelianInversionGraph :
    IsClosedImmersion (abelianInversionGraph A).left := by
  let p := (fst (G) (G)).left
  have hp : IsSeparated p := MorphismProperty.of_isPullback (P := @IsSeparated)
    (IsPullback.of_hasPullback (f) (f)).flip inferInstance
  have : IsClosedImmersion ((abelianInversionGraph A).left ≫ p) :=
    (abelianInversionGraph_fst A).symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 A.toScheme))
  exact IsClosedImmersion.of_comp (abelianInversionGraph A).left p

/-- The symmetric embedding is the graph of inversion in the Segre-embedded double product. -/
def abelianSymmetricPolynomialEmbedding
    (i : A.toScheme ⟶ P[σ]) (hi : i ≫ baseMap[σ] = f) :
    A.toScheme ⟶ P[σ × σ] :=
  (abelianInversionGraph A).left ≫ abelianSegrePairEmbedding A i hi

theorem isClosedImmersion_abelianSymmetricPolynomialEmbedding
    (i : A.toScheme ⟶ P[σ]) [IsClosedImmersion i] (hi : i ≫ baseMap[σ] = f) :
    IsClosedImmersion (abelianSymmetricPolynomialEmbedding A i hi) := by
  have := isClosedImmersion_abelianInversionGraph A
  have := isClosedImmersion_abelianSegrePairEmbedding A i hi
  unfold abelianSymmetricPolynomialEmbedding
  infer_instance

theorem abelianSymmetricPolynomialEmbedding_over
    (i : A.toScheme ⟶ P[σ]) (hi : i ≫ baseMap[σ] = f) :
    abelianSymmetricPolynomialEmbedding A i hi ≫ baseMap[σ × σ] = f := by
  simp only [abelianSymmetricPolynomialEmbedding, abelianSegrePairEmbedding, Category.assoc,
    Proj.segre_toSpecCoeff, cubeProductMap_fst_assoc, hi]
  change (abelianInversionGraph A).left ≫ (fst G G).left ≫ (f) = f
  rw [← Category.assoc, abelianInversionGraph_fst, Category.id_comp]

/-- Inversion preserves the degree-one class of the symmetric Segre embedding. -/
theorem pullback_inv_abelianSymmetricPolynomialEmbedding
    (i : A.toScheme ⟶ P[σ]) (hi : i ≫ baseMap[σ] = f)
    (hSegre : SegreTwistClassRelation k σ) :
    LineBundleClass.pullback eInv
        (LineBundleClass.pullback (abelianSymmetricPolynomialEmbedding A i hi) (twist[(σ × σ)])) =
      LineBundleClass.pullback (abelianSymmetricPolynomialEmbedding A i hi) (twist[(σ × σ)]) := by
  let L := LineBundleClass.pullback i (twist[σ])
  let p := (fst G G).left
  let q := (snd G G).left
  let g := (abelianInversionGraph A).left
  have hId : eInv ≫ eInv = 𝟙 A.toScheme :=
    congrArg (fun a : G ⟶ G ↦ a.left) (GrpObj.inv_comp_inv G)
  have hL :
      LineBundleClass.pullback (abelianSymmetricPolynomialEmbedding A i hi) (twist[(σ × σ)]) =
      L * LineBundleClass.pullback eInv L := by
    rw [abelianSymmetricPolynomialEmbedding, ← LineBundleClass.pullback_comp,
      segrePairEmbedding_pullback_twistOne A i hi hSegre, LineBundleClass.pullback_mul]
    change LineBundleClass.pullback g (LineBundleClass.pullback p L) *
      LineBundleClass.pullback g (LineBundleClass.pullback q L) = _
    rw [LineBundleClass.pullback_comp g p L, LineBundleClass.pullback_comp g q L]
    rw [show g ≫ p = 𝟙 A.toScheme from abelianInversionGraph_fst A,
      show g ≫ q = eInv from abelianInversionGraph_snd A, LineBundleClass.pullback_id]
  rw [hL, LineBundleClass.pullback_mul, LineBundleClass.pullback_comp eInv eInv L, hId,
    LineBundleClass.pullback_id, mul_comm]

section NumberField

variable [NumberField k]

local instance abelianPolarizationOver : A.toScheme.Over (Spec (.of k)) := ⟨A.toOver.hom⟩

/-- The Segre class comparison gives finite generation of rational points for any genuinely
projective abelian variety. The symmetric embedding is produced from projectivity. -/
theorem moduleFinite_rationalPointGroup_of_projective_segreClass
    [A.toScheme.IsProjectiveOver k]
    (hSegre : ∀ σ : Type u, SegreTwistClassRelation k σ) :
    Module.Finite ℤ (Additive ((𝟙_ (Over (Spec (.of k)))) ⟶ G)) := by
  obtain ⟨n, i, hi, hi'⟩ :=
    exists_polynomialClosedEmbedding_of_isProjectiveOver (R := k) (X := A.toScheme)
  let J : Type u := ULift.{u} (Fin (n + 2))
  have : Fintype J := inferInstanceAs (Fintype (ULift (Fin (n + 2))))
  have : Nontrivial J := inferInstanceAs (Nontrivial (ULift (Fin (n + 2))))
  have hiR : i ≫ baseMap[J] = f := hi'
  let j := abelianSymmetricPolynomialEmbedding A i hiR
  have hj : IsClosedImmersion j := isClosedImmersion_abelianSymmetricPolynomialEmbedding A i hiR
  exact moduleFinite_rationalPointGroup_of_symmetricPolynomialEmbedding_segreClass
    A j (abelianSymmetricPolynomialEmbedding_over A i hiR)
    (pullback_inv_abelianSymmetricPolynomialEmbedding A i hiR (hSegre J)) (hSegre (J × J))

end NumberField

#print axioms pullback_inv_abelianSymmetricPolynomialEmbedding
#print axioms moduleFinite_rationalPointGroup_of_projective_segreClass

end
end GonalityDensity
