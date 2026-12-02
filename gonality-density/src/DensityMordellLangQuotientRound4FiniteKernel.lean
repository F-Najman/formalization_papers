import DensityMordellLangQuotientRound4ArithmeticQuotient
import DensityMordellLangQuotientRound4FiniteStageRelation
import DensityMordellLangQuotientRound4CosetBaseChange

/-!
# Rational quotient from an fppf projection at a finite stage
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k L : Type u} [Field k] [CharZero k]
  [Field L] [Algebra k L] [Module.Finite k L]

local notation "B" => Spec (CommRingCat.of k)
local notation "B'" => Spec (CommRingCat.of L)
local notation "g" => Spec.algebraMap k L
local notation "BF" => Over.pullback g

set_option maxHeartbeats 1750000 in
set_option backward.isDefEq.respectTransparency false in
/-- An fppf morphism over a finite extension whose kernel pair is the
pulled-back abelian coset relation descends to an abelian quotient. -/
theorem exists_abelianSubvarietySchemeQuotient_of_finiteExtension_kernelPair
    {J C : AbelianVariety k} (i : C.toOver ⟶ J.toOver)
    [IsMonHom i] [IsClosedImmersion i.left]
    {Q : Over B'} (q₀ : (BF).obj J.toOver ⟶ Q)
    [Flat q₀.left] [Surjective q₀.left] [LocallyOfFinitePresentation q₀.left]
    (hK : IsKernelPair q₀ ((BF).map (cosetSliceFst i (𝟙 J.toOver)))
      ((BF).map (cosetSliceSnd i (𝟙 J.toOver)))) :
    ∃ (A : AbelianVariety k) (q : J.toOver ⟶ A.toOver) (_ : IsMonHom q),
      Surjective q.left ∧ IsPullback i (toUnit C.toOver) q η[A.toOver] := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨r₀, hr₀⟩ := exists_representableBy_relationQuotient_of_isKernelPair q₀ hK
  let J' := J.baseChange L
  let C' := C.baseChange L
  let i' : C'.toOver ⟶ J'.toOver := (BF).map i
  let _ : GrpObj ((BF).obj C.toOver) := Functor.grpObjObj (F := BF)
  let _ : GrpObj ((BF).obj J.toOver) := Functor.grpObjObj (F := BF)
  have : IsMonHom i' := inferInstanceAs (IsMonHom ((BF).map i))
  have : IsClosedImmersion i'.left := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (Over.isPullback_pullback_map_left g i).flip (inferInstance : IsClosedImmersion i.left)
  have : Mono i := Over.mono_of_mono_left i
  let p₁ := cosetSliceFst i (𝟙 J.toOver)
  let p₂ := cosetSliceSnd i (𝟙 J.toOver)
  have hR := isEquivalenceRelation_cosetSlice i (𝟙 J.toOver)
  have hR' := isEquivalenceRelation_pullback_over g p₁ p₂ hR
  have hCls {T : Over B'} (a b : T ⟶ J'.toOver) :
      a ≫ q₀ = b ≫ q₀ ↔ ∃ d : T ⟶ C'.toOver, b = (d ≫ i') * a := by
    rw [← hr₀]
    exact (relationQuotientProjection_eq_iff ((BF).map p₁) ((BF).map p₂) r₀ hR' a b).trans
      (baseChange_abelianCosetRelation_iff i a b)
  obtain ⟨A, hA⟩ := exists_abelianScheme_structure_of_fppf_abelianCosetClassifier i' q₀ hCls
  subst Q
  have hf : Flat (relationQuotientProjection ((BF).map p₁) ((BF).map p₂) r₀).left :=
    hr₀.symm ▸ (inferInstance : Flat q₀.left)
  have hp : LocallyOfFinitePresentation
      (relationQuotientProjection ((BF).map p₁) ((BF).map p₂) r₀).left :=
    hr₀.symm ▸ (inferInstance : LocallyOfFinitePresentation q₀.left)
  exact exists_abelianSubvarietySchemeQuotient_of_finiteExtension i A r₀ hf hp

#print axioms exists_abelianSubvarietySchemeQuotient_of_finiteExtension_kernelPair

end
end GonalityDensity
