import DensityMordellLangQuotientRound4CosetBaseChange

/-!
# The geometric quotient and the pullback of the ground-field kernel pair
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

local notation "g" => Spec.algebraMap k L
local notation "BF" => Over.pullback g

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- After base change to an algebraically closed field of characteristic zero,
the abelian coset quotient has an fppf projection with the base change of
the ground-field coset relation as its actual kernel pair. -/
theorem exists_fppf_geometricKernelPair_quotient [IsAlgClosed L] [CharZero L]
    {J C : AbelianVariety k} (i : C.toOver ⟶ J.toOver)
    [IsMonHom i] [IsClosedImmersion i.left] :
    ∃ (P : Over (Spec (CommRingCat.of L))) (q : (BF).obj J.toOver ⟶ P),
      IsProper P.hom ∧ Flat q.left ∧ Surjective q.left ∧ LocallyOfFinitePresentation q.left ∧
      IsKernelPair q ((BF).map (cosetSliceFst i (𝟙 J.toOver)))
        ((BF).map (cosetSliceSnd i (𝟙 J.toOver))) := by
  let J' := J.baseChange L
  let C' := C.baseChange L
  let i' : C'.toOver ⟶ J'.toOver := (BF).map i
  let _ : GrpObj ((BF).obj C.toOver) := Functor.grpObjObj (F := BF)
  let _ : GrpObj ((BF).obj J.toOver) := Functor.grpObjObj (F := BF)
  have : IsMonHom i' := inferInstanceAs (IsMonHom ((BF).map i))
  have : IsClosedImmersion i'.left := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (Over.isPullback_pullback_map_left g i).flip (inferInstance : IsClosedImmersion i.left)
  have : Mono i' := Over.mono_of_mono_left i'
  obtain ⟨P, r, hFlat, hSurj, hLFP⟩ := exists_fppf_abelianCosetQuotient_of_isAlgClosed i'
  let p₁' := cosetSliceFst i' (𝟙 J'.toOver)
  let p₂' := cosetSliceSnd i' (𝟙 J'.toOver)
  let q := relationQuotientProjection p₁' p₂' r
  have hR' := isEquivalenceRelation_cosetSlice i' (𝟙 J'.toOver)
  have hCls {T : Over (Spec (CommRingCat.of L))} (a b : T ⟶ J'.toOver) :
      a ≫ q = b ≫ q ↔ ∃ d : T ⟶ C'.toOver, b = (d ≫ i') * a :=
    (relationQuotientProjection_eq_iff p₁' p₂' r hR' a b).trans
      (abelianCosetRelation_iff i' a b)
  have hProp : IsProper P.hom := isProper_of_fppf_abelianCosetClassifier i' q hCls
  let p₁ := cosetSliceFst i (𝟙 J.toOver)
  let p₂ := cosetSliceSnd i (𝟙 J.toOver)
  have : Mono i := Over.mono_of_mono_left i
  have hR := isEquivalenceRelation_cosetSlice i (𝟙 J.toOver)
  have : IsEquivalenceRelation ((BF).map p₁) ((BF).map p₂) :=
    isEquivalenceRelation_pullback_over g p₁ p₂ hR
  have hK : IsKernelPair q ((BF).map p₁) ((BF).map p₂) := isKernelPair_of_relationClassifier q
    (fun a b ↦ (hCls a b).trans (baseChange_abelianCosetRelation_iff i a b).symm)
  exact ⟨P, q, hProp, hFlat, hSurj, hLFP, hK⟩

#print axioms exists_fppf_geometricKernelPair_quotient

end
end GonalityDensity
