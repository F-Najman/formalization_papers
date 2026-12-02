import DensityMordellLang
import DensityClosedPointAbel

/-! # The effective rational translate supplied by Mordell–Lang -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj ModObj
open TauCeti TauCeti.AlgebraicGeometry
open scoped Obj

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [C.IsCurveOver k] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))] [HasPicardScheme (C ↘ Spec (.of k))]
  [HasPicardComponent (C ↘ Spec (.of k)) 0]
  [IsProper (picardComponent (C ↘ Spec (.of k)) 0).hom]
  [GeometricallyIntegral (picardComponent (C ↘ Spec (.of k)) 0).hom]

local notation "f" => C ↘ Spec (CommRingCat.of k)
local notation "S" => Spec (CommRingCat.of k)
local notation "J" => picardComponent (C ↘ Spec (CommRingCat.of k)) 0
local notation "j₀" => picardComponentι (C ↘ Spec (CommRingCat.of k)) 0

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The positive-dimensional translate from Lemma 4.1 can be represented by
a rational translating divisor in the actual Abel source. Its full group-law
translate is contained in the closed Abel image. -/
theorem exists_effective_rational_abelian_translate
    {d : ℕ} [HasPicardComponent f (d : ℤ)] [RelativeDimensionLE 1 f]
    (hML : MordellLangRationalCosetCover (picardJacobian (X := C) (K := k)))
    (hd : d < gonality k C.functionField)
    (hinf : Infinite (ClosedPointsOfDegree (k := k) (X := C) d))
    {H : Over S} (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)
    [IsClosedImmersion (effectiveDivisorAbelMorphism f r).left] :
    ∃ (A : AbelianVariety k) (i : Grp.mk A.toOver ⟶ Grp.mk J)
      (y : 𝟙_ (Over S) ⟶ H),
      IsClosedImmersion i.hom.hom.left ∧ 0 < A.dim ∧ Dense (rationalPointSet A.toOver) ∧
        Set.range ((i.hom.hom ≫ j₀) ≫ (leftTranslation (y ≫ effectiveDivisorAbelMorphism f r)).hom).left ⊆
          Set.range (effectiveDivisorAbelMorphism f r).left := by
  let β := effectiveDivisorAbelMorphism f r
  have hSmooth : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hW : IsClosed (Set.range β.left) := β.left.isClosedEmbedding.isClosed_range
  have hClosedPts :
      Set.range (closedPointPicardPoint (k := k) (X := C) (d := d)) ⊆ Set.range β.left := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨v, hv⟩ := exists_effectiveAbelPoint_of_closedPoint x r
    refine ⟨v.left (IsLocalRing.closedPoint k), ?_⟩
    change (v ≫ β).left (IsLocalRing.closedPoint k) = _
    rw [hv]
    rfl
  obtain ⟨A, i, a, hMon, hImm, hDim, hDense, hImage⟩ :=
    exists_rational_abelian_translate_in_picard hML hd hinf hW hClosedPts
  let jd := picardComponentι f (d : ℤ)
  let α := (i ≫ orbitMap J a) ≫ jd
  have hAtUnit : (η[A.toOver] : 𝟙_ (Over S) ⟶ A.toOver) ≫ α = a ≫ jd := by
    change η[A.toOver] ≫ ((i ≫ orbitMap J a) ≫ jd) = _
    rw [← Category.assoc, ← Category.assoc η[A.toOver] i, hMon.one_hom, comp_orbitMap]
    simp only [MonObj.one_eq_one, _root_.one_smul]
    rw [show toUnit (𝟙_ (Over S)) = 𝟙 _ from toUnit_unique _ _, Category.id_comp]
  have hPoint : Set.range (a ≫ jd).left ⊆ Set.range β.left := by
    rw [← hAtUnit]
    rintro _ ⟨x, rfl⟩
    exact hImage ⟨η[A.toOver].left x, rfl⟩
  have hRed : IsReduced ((𝟙_ (Over S)).left) := inferInstanceAs (IsReduced S)
  obtain ⟨D, hD, _⟩ :=
    existsUnique_effectiveDivisor_of_closedAbel_mem_range (X := C) r (a ≫ jd) hPoint
  let y := r.homEquiv.symm D
  have hy : y ≫ β = a ≫ jd := by
    apply (picardSchemeRepresentableBy f).homEquiv.injective
    rw [homEquiv_comp_effectiveDivisorAbelMorphism, Equiv.apply_symm_apply, hD]
  have hTranslate : (i ≫ j₀) ≫ (leftTranslation (a ≫ jd)).hom = α := by
    rw [comp_leftTranslation_hom]
    dsimp only [α]
    rw [comp_orbitMap, smul_comp_picardComponentι, Category.assoc]
    exact mul_comm _ _
  refine ⟨A, Grp.ofHom i, y, hImm, hDim, hDense, ?_⟩
  change Set.range ((i ≫ j₀) ≫ (leftTranslation (y ≫ β)).hom).left ⊆ _
  rw [hy, hTranslate]
  exact hImage

#print axioms exists_effective_rational_abelian_translate

end
end GonalityDensity
