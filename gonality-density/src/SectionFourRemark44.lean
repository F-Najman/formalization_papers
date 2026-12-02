import Remark44Density
import Remark44RationalPoint
import Remark44FourPoints
import Remark44GoodModel

/-! # Equality in the density bound for y² + y = x³ + 2x at q = 4 -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti.AlgebraicGeometry Remark44

namespace SectionFour

private theorem infinite_degree_one :
    (SporadicLifts.pointsOfDegree genericFibreStructure 1).Infinite := by
  classical
  let A := {s : Spec (.of ℚ) ⟶ genericFibre // s ≫ genericFibreStructure = 𝟙 _}
  let toSection (P : (equation ℚ).toAffine.Point) : A :=
    let t := (equation ℚ).projModelPointsEquiv.symm P
    ⟨t.val ≫ genericFibreIso.inv, by
      rw [← genericFibreIso_hom_comp, Category.assoc, Iso.inv_hom_id_assoc]
      exact t.property⟩
  have hi : Function.Injective toSection := by
    intro P Q h
    apply (equation ℚ).projModelPointsEquiv.symm.injective
    apply Subtype.ext
    apply (cancel_mono genericFibreIso.inv).mp
    exact congrArg Subtype.val h
  let pt (s : A) : SporadicLifts.pointsOfDegree genericFibreStructure 1 :=
    ⟨s.val (closedPoint ℚ), isClosed_singleton_of_section s.property,
      residueDegree_eq_one_of_section s.property _⟩
  have hs : Function.Injective pt := by
    intro s t h
    let := isIso_residueFieldMap_of_section s.property (closedPoint ℚ)
    exact Subtype.ext (hom_ext_of_isIso_residueFieldMap (f := genericFibreStructure)
      (s.property.trans t.property.symm) (congrArg Subtype.val h))
  let := rationalPoints_infinite
  exact Set.infinite_coe_iff.mp (Infinite.of_injective _ (hs.comp hi))

/-- The good special fibre in Theorem 1.1 has exactly nine points over 𝔽₄. -/
theorem remark44_special_count :
    (Theorem11.primeResidueStructure 2 goodModelStructure).pointCount 2 = 9 := by
  have h : SectionFive.residueExtensionBase (R := ModelDVR) (k := ModelResidue) =
      Spec.algebraMap ModelDVR ModelResidue := by
    change Spec.map (𝟙 (CommRingCat.of ModelResidue)) ≫ _ = _
    rw [Spec.map_id, Category.id_comp]
  change (pullback.fst (SectionFive.residueExtensionBase (R := ModelDVR) (k := ModelResidue))
    goodModelStructure).pointCount 2 = 9
  rw [h]
  exact specialFibre_pointCount_two.trans card_points_galoisField_four

/-- Remark 4.4, sharpness. One is the least degree occurring infinitely often
on the rational generic fibre, and the bound computed on its good special fibre is one. -/
theorem remark44_sharp :
    IsLeast {d : ℕ | (SporadicLifts.pointsOfDegree genericFibreStructure d).Infinite} 1 ∧
      ((Theorem11.primeResidueStructure 2 goodModelStructure).pointCount 2 : ℝ) /
        (Real.sqrt (2^2 : ℕ) + 1)^2 = 1 := by
  have := goodModel_good.1
  have := goodModel_good.2.1
  have := goodModel_good.2.2
  have eqOne : ((Theorem11.primeResidueStructure 2 goodModelStructure).pointCount 2 : ℝ) /
      (Real.sqrt (2^2 : ℕ) + 1)^2 = 1 := by
    rw [remark44_special_count]
    norm_num
  refine ⟨⟨infinite_degree_one, ?_⟩, eqOne⟩
  intro d hd
  have hb := remark44_density 2 2 goodModelStructure (by decide) d hd
  rw [eqOne] at hb
  exact_mod_cast hb

#print axioms remark44_sharp
#print axioms remark44_special_count

end SectionFour
