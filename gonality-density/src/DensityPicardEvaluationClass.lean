import DensityPicardEvaluationDescent

/-! # Picard class of the canonical Cartier divisor -/

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.Modules

namespace GonalityDensity

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- When the canonical evaluation ideal is Cartier, the class of the associated
divisor equals the relative fppf Picard class of the original line bundle. -/
theorem effectiveDivisorPicardClass_eq_of_canonical_evaluation
    {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [RelativeDimensionLE 1 f]
    (T : Over S) {d : ℕ} (L : InvertibleSheaf (pullback T.hom f))
    (hN : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T.left
      ((pushforward (pullback.fst T.hom f)).obj L.obj))
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T))
    (hD : D.val.val = abelEvaluationZeroIdeal (pullback.fst T.hom f) L hN) :
    effectiveDivisorPicardClass f D =
      (relativePicardToFppfSheaf f).app (op T)
        (relativePicardAddPresheafMk f (op T) (LineBundleClass.mk L)) := by
  let q := pullback.fst T.hom f
  let N : InvertibleSheaf T.left := ⟨(pushforward q).obj L.obj, hN⟩
  let P := (InvertibleSheaf.pullback q).obj N
  let ψ := InvertibleSheaf.twistedToUnit P L ((pullbackPushforwardAdjunction q).counit.app L.obj)
  let hC := ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.val.property).isEffectiveCartier
  have hD' : D.val.val = ψ.imageIdealSheaf := hD
  let hI : ψ.imageIdealSheaf.IsEffectiveCartier := hD' ▸ hC
  let c (K : {J : (pullback T.hom f).IdealSheafData // J.IsEffectiveCartier}) :=
    LineBundleClass.mk K.property.toInvertibleSheaf
  have hEq : c ⟨D.val.val, hC⟩ = c ⟨ψ.imageIdealSheaf, hI⟩ :=
    congrArg c (Subtype.ext hD')
  have hCclass : LineBundleClass.mk hC.toInvertibleSheaf =
      LineBundleClass.pullback q (LineBundleClass.mk N) * (LineBundleClass.mk L)⁻¹ := by
    change c ⟨D.val.val, hC⟩ = _
    rw [hEq]
    change LineBundleClass.mk hI.toInvertibleSheaf = _
    rw [mk_evaluation_divisor_ideal_eq ψ hI, LineBundleClass.mk_tensorProduct,
      LineBundleClass.inv_mk, ← LineBundleClass.pullback_mk]
  have hbase : relativePicardAddPresheafMk f (op T)
      (LineBundleClass.pullback q (LineBundleClass.mk N)) = 0 := by
    apply (relativePicardAddPresheafMk_eq_zero_iff f _ _).mpr
    exact ⟨LineBundleClass.mk N, rfl⟩
  apply congrArg ((relativePicardToFppfSheaf f).app (op T))
  change relativePicardAddPresheafMk f (op T) (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹ = _
  rw [hCclass, relativePicardAddPresheafMk_inv, relativePicardAddPresheafMk_mul, hbase,
    zero_add, relativePicardAddPresheafMk_inv, neg_neg]

set_option backward.isDefEq.respectTransparency false in
/-- If the canonical evaluation divisor exists on a faithfully flat, quasi-compact
fppf cover, the given relative Picard point is represented by an actual
degree-`d` relative effective Cartier divisor. -/
theorem exists_effectiveDivisor_of_fpqc_picard_rep
    {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyIntegral f] [RelativeDimensionLE 1 f]
    {V T : Over S} (p : V ⟶ T) [Flat p.left] [Surjective p.left] [QuasiCompact p.left]
    [LocallyOfFinitePresentation p.left]
    (c : (relativePicardFppfSheaf f).obj.obj (op T)) (L : InvertibleSheaf (pullback V.hom f))
    (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V.left
      ((pushforward (pullback.fst V.hom f)).obj L.obj))
    (hc : (relativePicardFppfSheaf f).obj.map p.op c =
      (relativePicardToFppfSheaf f).app (op V) (relativePicardAddPresheafMk f (op V)
        (LineBundleClass.mk L)))
    (d : ℕ) (hD : let q := pullback.fst V.hom f
      let I := abelEvaluationZeroIdeal q L hL
      I.IsRelativeEffectiveCartier q ∧ (I.subschemeι ≫ q).finrank = fun _ ↦ d) :
    ∃ D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T),
      effectiveDivisorPicardClass f D = c := by
  obtain ⟨I, hI, hd, hcover⟩ :=
    exists_effectiveCartier_degree_abelEvaluation_of_fpqc_picard_rep f p c L hL hc d hD
  let D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T) :=
    ⟨⟨I, hI⟩, hd⟩
  refine ⟨D, ?_⟩
  have hs : Sieve.generate (Presieve.singleton p) ∈ (Scheme.fppfTopology.over S) T := by
    rw [← Presieve.ofArrows_pUnit.{0}, GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    refine Precoverage.generate_mem_toGrothendieck ?_
    rw [Presieve.ofArrows_pUnit]
    exact p.left.singleton_mem_fppfPrecoverage
  have hF := (relativePicardFppfSheaf f).isSheaf_obj_comp (forget AddCommGrpCat)
  have hsep := (hF.isSheafFor _ hs).isSeparatedFor
  refine hsep.ext (t₁ := effectiveDivisorPicardClass f D) (t₂ := c) ?_
  intro U a ha
  cases ha
  change (relativePicardFppfSheaf f).obj.map p.op (effectiveDivisorPicardClass f D) =
    (relativePicardFppfSheaf f).obj.map p.op c
  rw [effectiveDivisorPicardClass_map, hc]
  exact effectiveDivisorPicardClass_eq_of_canonical_evaluation f V L hL _ hcover

end

end GonalityDensity

#print axioms GonalityDensity.effectiveDivisorPicardClass_eq_of_canonical_evaluation
#print axioms GonalityDensity.exists_effectiveDivisor_of_fpqc_picard_rep
