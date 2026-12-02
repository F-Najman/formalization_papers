import GonalEffectiveDivisor
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange

/-! # Rational effectivity for an actual line-bundle class in the Abel image -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open AlgebraicGeometry.Scheme.Modules

namespace Paper63

noncomputable section

local notation "S" => Spec (CommRingCat.of ℚ)

variable {C : Scheme} [C.Over S] [C.IsCurveOver ℚ]
  [SmoothOfRelativeDimension 1 (C ↘ S)] [GeometricallyIntegral (C ↘ S)]
  [HasPicardScheme (C ↘ S)] [RelativeDimensionLE 1 (C ↘ S)]

local notation "f" => (C ↘ S)

variable {d : ℕ} {H : Over S}

local instance : IsNoetherian C := Scheme.IsCurveOver.isNoetherian ℚ C
local instance (x : CodimensionOnePoint C) : IsDiscreteValuationRing (C.presheaf.stalk (x : C)) :=
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  isDiscreteValuationRing_stalk_of_smooth ℚ x

local notation "ℓ" D => SchemeWeilDivisor.toLineBundleClass
  (Scheme.IsCurveOver.coheight_le_one (k := ℚ) (X := C)) D

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- If an actual rational Weil divisor has its class in the proper Abel image,
its complete linear system has a rational effective member. -/
theorem exists_equivalentEffective_of_abelRange
    (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)
    [IsProper H.hom] (D : SchemeWeilDivisor C)
    (a : 𝟙_ (Over S) ⟶ picardScheme f)
    (ha : (picardSchemeRepresentableBy f).homEquiv a =
      picardSheafPoints.ofLineBundleClass f (Additive.ofMul (ℓ D)))
    (haW : a.left (IsLocalRing.closedPoint ℚ) ∈ Set.range (effectiveDivisorAbelMorphism f r).left) :
    ∃ E : SchemeWeilDivisor C, 0 ≤ E ∧
      (WeilDivisor.OrderSystem.ofScheme C).LinearlyEquivalent E D := by
  let Ω := AlgebraicClosure ℚ
  let g := Spec.algebraMap ℚ Ω
  let P := Over.mk g
  let w : P ⟶ 𝟙_ (Over S) := Over.homMk g (Category.comp_id _)
  let Y := pullback (unop (op P)).hom f
  let q := pullback.fst (unop (op P)).hom f
  let j := pullback.snd (unop (op P)).hom f
  let : Y.Over (Spec (.of Ω)) := ⟨q⟩
  have : Subsingleton ↥(unop (op P)).left := inferInstanceAs (Subsingleton ↥(Spec (.of Ω)))
  have : IsIntegral (unop (op P)).left := inferInstanceAs (IsIntegral (Spec (.of Ω)))
  have : IsProper q := inferInstanceAs (IsProper (pullback.fst g f))
  have : SmoothOfRelativeDimension 1 q :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst g f))
  have : GeometricallyIntegral q := inferInstanceAs (GeometricallyIntegral (pullback.fst g f))
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : IsProper (Y ↘ Spec (.of Ω)) := inferInstanceAs (IsProper q)
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of Ω)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 q)
  have : Smooth (Y ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 _
  have : Y.IsCurveOver Ω := Scheme.IsCurveOver.of_smooth Ω Y
  have : IsNoetherian Y := Scheme.IsCurveOver.isNoetherian Ω Y
  let (x : CodimensionOnePoint Y) : IsDiscreteValuationRing (Y.presheaf.stalk (x : Y)) :=
    isDiscreteValuationRing_stalk_of_smooth Ω x
  let β := effectiveDivisorAbelMorphism f r
  have : IsSeparated (picardScheme f).hom :=
    TauCeti.AlgebraicGeometry.isSeparated_of_grpObj (picardScheme f)
  have : IsProper (β.left ≫ (picardScheme f).hom) := Over.w β ▸ inferInstanceAs (IsProper H.hom)
  have : IsProper β.left := IsProper.of_comp _ (picardScheme f).hom
  have hmem : (w ≫ a).left (IsLocalRing.closedPoint Ω) ∈ Set.range β.left := by
    change a.left (g (IsLocalRing.closedPoint Ω)) ∈ Set.range β.left
    rwa [Subsingleton.elim (g (IsLocalRing.closedPoint Ω)) (IsLocalRing.closedPoint ℚ)]
  obtain ⟨v₀, hv₀⟩ := (β.left.exists_comp_eq_iff_mem_range (w ≫ a).left).mpr hmem
  let v : P ⟶ H := Over.homMk v₀ (by
    rw [← Over.w β, ← Category.assoc, hv₀]
    exact Over.w (w ≫ a))
  have hv : v ≫ β = w ≫ a := Over.OverMorphism.ext hv₀
  let B := r.homEquiv v
  let L := SchemeWeilDivisor.toInvertibleSheaf (Scheme.IsCurveOver.coheight_le_one (k := ℚ)) D
  let L' := (InvertibleSheaf.pullback j).obj L
  let M := effectiveDivisorAssociatedLineBundle f B
  have hClass : LineBundleClass.mk M = LineBundleClass.mk L' := by
    have hc := (homEquiv_comp_effectiveDivisorAbelMorphism f r v).symm
    rw [hv, (picardSchemeRepresentableBy f).homEquiv_comp, ha] at hc
    change effectiveDivisorPicardClass f B = (relativePicardFppfSheaf f).obj.map w.op
      (picardSheafPoints.ofLineBundleClass f (Additive.ofMul (ℓ D))) at hc
    have hmap := picardSheafPoints.map_ofLineBundleClass f w.op (Additive.ofMul (ℓ D))
    have hc' := hc.trans hmap
    rw [effectiveDivisorPicardClass_eq_associatedLineBundle] at hc'
    have h := relativePicardToFppfSheaf_app_injective f g hc'
    change relativePicardAddPresheafMk f (op P) (LineBundleClass.mk M) =
      relativePicardAddPresheafMk f (op P) (LineBundleClass.pullback j (ℓ D)) at h
    have hzero : relativePicardAddPresheafMk f (op P) (LineBundleClass.mk M * (LineBundleClass.mk L')⁻¹) = 0 := by
      rw [relativePicardAddPresheafMk_mul, relativePicardAddPresheafMk_inv]
      change relativePicardAddPresheafMk f (op P) (LineBundleClass.mk M) +
        -relativePicardAddPresheafMk f (op P) (LineBundleClass.mk L') = 0
      rw [← LineBundleClass.pullback_mk]
      change relativePicardAddPresheafMk f (op P) (LineBundleClass.mk M) +
        -relativePicardAddPresheafMk f (op P) (LineBundleClass.pullback j (ℓ D)) = 0
      rw [h, add_neg_cancel]
    obtain ⟨b, hb⟩ := (relativePicardAddPresheafMk_eq_zero_iff f (op P) _).mp hzero
    have hb1 : b = 1 := Subsingleton.elim (α := LineBundleClass (Spec (.of Ω))) _ _
    rw [hb1, map_one] at hb
    exact (mul_inv_eq_one.mp hb.symm)
  obtain ⟨iL⟩ := LineBundleClass.mk_eq_mk_iff.mp hClass
  let hB := ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp B.val.property).isEffectiveCartier
  let Z : SchemeWeilDivisor Y := hB.toCartierDivisor.toWeilDivisor
  let dim := Scheme.IsCurveOver.coheight_le_one (k := Ω) (X := Y)
  have hZ : 0 ≤ Z :=
    (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor dim _).mp hB.isEffective_toCartierDivisor
  let N := SchemeWeilDivisor.toInvertibleSheaf dim Z
  have hNM : LineBundleClass.mk N = LineBundleClass.mk M := by
    change SchemeWeilDivisor.toLineBundleClass dim Z = LineBundleClass.mk (hB.toInvertibleSheaf.dual)
    rw [← hB.toCartierDivisor.toLineBundleClass_eq_toWeilDivisor dim,
      Scheme.IdealSheafData.IsEffectiveCartier.toLineBundleClass_toCartierDivisor,
      LineBundleClass.inv_mk]
  obtain ⟨iM⟩ := LineBundleClass.mk_eq_mk_iff.mp hNM
  have hNT : Nontrivial Γ(SchemeWeilDivisor.sheaf Z, ⊤) :=
    (SchemeWeilDivisor.nonempty_completeLinearSystem_iff_nontrivial_globalSections_sheaf Z).mp
      ⟨Z, (WeilDivisor.OrderSystem.mem_completeLinearSystem _).mpr
        ⟨hZ, WeilDivisor.OrderSystem.LinearlyEquivalent.refl _ _⟩⟩
  have : Nontrivial Γ(N.obj, ⊤) := by
    change Nontrivial Γ((SchemeWeilDivisor.toInvertibleSheaf dim Z).obj, ⊤)
    rwa [SchemeWeilDivisor.toInvertibleSheaf_obj]
  have : Nontrivial (Cohomology N.obj 0) := (cohomologyZeroEquiv N.obj).nontrivial
  have : FiniteDimensional Ω (Cohomology N.obj 0) := by
    rw [SchemeWeilDivisor.toInvertibleSheaf_obj dim Z]
    exact SchemeWeilDivisor.finiteDimensional_cohomology_zero_sheaf Ω dim Z
  have hpos : 0 < Module.finrank Ω (Cohomology L'.obj 0) :=
    (Module.finrank_pos (R := Ω) (M := Cohomology N.obj 0)).trans_eq
      (cohomologyBaseLinearEquivOfIso Ω (iM ≪≫ iL) 0).finrank_eq
  have hg : IsPullback j (Y ↘ Spec (.of Ω)) f g := (IsPullback.of_hasPullback g f).flip
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated (terminal.from C)
  have hbase := finrank_cohomology_pullback_eq_of_isPullback (k := ℚ) (K := Ω) hg L.obj 0
  have : Nontrivial (Cohomology L.obj 0) := Module.nontrivial_of_finrank_pos (hpos.trans_eq hbase)
  have hNT' : Nontrivial Γ(SchemeWeilDivisor.sheaf D, ⊤) := by
    have h' := (cohomologyZeroEquiv L.obj).symm.nontrivial
    change Nontrivial Γ((SchemeWeilDivisor.toInvertibleSheaf _ D).obj, ⊤) at h'
    rwa [SchemeWeilDivisor.toInvertibleSheaf_obj] at h'
  obtain ⟨E, hE⟩ :=
    (SchemeWeilDivisor.nonempty_completeLinearSystem_iff_nontrivial_globalSections_sheaf D).mpr hNT'
  obtain ⟨heff, hlin⟩ := (WeilDivisor.OrderSystem.mem_completeLinearSystem _).mp hE
  exact ⟨E, heff, hlin.symm⟩

end
end Paper63

#print axioms Paper63.exists_equivalentEffective_of_abelRange
