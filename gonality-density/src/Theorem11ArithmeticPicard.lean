import DensityPicardHenselianDescent
import DensityPicardPerfectFieldDescent
import DensityPicardComponentCompatibility

/-! # All Picard degrees over a good model without a chosen section -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry Scheme GonalityDensity

namespace Theorem11

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [HenselianLocalRing R]
  [PerfectField (ResidueField R)] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))]
  [GeometricallyIntegral (X ↘ Spec (.of R))]
  (π : X ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => X ↘ Spec (CommRingCat.of R)

include π in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- Each Picard degree descends separately from a finite étale pointed model. -/
theorem hasPicardComponent_of_henselian_perfectResidue (d : ℤ) :
    HasPicardComponent f d := by
  let Ω := AlgebraicClosure (ResidueField R)
  let s := Spec.algebraMap (ResidueField R) Ω ≫ CommRingCat.localClosedPoint (.of R)
  have : Surjective f := inferInstance
  obtain ⟨x, hx⟩ := ((f).exists_comp_eq_iff_mem_range s).mpr ((f).surjective _)
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨B, _, _, hEt, hB, _, _, t, ht, _⟩ :=
    exists_finiteEtale_lift_of_smooth_geometricSpecialPoint R Ω f x hx
  let b := Spec.algebraMap R B
  have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  have : IsLocalHom (algebraMap R B) := ((local_hom_tfae _).out 1 5).mpr
    (IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
      (algebraMap R B) (algebraMap_isIntegral_iff.mpr inferInstance) (maximalIdeal B)))
  have : Module.FaithfullyFlat R B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : Surjective b := inferInstanceAs (Surjective (Spec.algebraMap R B))
  have : Flat b := inferInstanceAs (Flat (Spec.algebraMap R B))
  have : IsFinite b := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hB)
  have : LocallyOfFinitePresentation b := inferInstanceAs
    (LocallyOfFinitePresentation (Spec.algebraMap R B))
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  have : Module.Finite R (ResidueField B) := Module.Finite.trans B _
  have : Module.Finite (ResidueField R) (ResidueField B) :=
    Module.Finite.of_restrictScalars_finite R _ _
  have : Algebra.IsAlgebraic (ResidueField R) (ResidueField B) :=
    Algebra.IsAlgebraic.of_finite _ _
  have : PerfectField (ResidueField B) := Algebra.IsAlgebraic.perfectField (ResidueField R)
  let Y := pullback b f
  let q := pullback.fst b f
  let : Y.Over (Spec (.of B)) := ⟨q⟩
  have hpb : IsPullback (pullback.snd b f) (Y ↘ Spec (.of B)) f b :=
    (IsPullback.of_hasPullback b f).flip
  have : IsProper (Y ↘ Spec (.of B)) := MorphismProperty.of_isPullback hpb inferInstance
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of B)) :=
    MorphismProperty.of_isPullback hpb inferInstance
  have : GeometricallyIntegral (Y ↘ Spec (.of B)) := MorphismProperty.of_isPullback hpb inferInstance
  obtain ⟨j, hj, hjO⟩ := exists_finite_to_projectiveLine_of_affine_baseChange hpb π
  obtain ⟨J, ⟨rJ⟩⟩ :=
    exists_picardComponentZeroAbelianScheme_over_henselian_perfectResidue j
  let a : Spec (.of B) ⟶ Y := pullback.lift (𝟙 _) t (by simpa using ht.symm)
  have ha : a ≫ q = 𝟙 _ := pullback.lift_fst _ _ _
  obtain ⟨θ⟩ := nonempty_relativePicardDegreeOfSection q a ha d
  let r := picardDegreeRepresentableByOfClass q θ rJ
  let e := r.ofIso (relativePicardDegreeComponentBaseChangeIso f b d)
  have : IsLocallyNoetherian J.toScheme := LocallyOfFiniteType.isLocallyNoetherian J.toOver.hom
  have : CompactSpace J.toScheme := QuasiCompact.compactSpace_of_compactSpace J.toOver.hom
  have : IsNoetherian J.toScheme := ⟨⟩
  obtain ⟨U, hU, hQA, hcover⟩ := exists_stableQuasiAffineCover_of_finite_points e.descentDatum
    (exists_quasiAffineOpen_containing_finite_points_on_abelianScheme_over_henselian J)
  exact isRepresentable_of_fppf_stableQuasiAffineCover e
    (isSheaf_relativePicardDegreeFppfSubfunctor f d) U hU hQA (fun y ↦ ⟨y, hcover y⟩)

#print axioms hasPicardComponent_of_henselian_perfectResidue

end

section PerfectField

variable {k : Type u} [Field k] [PerfectField k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyIntegral (C ↘ Spec (.of k))]
  (j : C ⟶ projectiveLine k) [IsFinite j] [j.IsOver (Spec (.of k))]

set_option backward.isDefEq.respectTransparency false in
include j in
/-- Each Picard degree has a scheme representative over any perfect field. -/
theorem hasPicardComponent_of_perfectField (d : ℤ) :
    HasPicardComponent (C ↘ Spec (.of k)) d := by
  let eκ := RingEquiv.ofBijective (algebraMap k (ResidueField k))
    ⟨(algebraMap k (ResidueField k)).injective, IsLocalRing.residue_surjective⟩
  have : PerfectField (ResidueField k) := PerfectField.of_ringEquiv eκ
  have : IsAdicComplete (maximalIdeal k) k := by
    rw [IsLocalRing.maximalIdeal_eq_bot]
    infer_instance
  exact hasPicardComponent_of_henselian_perfectResidue j d

#print axioms hasPicardComponent_of_perfectField

end PerfectField

end Theorem11
