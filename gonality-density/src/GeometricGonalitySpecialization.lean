import GonalEffectiveDivisor
import GonalityDivisorSemicontinuity
import DensityAbelClosedImmersion
import TauCeti.AlgebraicGeometry.Geometrically.FunctionField

/-!
# Specializing the locus of pencils on a proper relative divisor scheme
-/

open AlgebraicGeometry CategoryTheory Limits Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open GonalitySpecialization

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section Pencils

variable {S C : Scheme.{u}} (f : C ⟶ S)
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
  {d : ℕ} {H : Over S}
  (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)

omit [GeometricallyIntegral f] in
/-- The rank of the universal line bundle at a field-valued divisor point is exactly the
dimension of sections of the associated line bundle on the test curve. -/
theorem fiberCohomologyFinrank_universalDivisor_at_field
    {K : Type u} [Field K] {b : Spec (.of K) ⟶ S} (a : Over.mk b ⟶ H) :
    letI : (pullback (Over.mk b).hom f).Over (Spec (.of K)) := ⟨pullback.fst b f⟩
    fiberCohomologyFinrank (effectiveDivisorAssociatedLineBundle f (r.homEquiv (𝟙 H))).obj
      (pullback.fst H.hom f) 0 (a.left (default : Spec (.of K))) =
    Module.finrank K (Cohomology (effectiveDivisorAssociatedLineBundle f (r.homEquiv a)).obj 0) := by
  let T := Over.mk b
  let C' := pullback T.hom f
  let : C'.Over (Spec (.of K)) := ⟨pullback.fst b f⟩
  let : ((Over.pullback f).obj (Over.mk b)).left.Over (Spec (.of K)) := ⟨pullback.fst b f⟩
  let g := ((Over.pullback f).map a).left
  let q := pullback.fst H.hom f
  let Dᵤ := r.homEquiv (𝟙 H)
  let Lᵤ := effectiveDivisorAssociatedLineBundle f Dᵤ
  have hq : IsProper q := inferInstanceAs (IsProper (pullback.fst H.hom f))
  have hp : IsPullback g (C' ↘ Spec (.of K)) q a.left := Over.isPullback_pullback_map_left f a
  have hc := fiberCohomologyFinrank_eq_of_field_pullback hp Lᵤ.obj 0 (default : Spec (.of K))
  have hd : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map a.op Dᵤ = r.homEquiv a := by
    rw [← r.homEquiv_comp, Category.comp_id]
  have hclass := effectiveDivisorAssociatedLineBundle_class_pullback f a Dᵤ
  rw [hd, LineBundleClass.pullback_mk] at hclass
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hclass
  exact hc.trans (finrank_cohomology_congr K e 0)

end Pencils

section Specialization

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]

local notation "F" => (C ↘ Spec (CommRingCat.of R))

/-- A bound for the geometric gonality of the closed fibre bounds the gonality of every
field-valued fibre. The proof uses the proper degree-divisor scheme and upper
semicontinuity of the dimension of sections of its universal associated line bundle. -/
theorem degree_lt_gonality_of_properDivisors_of_closedPoint
    (j : C ⟶ projectiveLine R) [IsFinite j] [j.IsOver (Spec (.of R))]
    (m : ℕ)
    (hD : ∀ d ≤ m, ∃ H : Over (Spec (.of R)), IsProper H.hom ∧
      Nonempty ((relativeEffectiveCartierDegreeSubfunctor F d).toFunctor.RepresentableBy H))
    (hs : ∀ {L : Type u} [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ Spec (.of R)),
      b default = IsLocalRing.closedPoint R → m < fieldMorphismGonality (pullback.fst b F))
    {K : Type u} [Field K] (a : Spec (.of K) ⟶ Spec (.of R)) :
    m < fieldMorphismGonality (pullback.fst a F) := by
  by_contra! hm
  let d := fieldMorphismGonality (pullback.fst a F)
  obtain ⟨H, hH, ⟨r⟩⟩ := hD d hm
  obtain ⟨D, hD⟩ := exists_relativeGonalityDivisor_two_sections F a
  let v : Over.mk a ⟶ H := r.homEquiv.symm D
  let x : H.left := v.left (default : Spec (.of K))
  let q := pullback.fst H.hom F
  let Lᵤ := effectiveDivisorAssociatedLineBundle F (r.homEquiv (𝟙 H))
  let h₀ := fiberCohomologyFinrank Lᵤ.obj q 0
  let Z := h₀ ⁻¹' Set.Ici (2 : ℕ)
  have hx : x ∈ Z := by
    have h := fiberCohomologyFinrank_universalDivisor_at_field F r v
    change h₀ x = _ at h
    rw [show r.homEquiv v = D from r.homEquiv.apply_symm_apply D] at h
    exact Set.mem_preimage.mpr (Set.mem_Ici.mpr (hD.trans_eq h.symm))
  have : Smooth F := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian H.left := LocallyOfFiniteType.isLocallyNoetherian H.hom
  have hu : UpperSemicontinuous h₀ :=
    upperSemicontinuous_fiberCohomologyFinrank_of_finite_to_projectiveLine_baseChange j
      (IsPullback.of_hasPullback H.hom F).flip Lᵤ 0
  have hc : IsClosed (H.hom '' Z) := H.hom.isClosedMap _ (hu.isClosed_preimage 2)
  obtain ⟨y, hy, hy'⟩ := (IsLocalRing.specializes_closedPoint (H.hom x)).mem_closed hc ⟨x, hx, rfl⟩
  let Ω := AlgebraicClosure (H.left.residueField y)
  let w : Spec (.of Ω) ⟶ H.left :=
    Spec.algebraMap (H.left.residueField y) Ω ≫ H.left.fromSpecResidueField y
  have hw : w default = y := by
    exact H.left.fromSpecResidueField_apply y ((Spec.algebraMap (H.left.residueField y) Ω) default)
  let b := w ≫ H.hom
  let u : Over.mk b ⟶ H := Over.homMk w rfl
  have hb : b default = IsLocalRing.closedPoint R := (congrArg H.hom hw).trans hy'
  let Y := pullback b F
  let p := pullback.fst b F
  let : Y.Over (Spec (.of Ω)) := ⟨p⟩
  let : (pullback (Over.mk b).hom F).Over (Spec (.of Ω)) := ⟨p⟩
  have : IsProper (Y ↘ Spec (.of Ω)) := inferInstanceAs (IsProper p)
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of Ω)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 p)
  have : Smooth (Y ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 _
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton p
  have : GeometricallyIntegral (Y ↘ Spec (.of Ω)) := inferInstanceAs (GeometricallyIntegral p)
  have : Y.IsCurveOver Ω := Scheme.IsCurveOver.of_smooth Ω Y
  let E := r.homEquiv u
  let L := effectiveDivisorAssociatedLineBundle F E
  have hLe : L.eulerDegree Ω < (gonality Ω Y.functionField : ℤ) := by
    change _ < (fieldMorphismGonality p : ℤ)
    rw [relativeDivisorAssociatedLineBundle_eulerDegree_at_field F b E]
    exact_mod_cast hm.trans_lt (hs b hb)
  have hRank := fiberCohomologyFinrank_universalDivisor_at_field F r u
  change h₀ (w default) = Module.finrank Ω (Cohomology L.obj 0) at hRank
  rw [hw] at hRank
  have h2 : 2 ≤ Module.finrank Ω (Cohomology L.obj 0) :=
    (show 2 ≤ h₀ y from hy).trans_eq hRank
  have h1 := finrank_globalSections_le_one_of_degree_lt_gonality
    (isIntegrallyClosedIn_functionField_of_geometricallyIntegral (k := Ω) (X := Y)) L hLe
  exact (Nat.not_succ_le_self 1) (h2.trans h1)

end Specialization

#print axioms fiberCohomologyFinrank_universalDivisor_at_field
#print axioms degree_lt_gonality_of_properDivisors_of_closedPoint

end
end GonalityDensity
