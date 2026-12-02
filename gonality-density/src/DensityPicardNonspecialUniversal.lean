import DensityPicardFiniteCurve
import DensityPicardNonspecialFibre
import DensityPointedDivisorRepresentative

/-!
# The universal nonspecial open on the relative divisor scheme

For the smooth proper modular curves finite over the relative projective
line, the nonspecial rank-one condition defines an actual open subscheme of
the represented degree-divisor functor. Its lifts are characterized on all
scheme tests by the cohomology of the actual associated line bundle.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

section AffineChange

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {C Y : Scheme.{u}} [C.Over (Spec (.of R))] [Y.Over (Spec (.of A))]

/-- Affine base changes of a finite cover of the projective line still admit
the base-changed finite cover, with its actual structural morphism. -/
theorem exists_finite_to_projectiveLine_of_affine_baseChange
    {g : Y ⟶ C}
    (H : IsPullback g (Y ↘ Spec (.of A)) (C ↘ Spec (.of R)) (Spec.algebraMap R A))
    (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))] :
    ∃ v : Y ⟶ projectiveLine A, IsFinite v ∧ v.IsOver (Spec (.of A)) := by
  let p := projectiveLine.isPullback_baseChangeProjection R A
  let v := p.lift (g ≫ π) (Y ↘ Spec (.of A)) (by
    rw [Category.assoc, comp_over π (Spec (.of R))]
    exact H.w)
  have hv : v ≫ (projectiveLine A ↘ Spec (.of A)) = Y ↘ Spec (.of A) :=
    p.lift_snd _ _ _
  have hpb : IsPullback g v π (projectiveLine.baseChangeProjection R A) := by
    refine IsPullback.of_bot (v₂₁ := projectiveLine A ↘ Spec (.of A))
      (v₂₂ := projectiveLine R ↘ Spec (.of R)) ?_ ?_ p
    · rw [hv, comp_over π (Spec (.of R))]
      exact H
    · exact (p.lift_fst _ _ _).symm
  exact ⟨v, MorphismProperty.of_isPullback hpb inferInstance, ⟨hv⟩⟩

end AffineChange

section AffineFibre

variable {R : Type u} [CommRing R] {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]

local notation "f" => (C ↘ Spec (CommRingCat.of R))

local instance (p : PrimeSpectrum R) :
    (projectiveResidueFiber (X := C) p).Over (Spec (.of p.asIdeal.ResidueField)) :=
  ⟨pullback.snd f (Spec.algebraMap R p.asIdeal.ResidueField)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The standard affine model for a residue fibre gives the same nonspecial
condition as the intrinsic scheme-theoretic fibre. -/
theorem isNonspecialRankOneAt_spec_iff (M : C.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (p : PrimeSpectrum R) :
    IsNonspecialRankOneAt f M p ↔ IsNonspecialRankOneOnField p.asIdeal.ResidueField
      ((Scheme.Modules.pullback (projectiveResidueFiberMap (X := C) p)).obj M) := by
  let k := (Spec (.of R)).residueField p
  let K := p.asIdeal.ResidueField
  let _ := (f).fiberOverSpecResidueField p
  let e := Scheme.Spec.residueFieldIso (.of R) p
  let : Algebra k K := e.hom.hom.toAlgebra
  let j := Spec.map e.hom
  let b := Spec.algebraMap R K
  have hj : j ≫ (Spec (.of R)).fromSpecResidueField p = b := by
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) p,
      ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  let m : projectiveResidueFiber (X := C) p ⟶ (f).fiber p :=
    pullback.map f b f ((Spec (.of R)).fromSpecResidueField p) (𝟙 C) j
      (𝟙 (Spec (.of R))) (by simp) (by simpa using hj.symm)
  have hm₀ : m ≫ (f).fiberι p = projectiveResidueFiberMap (X := C) p := by
    change pullback.map _ _ _ _ _ _ _ _ _ ≫ pullback.fst _ _ = pullback.fst _ _
    simp
  have hm : IsPullback m (projectiveResidueFiber (X := C) p ↘ Spec (.of K))
      ((f).fiber p ↘ Spec (.of k)) (Spec.algebraMap k K) := by
    refine IsPullback.of_right (h₁₂ := (f).fiberι p) ?_ ?_
      (IsPullback.of_hasPullback f ((Spec (.of R)).fromSpecResidueField p))
    · rw [hm₀, show Spec.algebraMap k K = j from rfl, hj]
      change IsPullback (pullback.fst f b) (pullback.snd f b) f b
      exact IsPullback.of_hasPullback f b
    · change m ≫ pullback.snd f ((Spec (.of R)).fromSpecResidueField p) =
        pullback.snd f b ≫ j
      simp [m]
  let I := (Scheme.Modules.pullback ((f).fiberι p)).obj M
  have : IsProper ((f).fiber p ↘ Spec (.of k)) := inferInstanceAs
    (IsProper (pullback.snd f ((Spec (.of R)).fromSpecResidueField p)))
  have : SmoothOfRelativeDimension 1 ((f).fiber p ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1
      (pullback.snd f ((Spec (.of R)).fromSpecResidueField p)))
  have : IsIntegral ((f).fiber p) := inferInstance
  have : ConnectedSpace ((f).fiber p) := inferInstance
  have : CompactSpace ((f).fiber p) := QuasiCompact.compactSpace_of_compactSpace
    ((f).fiber p ↘ Spec (.of k))
  have : QuasiSeparatedSpace ((f).fiber p) := quasiSeparatedSpace_of_quasiSeparated
    ((f).fiber p ↘ Spec (.of k))
  have : FiniteDimensional k (Cohomology I 1) :=
    finiteDimensional_cohomology_of_smooth_of_connected k I 1
  let η : (Scheme.Modules.pullback m).obj I ≅
      (Scheme.Modules.pullback (projectiveResidueFiberMap (X := C) p)).obj M :=
    (Scheme.Modules.pullbackComp m ((f).fiberι p)).app M ≪≫
      (Scheme.Modules.pullbackCongr hm₀).app M
  exact (isNonspecialRankOneOnField_iff_of_isPullback hm I).symm.trans
    (isNonspecialRankOneOnField_iff_of_iso (k := K) η)

end AffineFibre

section GeneralOpen

variable {R : Type u} [CommRing R] {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]

local notation "f" => (C ↘ Spec (CommRingCat.of R))

set_option backward.isDefEq.respectTransparency false in
/-- The nonspecial rank-one locus on any locally Noetherian testing scheme is
open for a smooth proper geometrically integral curve finite over the projective line. -/
theorem isOpen_isNonspecialRankOneAt_of_finite_to_projectiveLine
    (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]
    {X T : Scheme.{u}} [IsLocallyNoetherian T]
    {q : X ⟶ T} {g : X ⟶ C} {v : T ⟶ Spec (.of R)}
    (h : IsPullback g q f v) (L : InvertibleSheaf X) :
    IsOpen {t : T | IsNonspecialRankOneAt q L.obj t} := by
  have hq : IsProper q := MorphismProperty.of_isPullback h inferInstance
  have hqS : SmoothOfRelativeDimension 1 q := MorphismProperty.of_isPullback h inferInstance
  have hqG : GeometricallyIntegral q := MorphismProperty.of_isPullback h inferInstance
  let W : Set T := {t | IsNonspecialRankOneAt q L.obj t}
  change IsOpen W
  refine isOpen_iff_mem_nhds.mpr fun t ht ↦ ?_
  obtain ⟨U, hU, htU, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := T) (U := ⊤) (x := t) (Opens.mem_top t)
  let A := ↥Γ(T, U)
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let v' : Spec (.of A) ⟶ T := hU.fromSpec
  have hv' : IsOpenImmersion v' := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have hrange : Set.range v' = (U : Set T) := hU.range_fromSpec
  obtain ⟨s, hs⟩ : t ∈ Set.range v' := hrange ▸ htU
  obtain ⟨a, ha⟩ := Spec.map_surjective (v' ≫ v)
  let : Algebra R A := a.hom.toAlgebra
  have ha' : v' ≫ v = Spec.algebraMap R A := ha.symm
  let Y := pullback q v'
  let g' : Y ⟶ X := pullback.fst q v'
  let q' : Y ⟶ Spec (.of A) := pullback.snd q v'
  let : Y.Over (Spec (.of A)) := ⟨q'⟩
  have hloc : IsPullback g' q' q v' := IsPullback.of_hasPullback q v'
  have hloc' : IsPullback (g' ≫ g) q' f (Spec.algebraMap R A) :=
    ha' ▸ hloc.paste_horiz h
  have : IsProper (Y ↘ Spec (.of A)) :=
    show IsProper q' from MorphismProperty.of_isPullback hloc hq
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of A)) :=
    show SmoothOfRelativeDimension 1 q' from MorphismProperty.of_isPullback hloc hqS
  have : Smooth (Y ↘ Spec (.of A)) := SmoothOfRelativeDimension.smooth 1 _
  have : Flat (Y ↘ Spec (.of A)) := inferInstance
  have : GeometricallyIntegral (Y ↘ Spec (.of A)) :=
    show GeometricallyIntegral q' from MorphismProperty.of_isPullback hloc hqG
  obtain ⟨π', hπ', hφ'⟩ := exists_finite_to_projectiveLine_of_affine_baseChange (A := A) (Y := Y) hloc' π
  let L' := (InvertibleSheaf.pullback g').obj L
  have h' := isOpen_nonspecial_rank_one_of_finite_to_projectiveLine (R := A) (X := Y) π' L'
  have hWi : IsOpen (v' ⁻¹' W) := by
    have hSet : v' ⁻¹' W = {p : PrimeSpectrum A | IsNonspecialRankOneOnField
        p.asIdeal.ResidueField ((Scheme.Modules.pullback
          (projectiveResidueFiberMap (X := Y) p)).obj L'.obj)} :=
      Set.ext fun p ↦
        (isNonspecialRankOneAt_iff_of_isPullback hloc L.obj p).symm.trans
          (isNonspecialRankOneAt_spec_iff (R := A) (C := Y) L'.obj p)
    rw [hSet]
    exact h'
  have hover : IsOpen (v' '' (v' ⁻¹' W)) := v'.isOpenMap _ hWi
  exact Filter.mem_of_superset (hover.mem_nhds ⟨s, by simpa only [Set.mem_preimage, hs] using ht, hs⟩)
    (Set.image_preimage_subset v' W)

end GeneralOpen

#print axioms exists_finite_to_projectiveLine_of_affine_baseChange
#print axioms isNonspecialRankOneAt_spec_iff
#print axioms isOpen_isNonspecialRankOneAt_of_finite_to_projectiveLine

end
end GonalityDensity
