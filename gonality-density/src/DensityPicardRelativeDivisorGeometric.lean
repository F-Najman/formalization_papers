import DensityPicardRelativeDivisorAbel

/-!
# Geometric points of the relative nonspecial divisor open

A nonspecial line bundle on a field-valued fibre of the relative curve lifts
to the nonspecial divisor open of its own fibre genus.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.Modules
open Module (finrank)

namespace GonalityDensity

noncomputable section

universe u

section FieldFibre

variable {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
  [IsProper (Y ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K))]
  [GeometricallyIntegral (Y ↘ Spec (.of K))]

local notation "q" => Y ↘ Spec (CommRingCat.of K)

set_option backward.isDefEq.respectTransparency false in
/-- On a field base the nonspecial condition at the base point is the ordinary
condition on the total curve. -/
theorem isNonspecialRankOneAt_iff_of_fieldBase
    (M : Y.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (p : PrimeSpectrum K) :
    IsNonspecialRankOneAt q M p ↔ IsNonspecialRankOneOnField K M := by
  let F := p.asIdeal.ResidueField
  let s := Spec.algebraMap K F
  let Z := projectiveResidueFiber (X := Y) p
  let : Z.Over (Spec (.of F)) := ⟨pullback.snd q s⟩
  have : CompactSpace ↥Y := QuasiCompact.compactSpace_of_compactSpace q
  have : QuasiSeparatedSpace ↥Y := quasiSeparatedSpace_of_quasiSeparated q
  have : ConnectedSpace ↥Y := GeometricallyConnected.connectedSpace_of_subsingleton q
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  have : FiniteDimensional K (Cohomology M 1) :=
    finiteDimensional_cohomology_of_smooth_of_connected K M 1
  exact (isNonspecialRankOneAt_spec_iff (R := K) (C := Y) M p).trans
    (isNonspecialRankOneOnField_iff_of_isPullback
      (X := Y) (Y := Z) (IsPullback.of_hasPullback q s) M)

end FieldFibre

section Relative

variable {R K : Type u} [CommRing R] [IsNoetherianRing R] [Field K] [Algebra R K]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]

local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "s" => Spec.algebraMap R K
local notation "Y" => pullback s f
local instance : (Y).Over (Spec (.of K)) := ⟨pullback.fst s f⟩

set_option backward.isDefEq.respectTransparency false in
omit [IsNoetherianRing R] [GeometricallyIntegral (C ↘ Spec (.of R))] in
/-- A nonzero section of a line bundle of specified Euler degree on an
integral field-valued fibre gives a divisor of that degree on the relative curve. -/
theorem exists_degreeDivisor_of_fieldBase_section [IsIntegral (Y)]
    (L : InvertibleSheaf Y) (d : ℕ) (hd : L.eulerDegree K = d)
    [Nontrivial (Cohomology L.obj 0)] :
    ∃ D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op (Over.mk s)),
      LineBundleClass.mk (effectiveDivisorAssociatedLineBundle f D) = LineBundleClass.mk L := by
  let q := Y ↘ Spec (.of K)
  have : IsProper q := inferInstanceAs (IsProper (pullback.fst s f))
  have : SmoothOfRelativeDimension 1 q :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback s f).flip inferInstance
  obtain ⟨a, ha⟩ := exists_ne (0 : Scheme.Modules.Cohomology L.obj 0)
  let v := cohomologyZeroEquiv L.obj a
  have hv : v ≠ 0 := by
    intro hz
    apply ha
    apply (cohomologyZeroEquiv L.obj).injective
    exact hz.trans (by
      rw [← cohomologyZeroBaseLinearEquiv_apply K Y]
      exact (map_zero _).symm)
  have : ConnectedSpace ↥(Y : Scheme.{u}) := inferInstance
  have hFin := Scheme.Modules.finiteDimensional_cohomology_zero_trivial_of_universallyClosed K Y
  have : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial Y).obj 1) :=
    finiteDimensional_cohomology_of_smooth_of_connected K (InvertibleSheaf.trivial Y).obj 1
  have : FiniteDimensional K (Cohomology L.obj 1) :=
    finiteDimensional_cohomology_of_smooth_of_connected K L.obj 1
  have : FiniteDimensional K (Cohomology L.obj 0) :=
    finiteDimensional_cohomology_of_smooth_of_connected K L.obj 0
  obtain ⟨I, hI, hClass, hDeg⟩ := L.exists_isEffectiveCartier_eulerDegree_eq_of_ne_zero K v hv
  have hRel : I.IsRelativeEffectiveCartier (pullback.fst s f) := ⟨hI, inferInstance⟩
  have hRank : (I.subschemeι ≫ pullback.fst s f).finrank = fun _ ↦ d := by
    funext x
    rw [Subsingleton.elim x default]
    exact_mod_cast hDeg.symm.trans hd
  let D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op (Over.mk s)) :=
    ⟨⟨I, (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mpr hRel⟩, hRank⟩
  refine ⟨D, ?_⟩
  change LineBundleClass.mk hI.toInvertibleSheaf.dual = _
  rw [← LineBundleClass.inv_mk, hClass, inv_inv]

set_option backward.isDefEq.respectTransparency false in
/-- A nonspecial rank-one line bundle on a field-valued fibre lifts to the
degree-divisor chart when the chart degree equals that fibre's genus. -/
theorem exists_nonspecialDegreeDivisorOpen_lift_of_fieldBase
    {d : ℕ} {H : Over (Spec (.of R))}
    (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)
    (hd : finrank K (Cohomology (InvertibleSheaf.trivial Y).obj 1) = d) (L : InvertibleSheaf Y)
    (hL : IsNonspecialRankOneOnField K L.obj) :
    ∃ a : Over.mk s ⟶ Over.mk ((nonspecialDegreeDivisorOpen π r).ι ≫ H.hom),
      (relativePicardFppfSheaf f).obj.map a.op (nonspecialDegreeDivisorOpen_class π r) =
        (relativePicardToFppfSheaf f).app (op (Over.mk s)) (relativePicardAddPresheafMk f
          (op (Over.mk s)) (LineBundleClass.mk L)) := by
  let q := Y ↘ Spec (.of K)
  have : IsProper q := inferInstanceAs (IsProper (pullback.fst s f))
  have : SmoothOfRelativeDimension 1 q :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback s f).flip inferInstance
  have : GeometricallyIntegral q :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback s f).flip inferInstance
  have : IsIntegral (Y) := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : ConnectedSpace ↥(Y : Scheme.{u}) := GeometricallyConnected.connectedSpace_of_subsingleton q
  have : Nontrivial (Cohomology L.obj 0) := Module.nontrivial_of_finrank_eq_succ (n := 0) hL.1
  have heuler : L.eulerDegree K = d := by
    let _ := hL.2
    rw [← hd, InvertibleSheaf.eulerDegree_eq_finrank_sub, hL.1,
      Module.finrank_zero_of_subsingleton, finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral]
    omega
  obtain ⟨D, hD⟩ := exists_degreeDivisor_of_fieldBase_section L d heuler
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hD
  let b := r.homEquiv.symm D
  have hdiv : IsNonspecialRankOneOnField K (X := Y)
      (effectiveDivisorAssociatedLineBundle f (r.homEquiv b)).obj := by
    dsimp only [b]
    rw [Equiv.apply_symm_apply]
    exact (isNonspecialRankOneOnField_iff_of_iso (k := K) (X := Y) e).mpr hL
  obtain ⟨a, ha, _⟩ := (existsUnique_lift_nonspecialDegreeDivisorOpen_iff π r b).mpr
    (fun p ↦ (isNonspecialRankOneAt_iff_of_fieldBase («Y» := Y)
      (effectiveDivisorAssociatedLineBundle f (r.homEquiv b)).obj p).mpr hdiv)
  refine ⟨a, ?_⟩
  rw [nonspecialDegreeDivisorOpen_class_map, ha, Equiv.apply_symm_apply,
    effectiveDivisorPicardClass_eq_associatedLineBundle, hD]

end Relative

#print axioms isNonspecialRankOneAt_iff_of_fieldBase
#print axioms exists_degreeDivisor_of_fieldBase_section
#print axioms exists_nonspecialDegreeDivisorOpen_lift_of_fieldBase

end
end GonalityDensity
