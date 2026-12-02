import DensityPicardNonspecialResidueGenus

/-!
# Constant genus over a connected base

For the smooth proper family finite over the projective line, fibre genus is
locally constant. In particular the generic and closed fibres over a DVR
have the same genus.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme Scheme.Modules
open Module (finrank)

namespace GonalityDensity

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))]
  [GeometricallyIntegral (X ↘ Spec (.of R))]

local notation "f" => X ↘ Spec (CommRingCat.of R)

local instance (p : PrimeSpectrum R) :
    (projectiveResidueFiber (X := X) p).Over (Spec (.of p.asIdeal.ResidueField)) :=
  ⟨pullback.snd f (Spec.algebraMap R p.asIdeal.ResidueField)⟩

set_option backward.isDefEq.respectTransparency false in
omit [IsNoetherianRing R] in
/-- The affine residue fibre computes the intrinsic geometric fibre genus. -/
theorem residueFibreGenus_spec (p : PrimeSpectrum R) :
    residueFibreGenus f p = finrank p.asIdeal.ResidueField
      (Cohomology (InvertibleSheaf.trivial (projectiveResidueFiber (X := X) p)).obj 1) := by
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
  let m : projectiveResidueFiber (X := X) p ⟶ (f).fiber p :=
    pullback.map f b f ((Spec (.of R)).fromSpecResidueField p) (𝟙 X) j
      (𝟙 (Spec (.of R))) (by simp) (by simpa using hj.symm)
  have hm₀ : m ≫ (f).fiberι p = projectiveResidueFiberMap (X := X) p := by
    change pullback.map _ _ _ _ _ _ _ _ _ ≫ pullback.fst _ _ = pullback.fst _ _
    simp
  have hm : IsPullback m (projectiveResidueFiber (X := X) p ↘ Spec (.of K))
      ((f).fiber p ↘ Spec (.of k)) (Spec.algebraMap k K) := by
    refine IsPullback.of_right (h₁₂ := (f).fiberι p) ?_ ?_
      (IsPullback.of_hasPullback f ((Spec (.of R)).fromSpecResidueField p))
    · rw [hm₀, show Spec.algebraMap k K = j from rfl, hj]
      exact IsPullback.of_hasPullback f b
    · change m ≫ pullback.snd f ((Spec (.of R)).fromSpecResidueField p) =
        pullback.snd f b ≫ j
      simp [m]
  have : IsProper ((f).fiber p ↘ Spec (.of k)) := inferInstanceAs
    (IsProper (pullback.snd f ((Spec (.of R)).fromSpecResidueField p)))
  have : SmoothOfRelativeDimension 1 ((f).fiber p ↘ Spec (.of k)) := inferInstanceAs
    (SmoothOfRelativeDimension 1 (pullback.snd f ((Spec (.of R)).fromSpecResidueField p)))
  have : ConnectedSpace ↥((f).fiber p) := inferInstance
  exact (finrank_cohomology_one_trivial_eq_of_isPullback_of_smooth hm).symm

set_option backward.isDefEq.respectTransparency false in
/-- The geometric genus on the smooth proper fibres is locally constant on
the Noetherian affine base, using the finite map to the projective line. -/
theorem isLocallyConstant_residueFibreGenus_of_finite_to_projectiveLine
    (π : X ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))] :
    IsLocallyConstant (residueFibreGenus f) := by
  have : Flat f := inferInstance
  have : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from f]
    infer_instance
  let L := InvertibleSheaf.trivial X
  have (n : ℕ) : Module.Finite R (Cohomology L.obj n) :=
    finite_cohomology_of_isFinite_to_projectiveLine R π L.obj n
  let E (p : PrimeSpectrum R) := projectiveResidueFiber (X := X) p
  let g (p : PrimeSpectrum R) := projectiveResidueFiberMap (X := X) p
  have hp (p : PrimeSpectrum R) : IsProper (E p ↘ Spec (.of p.asIdeal.ResidueField)) :=
    inferInstanceAs (IsProper (pullback.snd f (Spec.algebraMap R p.asIdeal.ResidueField)))
  have hs (p : PrimeSpectrum R) : SmoothOfRelativeDimension 1
      (E p ↘ Spec (.of p.asIdeal.ResidueField)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1
      (pullback.snd f (Spec.algebraMap R p.asIdeal.ResidueField)))
  have hg (p : PrimeSpectrum R) : GeometricallyIntegral
      (E p ↘ Spec (.of p.asIdeal.ResidueField)) :=
    inferInstanceAs (GeometricallyIntegral
      (pullback.snd f (Spec.algebraMap R p.asIdeal.ResidueField)))
  have hc (p : PrimeSpectrum R) : ConnectedSpace ↥(E p) :=
    GeometricallyConnected.connectedSpace_of_subsingleton
      (E p ↘ Spec (.of p.asIdeal.ResidueField))
  have hv (p : PrimeSpectrum R) (n : ℕ) (hn : 2 ≤ n) :
      Subsingleton (Cohomology ((Scheme.Modules.pullback (g p)).obj L.obj) n) :=
    subsingleton_cohomology_of_two_le_of_smooth_of_connected p.asIdeal.ResidueField _ n hn
  have hχ := isLocallyConstant_eulerCharBelow_fiber (R := R) L.obj
    (fun x ↦ invertibleSheaf_flat_baseStalk L x) (fun _ ↦ inferInstance) 2 hv
  have he (p : PrimeSpectrum R) :
      eulerCharBelow p.asIdeal.ResidueField (E p)
        ((Scheme.Modules.pullback (g p)).obj L.obj) 2 =
      1 - (residueFibreGenus f p : ℤ) := by
    rw [eulerCharBelow_two, residueFibreGenus_spec p]
    let e : (Scheme.Modules.pullback (g p)).obj L.obj ≅ (InvertibleSheaf.trivial (E p)).obj :=
      InvertibleSheaf.pullbackTrivialObjIso (g p)
    rw [finrank_cohomology_congr p.asIdeal.ResidueField e 0,
      finrank_cohomology_congr p.asIdeal.ResidueField e 1,
      finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral]
    norm_num [E]
  have hInt : IsLocallyConstant (fun p : PrimeSpectrum R ↦ (residueFibreGenus f p : ℤ)) := by
    convert (IsLocallyConstant.of_constant (fun _ : PrimeSpectrum R ↦ (1 : ℤ))
      (fun _ _ ↦ rfl)).sub hχ using 1
    funext p
    rw [Pi.sub_apply, he p]
    omega
  apply IsLocallyConstant.iff_isOpen_fiber.mpr
  intro n
  have heq : (residueFibreGenus f ⁻¹' {n}) =
      (fun p : PrimeSpectrum R ↦ (residueFibreGenus f p : ℤ)) ⁻¹' {(n : ℤ)} := by
    ext p
    simp
  rw [heq]
  exact (IsLocallyConstant.iff_isOpen_fiber.mp hInt) (n : ℤ)

set_option backward.isDefEq.respectTransparency false in
/-- Any two residue fibres of the relative curve over a connected base have
the same genus. This applies to the generic and closed points of a DVR. -/
theorem residueFibreGenus_eq_of_preconnected
    [PreconnectedSpace ↥(Spec (.of R))] (π : X ⟶ projectiveLine R)
    [IsFinite π] [π.IsOver (Spec (.of R))] (p q : Spec (.of R)) :
    residueFibreGenus f p = residueFibreGenus f q :=
  (isLocallyConstant_residueFibreGenus_of_finite_to_projectiveLine π).apply_eq_of_isPreconnected
    isPreconnected_univ (Set.mem_univ p) (Set.mem_univ q)

#print axioms isLocallyConstant_residueFibreGenus_of_finite_to_projectiveLine
#print axioms residueFibreGenus_eq_of_preconnected

end
end GonalityDensity
