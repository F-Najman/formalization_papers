import DensityTranslationIntersection
import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity

/-!
# The nonspecial locus for relative Picard charts

For a flat projective family of curves over a Noetherian affine base, fibre
degree is locally constant and the locus where a line bundle has exactly one
section and vanishing first cohomology is open.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme Module

namespace GonalityDensity

universe u

noncomputable section

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
  [Flat (X ↘ Spec (.of R))]

local instance (p : PrimeSpectrum R) :
    (projectiveResidueFiber (X := X) p).Over (Spec (.of p.asIdeal.ResidueField)) :=
  ⟨pullback.snd (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))⟩

local instance (p : PrimeSpectrum R) :
    (projectiveResidueFiber (X := X) p).IsProjectiveOver p.asIdeal.ResidueField :=
  isProjectiveOver_of_isPullbackSpecAlgebraMap (IsPullback.of_hasPullback _ _)

private theorem isLocallyConstant_euler_on_curve_fibres
    (hdim : ∀ p : PrimeSpectrum R, topologicalKrullDim (projectiveResidueFiber (X := X) p) ≤ 1)
    (L : LineBundleClass X) :
    IsLocallyConstant fun p : PrimeSpectrum R ↦
      LineBundleClass.eulerCharBelow p.asIdeal.ResidueField
        (LineBundleClass.pullback (projectiveResidueFiberMap (X := X) p) L) 2 := by
  apply isLocallyConstant_lineBundle_eulerCharBelow_residueFiber
  intro p F _ n hn
  exact subsingleton_cohomology_of_projective_dim_le (K := p.asIdeal.ResidueField) 1 (hdim p) F hn

/-- The Euler degree of a relative line-bundle class is locally constant. -/
theorem isLocallyConstant_lineBundle_eulerDegree_residueFiber
    (hdim : ∀ p : PrimeSpectrum R, topologicalKrullDim (projectiveResidueFiber (X := X) p) ≤ 1)
    (L : LineBundleClass X) :
    IsLocallyConstant fun p : PrimeSpectrum R ↦
      LineBundleClass.eulerDegree p.asIdeal.ResidueField
        (LineBundleClass.pullback (projectiveResidueFiberMap (X := X) p) L) := by
  have h := (isLocallyConstant_euler_on_curve_fibres hdim L).sub
    (isLocallyConstant_euler_on_curve_fibres hdim 1)
  simpa only [LineBundleClass.eulerDegree_eq_eulerCharBelow_sub, LineBundleClass.pullback_one, Pi.sub_def]
    using h

private abbrev residueLineBundle (L : InvertibleSheaf X) (p : PrimeSpectrum R) :=
  (InvertibleSheaf.pullback (projectiveResidueFiberMap (X := X) p)).obj L

/-- The locus where the first cohomology of a line bundle vanishes is open. -/
theorem isOpen_subsingleton_lineBundle_cohomology_one_residueFiber (L : InvertibleSheaf X) :
    IsOpen {p : PrimeSpectrum R | Subsingleton (Cohomology (residueLineBundle L p).obj 1)} := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of R))]
    infer_instance
  have h := (upperSemicontinuous_finrank_cohomology_fiber (R := R) L.obj
    (invertibleSheaf_flat_baseStalk L) (fun _ ↦ inferInstance) 1).isOpen_preimage 1
  convert h using 1
  ext p
  change Subsingleton (Cohomology (residueLineBundle L p).obj 1) ↔
    finrank p.asIdeal.ResidueField (Cohomology (residueLineBundle L p).obj 1) < 1
  rw [Nat.lt_one_iff, Module.finrank_zero_iff]

/-- The fibrewise condition defining the nonspecial Abel chart is open. -/
theorem isOpen_lineBundle_nonspecial_rankOne_residueFiber
    (hdim : ∀ p : PrimeSpectrum R, topologicalKrullDim (projectiveResidueFiber (X := X) p) ≤ 1)
    (L : InvertibleSheaf X) :
    IsOpen {p : PrimeSpectrum R | finrank p.asIdeal.ResidueField (Cohomology (residueLineBundle L p).obj 0) = 1 ∧
      Subsingleton (Cohomology (residueLineBundle L p).obj 1)} := by
  have hχ := isLocallyConstant_euler_on_curve_fibres hdim (LineBundleClass.mk L)
  have hχ₁ := (IsLocallyConstant.iff_isOpen_fiber.mp hχ) 1
  have h := hχ₁.inter (isOpen_subsingleton_lineBundle_cohomology_one_residueFiber L)
  convert h using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  rw [LineBundleClass.pullback_mk, LineBundleClass.eulerCharBelow_mk, eulerCharBelow_two]
  constructor <;> rintro ⟨hc, hv⟩ <;> refine ⟨?_, hv⟩
  · let _ := hv
    simp [hc, Module.finrank_zero_of_subsingleton]
  · let _ := hv
    simpa [Module.finrank_zero_of_subsingleton] using hc

end

end GonalityDensity

#print axioms GonalityDensity.isLocallyConstant_lineBundle_eulerDegree_residueFiber
#print axioms GonalityDensity.isOpen_subsingleton_lineBundle_cohomology_one_residueFiber
#print axioms GonalityDensity.isOpen_lineBundle_nonspecial_rankOne_residueFiber
