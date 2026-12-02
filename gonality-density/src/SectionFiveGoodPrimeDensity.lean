import SectionFiveDVRArithmetic
import SectionFiveGoodPrimeGeneric

/-! # Density from special-fibre estimates at a prime of good reduction -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti.AlgebraicGeometry GonalitySpecialization NajmanSupersingular.YOneModel

namespace SectionFive.GoodPrime

noncomputable section

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Gonality and exclusion of varying divisor families on the special fibre imply
finiteness in each degree below the same threshold on the rational modular curve. -/
theorem density_of_special_estimates
    (N p : ℕ) [NeZero N] [Fact p.Prime] (hp : ¬ p ∣ N) (hN : 4 ≤ N)
    {k : Type} [Field k] [Algebra (ZMod p) k]
    [SmoothOfRelativeDimension 1 (modelStructure p N hp)]
    [IsProper (modelStructure p N hp)] [GeometricallyIntegral (modelStructure p N hp)]
    (J t : ℕ)
    (hGonality : ∀ (d : ℕ), t * d < J →
      ∀ {K : Type} [Field K] (g : Spec (.of K) ⟶ Spec (.of (DVR p))),
        d < fieldMorphismGonality (pullback.fst g (modelStructure p N hp)))
    (hExclude : ∀ {C : Scheme} (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
      [IsProper c] [GeometricallyIntegral c] (i : geometricCurve N k ⟶ C)
      [IsOpenImmersion i] (_hi : i ≫ c = structureMap N k) (d : ℕ), t * d < J →
        ¬ HasVaryingResidueDivisorFamily c d) :
    SporadicLifts.DensityBound (curve N hN ↘ Spec (.of ℚ)) J t := by
  apply (densityBound_curve_iff N p hp hN J t).mpr
  intro d hd
  by_contra hInf
  let R := DVR p
  let f := modelStructure p N hp
  let j := modelJMap p N hp
  have : IsFinite j := modelJMap_isFinite p N hp hN
  let : IsFractionRing R ℚ :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (prime p).asIdeal.primeCompl R ℚ
  let κ := ResidueField R
  let e := residueFieldIso p
  let : PerfectField κ := PerfectField.of_ringEquiv e.symm
  let : Algebra κ k := ((algebraMap (ZMod p) k).comp e.toRingHom).toAlgebra
  obtain ⟨σ, hσ⟩ := exists_model_section N p hp hN
  have hVary := hasVaryingResidueDivisorFamily_of_infinite (k := k)
    f j (modelJMap_comp p N hp) σ hσ d (fun g ↦ hGonality d hd g) hInf
  let s := residueExtensionBase (R := R) (k := k)
  let a := (algebraMap κ k).comp (algebraMap R κ)
  have hs : fieldBase p a = s := by
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hNk : (N : k) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod p) k)]
    exact (map_ne_zero (algebraMap (ZMod p) k)).mpr
      (fun h ↦ hp ((ZMod.natCast_eq_zero_iff N p).mp h))
  let c := fieldFibreStructure p N hp a
  have : IsProper c := inferInstanceAs (IsProper (pullback.fst (fieldBase p a) f))
  have : SmoothOfRelativeDimension 1 c :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst (fieldBase p a) f))
  have : GeometricallyIntegral c :=
    inferInstanceAs (GeometricallyIntegral (pullback.fst (fieldBase p a) f))
  let i := fieldFibreOpen p N hp a hNk
  have : IsOpenImmersion i := fieldFibreOpen_isOpenImmersion p N hp a hN hNk
  have hSpecial : HasVaryingResidueDivisorFamily c d := by
    let family (g : Spec (.of k) ⟶ Spec (.of R)) : Prop :=
      HasVaryingResidueDivisorFamily (pullback.fst g f) d
    exact Eq.mpr (congrArg family hs) hVary
  exact hExclude c i (fieldFibreOpen_comp p N hp a hNk) d hd hSpecial

#print axioms density_of_special_estimates

end
end SectionFive.GoodPrime
