import DensityMordellLangAbelianModelSpreading
import DensityMordellLangSpreadCommutative
import DensityMordellLangWeakMordellWeil
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-! # Good reduction outside finitely many primes and weak Mordell–Weil -/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open IsDedekindDomain NumberField

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k] [NumberField k]

local notation "UnitK" => 𝟙_ (Over (Spec (CommRingCat.of k)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- An abelian variety over a number field has a smooth proper commutative group model
at every finite place outside a finite set. -/
theorem exists_finite_exceptional_set_of_abelianDvrGroupModels (A : AbelianVariety k) :
    ∃ S : Set (HeightOneSpectrum (𝓞 k)), S.Finite ∧
      ∀ v ∉ S, Nonempty (AbelianDvrGroupModel A v) := by
  obtain ⟨V, j, b, hj, hb, G, hGS, hGP, ⟨e⟩⟩ := exists_smoothProper_group_model_over_open A
  let O := 𝓞 k
  let X := Spec (.of O)
  have hη : genericPoint X ∈ j.opensRange := by
    change genericPoint X ∈ Set.range j
    have h := range_specAlgebraMap_fractionRing (R := O) (K := k)
    have hz : genericPoint X ∈ Set.range (b ≫ j) := by
      rw [hb, h]
      exact Set.mem_singleton _
    obtain ⟨x, hx⟩ := hz
    exact ⟨b x, hx⟩
  obtain ⟨W, ⟨s, rfl⟩, hs, hW⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    PrimeSpectrum.isBasis_basic_opens (U := j.opensRange) (x := genericPoint X) hη
  have hsne : s ≠ 0 := by
    intro h
    simp [h] at hs
  let S := {v : HeightOneSpectrum O | s ∈ v.asIdeal}
  have hS : S.Finite := by
    have hi : Ideal.span {s} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    exact (Ideal.finite_factors hi).subset (fun v hv ↦ Ideal.dvd_span_singleton.mpr hv)
  refine ⟨S, hS, fun v hv ↦ ?_⟩
  let R := Localization.AtPrime v.asIdeal
  let p := Spec.algebraMap O R
  have hu : IsUnit (algebraMap O R s) :=
    IsLocalization.map_units R (⟨s, hv⟩ : v.asIdeal.primeCompl)
  have hp : Set.range p ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    apply hW
    change p x ∈ PrimeSpectrum.basicOpen s
    change (algebraMap O R s) ∉ x.asIdeal
    intro hx
    exact x.isPrime.ne_top (x.asIdeal.eq_top_of_isUnit_mem hx hu)
  let q := IsOpenImmersion.lift j p hp
  let g : Spec (.of k) ⟶ Spec (.of R) := Spec.algebraMap R k
  have hq : q ≫ j = p := IsOpenImmersion.lift_fac _ _ _
  have hg : g ≫ q = b := by
    apply (cancel_mono j).mp
    rw [Category.assoc, hq, hb]
    exact Spec.algebraMap_comp_algebraMap O R k
  let M := (Over.pullback q).mapGrp.obj G
  have hMP : IsProper M.X.hom := inferInstanceAs (IsProper (pullback.snd G.X.hom q))
  have hMS : Smooth M.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom q))
  let eM : Grp.mk A.toOver ≅ (Over.pullback g).mapGrp.obj M :=
    e ≪≫ ((Over.mapGrpPullbackCompOfEq g hg).app G).symm
  exact ⟨⟨M, hMP, hMS, isCommMonObj_of_abelian_genericFibre (IsFractionRing.injective R k) A M eM,
    eM⟩⟩

/-- Weak Mordell–Weil for abelian varieties over number fields. -/
theorem finite_rational_quotient_abelianVariety (A : AbelianVariety k) (n : ℕ) (hn : n ≠ 0) :
    Finite (Additive (UnitK ⟶ A.toOver) ⧸ multiplicationRange (Additive (UnitK ⟶ A.toOver)) n) := by
  obtain ⟨S, hS, hModel⟩ := exists_finite_exceptional_set_of_abelianDvrGroupModels A
  exact finite_rational_quotient_of_abelian_goodReduction A n hn S hS hModel

/-- A nonnegative quadratic Northcott height upgrades weak Mordell–Weil to finite generation
on the actual rational point group. -/
theorem moduleFinite_rationalPointGroup_of_quadraticNorthcott (A : AbelianVariety k)
    (Q : QuadraticMap ℤ (Additive (UnitK ⟶ A.toOver)) ℝ) [Northcott Q] (hQ : ∀ x, 0 ≤ Q x) :
    Module.Finite ℤ (Additive (UnitK ⟶ A.toOver)) := by
  have := finite_rational_quotient_abelianVariety A 2 (by decide)
  exact moduleFinite_of_weakMordellWeil_and_quadraticNorthcott 2 (by decide) Q hQ

#print axioms exists_finite_exceptional_set_of_abelianDvrGroupModels
#print axioms finite_rational_quotient_abelianVariety
#print axioms moduleFinite_rationalPointGroup_of_quadraticNorthcott

end
end GonalityDensity
