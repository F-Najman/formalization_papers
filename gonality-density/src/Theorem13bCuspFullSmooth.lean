import Theorem13bCuspSpecialRegularity
import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus

/-! The arithmetic full-level special fibre is smooth, including above j-infinity. -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry Polynomial SectionFive.GoodPrime
open TheoremTwelve.ArithmeticFull
open scoped PowerSeries

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (hg : ¬ p ∣ N) (hl : 4 ≤ N)

local notation "R" => DVR p
local notation "κ" => IsLocalRing.ResidueField R
private abbrev fullModelJ := (fullProjectiveJ N p hg hl).fromNormalization
local notation "f" => fullModelJ N p hg hl
local notation "b" => projectiveLine.baseChangeProjection R κ
local notation "Z" => pullback f b
local notation "g" => pullback.snd f b
local notation "P" => projectiveLine κ
local notation "s" => g ≫ (P ↘ Spec (CommRingCat.of κ))
local notation "a" => goodPrimeAffineJ N p hg hl

private abbrev coeffMap : Spec (.of κ[X]) ⟶ Spec (.of R[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (IsLocalRing.residue R)))

private abbrev compactFullSpecialFiniteChart := pullback a (coeffMap p)

private theorem fullSpecialFiniteChart_sm :
    Smooth (pullback.snd a (coeffMap p) ≫ Spec.algebraMap κ κ[X]) := by
  let H := (IsPullback.of_hasPullback a (coeffMap p)).paste_vert (isPullback_SpecMap_polynomial R κ)
  have H' : IsPullback _ _ (a ≫ Spec.algebraMap R R[X]) (Spec.algebraMap R κ) := H
  rw [goodPrimeAffineJ_over] at H'
  have : Smooth (goodPrimeFamily N p hg hl).structureMap :=
    (goodPrimeFamily_smooth N p hg hl).smooth
  exact MorphismProperty.of_isPullback H' inferInstance

private theorem finiteChart_isPullback :
    ∃ j : compactFullSpecialFiniteChart N p hg hl ⟶ Z,
      IsPullback j (pullback.snd a (coeffMap p)) g (projectiveLine.polynomialChartι κ 0) := by
  have H := (IsPullback.of_hasPullback a (coeffMap p)).paste_horiz (compactFull_affineJ_pullback N p hg hl)
  have hC : projectiveLine.polynomialChartι κ 0 ≫ b =
      coeffMap p ≫ projectiveLine.polynomialChartι R 0 :=
    projectiveLine.polynomialChartι_comp_baseChangeProjection R κ 0
  rw [← hC] at H
  exact ⟨_, H.of_right' (IsPullback.of_hasPullback f b)⟩

private theorem infinityChart_isPullback :
    ∃ j : arithmeticFullSpecialInfinity N p hg hl ⟶ Z,
      IsPullback j (arithmeticFullSpecialInfinityStructure N p hg hl)
        g (projectiveLine.polynomialChartι κ 1) := by
  let q := projectiveLine.polynomialChartι R 1
  let t := arithmeticFullInfinityStructure N p hg hl
  have H := (IsPullback.of_hasPullback t (coeffMap p)).paste_horiz (IsPullback.of_hasPullback f q)
  have hC : projectiveLine.polynomialChartι κ 1 ≫ b = coeffMap p ≫ q :=
    projectiveLine.polynomialChartι_comp_baseChangeProjection R κ 1
  rw [← hC] at H
  exact ⟨_, H.of_right' (IsPullback.of_hasPullback f b)⟩

private theorem mem_range_arithmeticSpecialInfinityPoint (x : Spec (.of κ[X]))
    (hx : Polynomial.X ∈ x.asIdeal) :
    x ∈ Set.range (arithmeticSpecialInfinityPoint p) := by
  let e : κ[X] →+* κ := Polynomial.evalRingHom 0
  have he : Function.Surjective e := fun c ↦ ⟨Polynomial.C c, by simp [e]⟩
  change x ∈ Set.range (PrimeSpectrum.comap e)
  rw [range_comap_of_surjective _ _ he]
  change RingHom.ker e ≤ x.asIdeal
  rw [show RingHom.ker e = Ideal.span ({Polynomial.X} : Set κ[X]) from by
    simpa [e] using Polynomial.ker_evalRingHom (0 : κ)]
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)

private theorem compactFullSpecial_regular_stalk (y : (Z : Scheme)) :
    IsRegularLocalRing ((Z).presheaf.stalk y) := by
  let j₀ := projectiveLine.polynomialChartι κ 0
  let j₁ := projectiveLine.polynomialChartι κ 1
  by_cases h : g y ∈ Set.range j₀
  · obtain ⟨a₀, pb⟩ := finiteChart_isPullback N p hg hl
    have : IsOpenImmersion a₀ := MorphismProperty.of_isPullback pb.flip
      (inferInstance : IsOpenImmersion j₀)
    let X₀ := compactFullSpecialFiniteChart N p hg hl
    obtain ⟨u, hu⟩ := h
    obtain ⟨x, hx, _⟩ := Scheme.exists_preimage_of_isPullback pb y u hu.symm
    let r := pullback.snd a (coeffMap p) ≫ Spec.algebraMap κ κ[X]
    have : Smooth r := fullSpecialFiniteChart_sm N p hg hl
    have : IsRegular X₀ := IsRegular.of_smooth r
    rw [← hx]
    exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion a₀ x).mpr inferInstance
  · have hJ : g y ∈ Set.range j₀ ∪ Set.range j₁ := by
      rw [projectiveLine.range_polynomialChartι_union_range_polynomialChartι κ]
      trivial
    obtain ⟨u, hu⟩ := hJ.resolve_left h
    obtain ⟨a₁, pb⟩ := infinityChart_isPullback N p hg hl
    have : IsOpenImmersion a₁ := MorphismProperty.of_isPullback pb.flip
      (inferInstance : IsOpenImmersion j₁)
    obtain ⟨x, hx, hx'⟩ := Scheme.exists_preimage_of_isPullback pb y u hu.symm
    have hu' : Polynomial.X ∈ u.asIdeal := by
      by_contra ht
      exact h (hu ▸ (projectiveLine.polynomialChartι_mem_range_iff κ 1 u).mpr ht)
    have hreg := arithmeticFullSpecialInfinity_regular_stalk N p hg hl x
      (by rw [hx']; exact mem_range_arithmeticSpecialInfinityPoint p u hu')
    rw [← hx]
    exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion a₁ x).mpr hreg

/-- The arithmetic full-level compactification has smooth special fibre at every good prime. -/
theorem compactFull_special_smooth :
    Smooth (pullback.snd (compactFullStructure N p hg hl) (Spec.algebraMap R κ)) := by
  have : Finite κ := Finite.of_equiv (ZMod p) (residueFieldIso p).symm.toEquiv
  have : PerfectField κ := inferInstance
  have : IsFinite f := compactFull_finite N p hg hl
  have hFg : IsFinite g := inferInstanceAs (IsFinite (pullback.snd f b))
  let t : P ⟶ Spec (.of κ) := P ↘ Spec (.of κ)
  have : Smooth t := inferInstanceAs (Smooth (P ↘ Spec (.of κ)))
  have ht : LocallyOfFiniteType t := inferInstance
  have hg₀ : LocallyOfFiniteType g := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType g).mp hFg).2
  have hs₀ : LocallyOfFiniteType s := MorphismProperty.comp_mem @LocallyOfFiniteType g t hg₀ ht
  have : LocallyOfFinitePresentation s :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType («f» := s)).mpr hs₀
  have hS : Smooth s := by
    apply (s).smoothLocus_eq_top_iff.mp
    apply top_unique
    intro x _
    have := compactFullSpecial_regular_stalk N p hg hl x
    exact (s).mem_smoothLocus_of_isRegularLocalRing_stalk
  have pb := (IsPullback.of_hasPullback f b).paste_vert (projectiveLine.isPullback_baseChangeProjection R κ)
  change IsPullback _ s (compactFullStructure N p hg hl) (Spec.algebraMap R κ) at pb
  let e := pb.isoPullback
  exact (MorphismProperty.cancel_left_of_respectsIso @Smooth e.hom _).mp (by
    rw [pb.isoPullback_hom_snd]; exact hS)

/-- The arithmetic full-level compactification is flat over the good-prime DVR. -/
theorem compactFull_flat : Flat (compactFullStructure N p hg hl) := by
  let j := fullProjectiveJ N p hg hl
  let i := j.toNormalization
  have : IsSchemeTheoreticallyDominant i :=
    inferInstanceAs (IsSchemeTheoreticallyDominant j.toNormalization)
  have : Flat (i ≫ compactFullStructure N p hg hl) := by
    change Flat ((fullProjectiveJ N p hg hl).toNormalization ≫ compactFullStructure N p hg hl)
    rw [compactFull_open_over N p hg hl]
    have : Smooth (goodPrimeFamily N p hg hl).structureMap :=
      (goodPrimeFamily_smooth N p hg hl).smooth
    infer_instance
  exact i.flat_of_isSchemeTheoreticallyDominant_of_flat_comp _

#print axioms compactFull_flat
#print axioms compactFull_special_smooth

end
end Theorem13
