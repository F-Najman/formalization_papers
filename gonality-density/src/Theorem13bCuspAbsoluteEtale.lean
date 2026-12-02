import Theorem13bCuspAbsoluteComparison
import TatePuncturedAllCharacteristics

/-! The actual arithmetic full-level j-cover is finite étale over the punctured Tate disk. -/

open AlgebraicGeometry CategoryTheory Limits Polynomial
open TauCeti TauCeti.AlgebraicGeometry TheoremTwelve.ArithmeticFull SectionFive.GoodPrime
open NajmanSupersingular.YOneModel
open scoped PowerSeries

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (hg : ¬ p ∣ N) (hl : 4 ≤ N)
variable (C : Type) [CommRing C] [Algebra (DVR p) C] [Algebra (PrimeToLevelRing N) C]

local notation "R" => DVR p
local notation "B" => PrimeToLevelRing N
local notation "D" => PuncturedTateDisk C
local notation "J" => arithmeticTateAffineJ p C
local notation "W" => puncturedTateCurve C
local notation "E" => puncturedTateFamily N C

private abbrev affineProjection :
    Spec (.of R[X]) ⟶ Spec (.of B[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (coefficientMap p N hg)))

theorem arithmeticTateAffineJ_projective
    (ht : algebraMap (PrimeToLevelRing N) C = (algebraMap (DVR p) C).comp (coefficientMap p N hg)) :
    J ≫ affineProjection N p hg ≫ projectiveLine.polynomialChartι B 0 = ellipticFamilyJMap N E := by
  let c : B →+* D := (algebraMap C⟦X⟧ D).comp
    (PowerSeries.C.comp (algebraMap B C))
  let a : Spec (.of D) ⟶ (E).base := 𝟙 _
  have hf : a ≫ (E).structureMap = Spec.map (CommRingCat.ofHom c) := Category.id_comp _
  have hj : (Scheme.ΓSpecIso (.of D)).hom (a.appTop (E).curve.j) = (W).j := by
    change (Scheme.ΓSpecIso (.of D)).hom
      (Scheme.Hom.appTop (𝟙 (Spec (.of D))) (W).toEllipticCurveGeom.j) = (W).j
    rw [Scheme.Hom.id_appTop, CommRingCat.id_apply, (W).j_toEllipticCurveGeom]
    simp
  have he := ellipticFamilyJMap_comp_Spec N E a
  rw [hf, Spec.preimage_map, hj] at he
  change (𝟙 _) ≫ ellipticFamilyJMap N E = _ at he
  rw [Category.id_comp] at he
  rw [he, projectiveLine.polynomialPoint_def, ← Category.assoc, arithmeticTateAffineJ, affineProjection,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · ext x
    change ((Polynomial.eval₂RingHom
      (((algebraMap C⟦X⟧ D).comp PowerSeries.C).comp (algebraMap R C)) (W).j).comp
      (Polynomial.mapRingHom (coefficientMap p N hg))) (Polynomial.C x) =
        Polynomial.eval₂RingHom c (W).j (Polynomial.C x)
    simp [c, ht]
  · simp

include hl in
private theorem arithmeticTateYOne_etale
    (ht : algebraMap (PrimeToLevelRing N) C = (algebraMap (DVR p) C).comp (coefficientMap p N hg)) :
    Etale (pullback.snd (goodPrimeYOneAffineJ N p hg) J) := by
  let y := goodPrimeYOneAffineJ N p hg
  let y₀ := primeToLevelModularAffineJMap N
  let i := projectiveLine.polynomialChartι B 0
  have hy : IsPullback (levelProjection N (baseMap p N hg)) y y₀ (affineProjection N p hg) :=
    isPullback_goodPrimeYOneAffineJ N p hg
  have h := (IsPullback.of_hasPullback y J).paste_horiz hy
  have hi : IsPullback (J ≫ affineProjection N p hg) (𝟙 (Spec (.of D))) i
      ((J ≫ affineProjection N p hg) ≫ i) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  have h' := h.paste_vert hi
  change IsPullback _ _ (primeToLevelModularAffineJMap N ≫ projectiveLine.polynomialChartι B 0)
    ((J ≫ affineProjection N p hg) ≫ projectiveLine.polynomialChartι B 0) at h'
  rw [Category.comp_id, primeToLevelModularAffineJMap_comp, Category.assoc,
      arithmeticTateAffineJ_projective N p hg C ht] at h'
  have : Etale (pullback.snd (primeToLevelModularJMap N) (ellipticFamilyJMap N E)) :=
    (puncturedTateModularPullback_finite_etale_of_signComparison
      N C hl (hasPuncturedSignComparison N)).2
  rw [← h'.isoPullback_hom_snd]
  infer_instance

/-- The arithmetic full-level j-cover pulled back to the punctured Tate disk is finite étale. -/
theorem arithmeticFullTatePullback_finite_etale
    (ht : algebraMap (PrimeToLevelRing N) C = (algebraMap (DVR p) C).comp (coefficientMap p N hg)) :
    IsFinite (pullback.snd (goodPrimeAffineJ N p hg hl) J) ∧
      Etale (pullback.snd (goodPrimeAffineJ N p hg hl) J) := by
  let y := goodPrimeYOneAffineJ N p hg
  let f := forgetFirst N (goodPrimeLevel N p hg) hl
  let g := goodPrimeAffineJ N p hg hl
  let q := pullback.lift (pullback.fst g J ≫ f) (pullback.snd g J) (by
    rw [Category.assoc]
    exact pullback.condition)
  have hbot := IsPullback.of_hasPullback y J
  have hqs : q ≫ pullback.snd y J = pullback.snd g J := pullback.lift_snd _ _ _
  have htop : IsPullback (pullback.fst g J) q f (pullback.fst y J) := by
    have hall : IsPullback (pullback.fst g J) (q ≫ pullback.snd y J) (f ≫ y) J := by
      rw [hqs]
      exact IsPullback.of_hasPullback g J
    exact hall.of_bot (pullback.lift_fst _ _ _).symm hbot
  have : Etale q := MorphismProperty.of_isPullback htop
    (finiteEtale_forgetFirst N (goodPrimeLevel N p hg) hl).2
  have : Etale (pullback.snd y J) := arithmeticTateYOne_etale N p hg hl C ht
  refine ⟨inferInstance, ?_⟩
  rw [← hqs]
  infer_instance

#print axioms arithmeticFullTatePullback_finite_etale

end
end Theorem13
