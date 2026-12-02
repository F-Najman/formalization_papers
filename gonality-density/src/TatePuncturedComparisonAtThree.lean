import TateCuspStrictHenselianComparison
import StrictHenselianEtaleTestLift

/-!
# The actual punctured Tate comparison on strictly henselian tests at three
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]
variable (R : Type) [CommRing R] [Algebra (PrimeToLevelRing N) R]

private abbrev E := puncturedTateFamily N R

omit [NeZero N] in
private theorem puncturedTate_test_j_units {A : Type} [CommRing A]
    (a : Spec (.of A) ⟶ (E N R).base) :
    IsUnit ((Scheme.ΓSpecIso (.of A)).hom (a.appTop (E N R).curve.j)) ∧
      IsUnit ((Scheme.ΓSpecIso (.of A)).hom (a.appTop (E N R).curve.j) - 1728) := by
  let W := puncturedTateCurve R
  let j := W.j
  let f : PuncturedTateDisk R →+* A :=
    ((Scheme.ΓSpecIso (.of A)).hom.hom.comp a.appTop.hom).comp
      (Scheme.ΓSpecIso (.of (PuncturedTateDisk R))).inv.hom
  change IsUnit ((Scheme.ΓSpecIso (.of A)).hom (a.appTop W.toEllipticCurveGeom.j)) ∧
    IsUnit ((Scheme.ΓSpecIso (.of A)).hom (a.appTop W.toEllipticCurveGeom.j) - 1728)
  rw [W.j_toEllipticCurveGeom]
  change IsUnit (f j) ∧ IsUnit (f j - 1728)
  exact ⟨(puncturedTateCurve_j_isUnit R).map f,
    by simpa only [map_sub, map_ofNat] using (puncturedTateCurve_j_sub_1728_isUnit R).map f⟩

set_option backward.isDefEq.respectTransparency false in
/-- The punctured Tate sign quotient induces a bijection on every strictly Henselian local test. -/
theorem puncturedTateSignQuotient_comparison_bijective (hN : 4 ≤ N)
    {A : Type} [CommRing A] [IsStrictlyHenselianLocalRing A] :
    Function.Bijective (fun s : Spec (.of A) ⟶ naiveLevelSignQuotient N (E N R) ↦
      s ≫ naiveLevelSignQuotientToModularPullback N (E N R) hN) := by
  let T := E N R
  let p := naiveLevelSignProjection N T
  let q := naiveLevelSignQuotientToModularPullback N T hN
  let f := naiveLevelCoverToModularPullback N T hN
  have hpq : p ≫ q = f := naiveLevelSignProjection_comp_toModularPullback N T hN
  have : Etale p := (naiveLevelSignProjection_finite_etale N T hN).2
  have : Surjective p := naiveLevelSignProjection_surjective N T
  constructor
  · intro x y hxy
    change x ≫ q = y ≫ q at hxy
    obtain ⟨a, ha⟩ := strictlyHenselian_etale_surjective_lift p x
    obtain ⟨b, hb⟩ := strictlyHenselian_etale_surjective_lift p y
    have hab : a ≫ f = b ≫ f := by
      rw [← hpq, ← Category.assoc, ← Category.assoc, ha, hb, hxy]
    let c := a ≫ (naiveLevelCover N T).hom
    obtain ⟨hu, hv⟩ := puncturedTate_test_j_units N R c
    rcases modularPullback_markings_eq_or_sign_of_nonexceptional_j N T hN a b hu hv hab with h | h
    · exact ha.symm.trans (h ▸ hb)
    · have hsign := naiveLevelSign_comp_naiveLevelSignProjection N T
      rw [← ha, ← hb, h, Category.assoc]
      exact (congrArg (a ≫ ·) hsign).symm
  · intro x
    let c := x ≫ pullback.snd _ _
    obtain ⟨hu, hv⟩ := puncturedTate_test_j_units N R c
    obtain ⟨a, ha⟩ := modularPullback_strictHenselian_lifts_to_marking_of_nonexceptional_j N T hN
      x hu hv
    refine ⟨a ≫ p, ?_⟩
    change (a ≫ p) ≫ q = x
    rw [Category.assoc, hpq, ha]

/-- If 2 is invertible in the coefficient ring, the canonical comparison is bijective on
maps from every strictly henselian local test. -/
theorem puncturedTateSignQuotient_comparison_bijective_of_two_isUnit (hN : 4 ≤ N)
    (_h2 : IsUnit (2 : R)) {A : Type} [CommRing A] [IsStrictlyHenselianLocalRing A] :
    Function.Bijective (fun s : Spec (.of A) ⟶ naiveLevelSignQuotient N (E N R) ↦
      s ≫ naiveLevelSignQuotientToModularPullback N (E N R) hN) := by
  exact puncturedTateSignQuotient_comparison_bijective N R hN

/-- On strictly henselian local tests at three, the canonical comparison induces a bijection.
The test rings may have nilpotents or mixed characteristic. -/
theorem puncturedTateSignQuotient_comparison_bijective_at_three (hN : 4 ≤ N)
    {A : Type} [CommRing A] [IsStrictlyHenselianLocalRing A]
    (_h3 : IsLocalRing.residue A (3 : A) = 0) :
    Function.Bijective (fun s : Spec (.of A) ⟶ naiveLevelSignQuotient N (E N R) ↦
      s ≫ naiveLevelSignQuotientToModularPullback N (E N R) hN) := by
  exact puncturedTateSignQuotient_comparison_bijective N R hN

#print axioms puncturedTateSignQuotient_comparison_bijective
#print axioms puncturedTateSignQuotient_comparison_bijective_of_two_isUnit
#print axioms puncturedTateSignQuotient_comparison_bijective_at_three

end
end NajmanSupersingular.YOneModel
