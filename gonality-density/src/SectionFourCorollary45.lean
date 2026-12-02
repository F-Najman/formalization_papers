import Theorem13a
import Mathlib.Algebra.Algebra.Hom.Rat

/-! # The uniform prime torsion bound for infinitely many distinct j-invariants -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SectionFive SporadicLifts SporadicIsogenyDescent RationalYOneCompactification

attribute [local instance] Classical.decEq

namespace SectionFour

/-- Geometric j-values of elliptic curves with a rational point of exact order p
over degree-d number fields embedded in a common characteristic-zero field. -/
def torsionJValues (Ω : Type) [Field Ω] [CharZero Ω] (d p : ℕ) : Set Ω :=
  {j | ∃ K : IntermediateField ℚ Ω, Module.finrank ℚ K = d ∧
    ∃ (E : WeierstrassCurve K) (_ : E.IsElliptic) (P : E.toAffine.Point),
      addOrderOf P = p ∧ (E.j : Ω) = j}

private noncomputable def geometricJValuesAt {p : ℕ} (Ω : Type) [Field Ω] (x : rationalYOne p) : Set Ω :=
  Set.range fun φ : (rationalYOne p).residueField x →+* Ω ↦ φ (rationalYOneJAt x)

private theorem finite_geometricJValuesAt {p : ℕ} (hp : 4 ≤ p) (Ω : Type) [Field Ω] [CharZero Ω]
    (x : rationalYOne p) (hx : IsClosed ({x} : Set _)) : (geometricJValuesAt Ω x).Finite := by
  let f := rationalStructureMap p
  let : Algebra ℚ ((rationalYOne p).residueField x) :=
    Algebra.compHom _ (((rationalYOne p).Γevaluation x).hom.comp
      ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ f.appTop).hom)
  let := smoothDimension_rationalYOne p hp
  have hn := (rationalStructureMap p).residueDegree_ne_zero_of_isClosed hx
  change f.residueDegree x ≠ 0 at hn
  rw [f.residueDegree_eq_finrank x] at hn
  let : FiniteDimensional ℚ ((rationalYOne p).residueField x) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hn)
  let : Finite ((rationalYOne p).residueField x →+* Ω) :=
    Finite.of_equiv _ (RingHom.equivRatAlgHom ((rationalYOne p).residueField x) Ω).symm
  exact Set.finite_range _

/-- Theorem 1.3(a) at 3 bounds the closed points of all degrees up to d at once. -/
private theorem finite_open_points {d p : ℕ} (hp : p.Prime) (h4 : 4 ≤ p)
    (hlt : 192*d < p^2 - 1) :
    Set.Finite {x : rationalYOne p | IsClosed ({x} : Set _) ∧
      (rationalStructureMap p).residueDegree x ≤ d} := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let := rationalOpenIntegral p h4
  have hg : ¬ 3 ∣ p := fun h ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  have hc := Theorem13.densityBound_all_primes p 3 h4 hg
  let := LocallyOfFiniteType.jacobsonSpace (curve p h4 ↘ Spec (.of ℚ))
  have ho := (SporadicCompactification.densityBound_openImmersion_iff
    (curve p h4 ↘ Spec (.of ℚ)) (inclusion p h4)
    (normalizedCurve_finite_boundary p h4) _ _).mpr hc
  change DensityBound (openToNormalizedCurve p h4 ≫ _) _ _ at ho
  rw [openToNormalizedCurve_comp] at ho
  have H := primitiveCount_eq_jordanTotient hp.pos
  rw [ArithmeticFunction.jordanTotient_apply_prime 2 hp] at H
  have hsq : 1 ≤ p^2 := Nat.one_le_pow _ _ hp.pos
  have hJ : primitiveCount p = p^2 - 1 := by
    exact_mod_cast (show (primitiveCount p : ℤ) = ↑(p^2 - 1 : ℕ) by
      rw [Nat.cast_sub hsq, Nat.cast_pow, Nat.cast_one]; exact H)
  have he (n : ℕ) (hn : n ≤ d) : (pointsOfDegree (rationalStructureMap p) n).Finite := by
    apply ho n
    rw [hJ]
    norm_num
    omega
  have hfin := (Finset.range (d+1)).finite_toSet.biUnion
    (fun n hn ↦ he n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
  exact hfin.subset fun x hx ↦ Set.mem_iUnion₂.mpr
    ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hx.2), hx.1, rfl⟩

/-- Corollary 4.5. Infinitely many distinct geometric j-invariants over degree-d
number fields carrying p-torsion force p² − 1 ≤ 192d. -/
theorem corollary45 (Ω : Type) [Field Ω] [CharZero Ω] {d p : ℕ} (hd : 0 < d)
    (hp : p.Prime) (hinf : (torsionJValues Ω d p).Infinite) : p^2 - 1 ≤ 192*d := by
  classical
  by_contra! hlt
  have h4 : 4 ≤ p := by
    by_contra! h
    interval_cases p <;> norm_num at hlt <;> omega
  let s := {x : rationalYOne p | IsClosed ({x} : Set _) ∧ (rationalStructureMap p).residueDegree x ≤ d}
  have hs : s.Finite := finite_open_points hp h4 hlt
  have hJ := hs.biUnion (fun x hx ↦ finite_geometricJValuesAt h4 Ω x hx.1)
  apply hinf (hJ.subset ?_)
  rintro j ⟨K, hK, E, hE, P, hP, rfl⟩
  let : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (hK ▸ hd)
  obtain ⟨f, g, _, hg, hzero, _, hc, hdeg⟩ := exists_rationalYOne_of_exactOrder E P h4 hP
  let z := IsLocalRing.closedPoint K
  refine Set.mem_iUnion₂.mpr ⟨f z, ⟨hc, hdeg.trans_eq hK⟩, ?_⟩
  let φ := (f.residueFieldMap z ≫ (Scheme.Spec.residueFieldIsoOfField z).hom).hom
  refine ⟨K.subtype.comp φ, ?_⟩
  exact congrArg (fun a : K ↦ (a : Ω)) ((rationalYOneJValue_eq_residueField f z).trans
    (rationalYOneJValue_eq_of_classifying E f g hg hzero))

#print axioms corollary45

end SectionFour
