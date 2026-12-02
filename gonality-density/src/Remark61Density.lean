import Theorem13a
import Theorem15

/-! # The common density bound on the prime-power isogeny tower of Remark 6.1 -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CongruenceSubgroup TheoremTwelve
open SporadicLifts SporadicIsogenyDescent RationalYOneCompactification SectionFive
open ArithmeticFunction

namespace Remark61

noncomputable section

/-- The good-prime lower bound for the minimum density degree. -/
def threshold (ℓ N : ℕ) : ℚ :=
  ((ℓ : ℚ)-1) * Theorem12.modularIndex (Gamma1 N) / (12*((ℓ : ℚ)+1)^2)

/-- Raising the level at a prime already dividing it multiplies the index by p². -/
theorem index_mul_prime {N p : ℕ} (hN : 5 ≤ N) (hp : p.Prime) (hd : p ∣ N) :
    (Theorem12.modularIndex (Gamma1 (p*N)) : ℚ) = (p : ℚ)^2 * Theorem12.modularIndex (Gamma1 N) := by
  have hn : N ≠ 0 := by omega
  have hpN := Nat.mul_ne_zero hp.ne_zero hn
  have h4 : 4 ≤ p*N := by have := hp.two_le; nlinarith
  rw [← gammaOneJordanIndex_eq_modularIndex _ h4, ← gammaOneJordanIndex_eq_modularIndex _ (by omega),
    gammaOneJordanIndex, gammaOneJordanIndex, jordanTotient_eq_prod 2 hpN, jordanTotient_eq_prod 2 hn,
    Nat.primeFactors_mul hp.ne_zero hn, hp.primeFactors,
    Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩))]
  push_cast
  ring

theorem tower_threshold {N p : ℕ} (hN : 5 ≤ N) (hp : p.Prime) (hd : p ∣ N) (ℓ k : ℕ) :
    threshold ℓ (p^k*N) = ((p : ℚ)^2)^k * threshold ℓ N := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < p^k := pow_pos hp.pos _
    have h5 : 5 ≤ p^k*N := by nlinarith
    rw [pow_succ', Nat.mul_assoc]
    have hidx := index_mul_prime h5 hp (hd.trans (dvd_mul_left N (p^k)))
    unfold threshold at ih ⊢
    rw [hidx, pow_succ']
    linear_combination (p : ℚ)^2 * ih

private theorem residueDegree_base (K : Type) [Field K] [Algebra ℚ K] (x : Spec (.of K)) :
    (Spec.algebraMap ℚ K).residueDegree x = Module.finrank ℚ K := by
  let S := Spec (.of K)
  let g := Spec.algebraMap ℚ K
  let : Algebra ℚ (S.residueField x) := Algebra.compHom (S.residueField x)
    ((S.Γevaluation x).hom.comp ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ g.appTop).hom)
  let e := (Scheme.Spec.residueFieldIsoOfField x).commRingCatIsoToRingEquiv
  rw [g.residueDegree_eq_finrank x]
  exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl ℚ) e (Subsingleton.elim _ _)

/-- A sporadic point on the proper rational curve with the specified geometric j-value.
The optional parity conclusion concerns its actual residue degree. -/
def SporadicJ (Ω : Type) [Field Ω] (N : ℕ) (hN : 4 ≤ N) (j : Ω) (oddDegree : Prop) (bound : ℕ) : Prop :=
  ∃ (y : rationalYOne N) (t : Spec (.of Ω) ⟶ rationalYOne N),
    t (IsLocalRing.closedPoint Ω) = y ∧ rationalYOneJValue t = j ∧
    IsSporadic (curve N hN ↘ Spec (.of ℚ)) (inclusion N hN y) ∧
    (curve N hN ↘ Spec (.of ℚ)).residueDegree (inclusion N hN y) ≤ bound ∧
    (oddDegree → Odd ((curve N hN ↘ Spec (.of ℚ)).residueDegree (inclusion N hN y)))

set_option backward.isDefEq.respectTransparency false in
/-- A model carrying a marked point below the density threshold gives a sporadic
geometric j-value, with odd residue degree whenever its field degree is odd. -/
theorem sporadicJ_of_mark {Ω K : Type} [Field Ω] [Field K] [NumberField K] [Algebra K Ω]
    {N ℓ : ℕ} (hN : 5 ≤ N) (hℓ : ℓ.Prime) (good : ¬ ℓ ∣ N)
    (small : (Module.finrank ℚ K : ℚ) < threshold ℓ N)
    (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point) [DecidableEq K]
    (hP : addOrderOf P = N) :
    SporadicJ Ω N (by omega) ((W.map (algebraMap K Ω)).j) (Odd (Module.finrank ℚ K)) (Module.finrank ℚ K) := by
  classical
  have h4 : 4 ≤ N := by omega
  let := rationalOpenIntegral N h4
  let : Fact ℓ.Prime := ⟨hℓ⟩
  let i := inclusion N h4
  let c := curve N h4 ↘ Spec (.of ℚ)
  let := LocallyOfFiniteType.jacobsonSpace c
  obtain ⟨f,g,hf,hg,hz,_,hc,hdeg⟩ := exists_rationalYOne_of_exactOrder W P h4 hP
  let a := IsLocalRing.closedPoint K
  let y := f a
  let t := Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ f
  have htop : t (IsLocalRing.closedPoint Ω) = y := congrArg f (Subsingleton.elim _ a)
  have he : c.residueDegree (i y) = (rationalStructureMap N).residueDegree y := by
    rw [← SporadicCompactification.residueDegree_comp_openImmersion c i, openToNormalizedCurve_comp]
  have dvdDeg : c.residueDegree (i y) ∣ Module.finrank ℚ K := by
    have H := Scheme.Hom.residueDegree_comp f (rationalStructureMap N) a
    rw [hf, residueDegree_base] at H
    exact he ▸ ⟨_, H⟩
  refine ⟨y, t, htop, rationalYOneJValue_eq_of_classifying_after_baseChange _ W f g hg hz,
    ⟨(SporadicCompactification.isClosed_singleton_openImmersion_iff i y).mpr hc, ?_⟩,
    Nat.le_of_dvd Module.finrank_pos dvdDeg, fun ho ↦ ?_⟩
  · have H (d : ℕ) (hd : d ≤ c.residueDegree (i y)) : (pointsOfDegree c d).Finite := by
      by_contra hinf
      have hb := Theorem13.theorem13a N ℓ hN good d hinf
      have hle : d ≤ Module.finrank ℚ K := hd.trans (Nat.le_of_dvd Module.finrank_pos dvdDeg)
      unfold threshold at small
      rw [div_mul_eq_mul_div] at hb
      exact small.not_ge (hb.trans (by exact_mod_cast hle))
    have fin := (Finset.range (c.residueDegree (i y)+1)).finite_toSet.biUnion
      (fun d hd ↦ H d (Nat.le_of_lt_succ (Finset.mem_range.mp hd)))
    exact fin.subset fun z hz' ↦ Set.mem_iUnion₂.mpr
      ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hz'.2), hz'.1, rfl⟩
  · exact Odd.of_dvd_nat ho dvdDeg

#print axioms tower_threshold
#print axioms sporadicJ_of_mark

end
end Remark61
