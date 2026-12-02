import SectionFiveLiftComparison
import SectionFiveDyadicTower
import SectionFiveGenericDegree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Surjective
import Mathlib.Data.Nat.Factorization.Induction

/-! # The degree of the forgetful map on all rational Γ₁ levels at least four -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry WeierstrassCurve
open GonalityTwoPowerOrbit GonalitySectionFive SporadicIsogenyDescent SectionFiveForgetfulOpen

namespace SectionFive
noncomputable section

/-- Number of primitive vectors modulo n, equivalently the second Jordan totient. -/
def primitiveCount (n : ℕ) := Nat.card (ElementsOfOrder (ZMod n × ZMod n) n)

theorem primitiveCount_pos {n : ℕ} (hn : 0 < n) : 0 < primitiveCount n := by
  let : NeZero n := ⟨hn.ne'⟩
  apply Nat.card_pos_iff.mpr
  refine ⟨⟨⟨(1,0),?_⟩⟩,inferInstanceAs (Finite {x : ZMod n × ZMod n // addOrderOf x = n})⟩
  simp [Prod.addOrderOf, ZMod.addOrderOf_one]

private abbrev Lifts {G : Type*} [AddCommGroup G] (a d : ℕ) (P : G) :=
  {Q : G // addOrderOf Q = a*d ∧ d • Q = P}

private def liftsMulEquiv {G : Type*} [AddCommGroup G] (a b c : ℕ) (hc : 0 < c) (P : G) :
    Lifts a (b*c) P ≃ Σ R : Lifts a b P, Lifts (a*b) c R.val where
  toFun Q := by
    have hQ : addOrderOf Q.val = (a*b)*c := Q.property.1.trans (Nat.mul_assoc ..).symm
    have hR : addOrderOf (c • Q.val) = a*b := by
      rw [addOrderOf_nsmul_of_dvd hc.ne' (hQ ▸ dvd_mul_left c (a*b)), hQ, Nat.mul_div_cancel _ hc]
    exact ⟨⟨c • Q.val,hR,by rw [← mul_smul, Q.property.2]⟩, ⟨Q.val,hQ,rfl⟩⟩
  invFun x := ⟨x.2.val, x.2.property.1.trans (Nat.mul_assoc ..),
    by rw [mul_smul, x.2.property.2, x.1.property.2]⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨R,hR⟩,⟨Q,hQ,h⟩⟩
    change c • Q = R at h
    subst R
    rfl

private theorem liftCount_mul {G : Type*} [AddCommGroup G] (a b c : ℕ) (hc : 0 < c)
    (P : G) {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (H : Nat.card (Lifts a b P) = s) (H' : ∀ R : Lifts a b P, Nat.card (Lifts (a*b) c R.val) = t) :
    Nat.card (Lifts a (b*c) P) = s*t := by
  classical
  have : Finite (Lifts a b P) := Nat.finite_of_card_ne_zero (H ▸ hs.ne')
  let := Fintype.ofFinite (Lifts a b P)
  have (R : Lifts a b P) : Finite (Lifts (a*b) c R.val) := Nat.finite_of_card_ne_zero (H' R ▸ ht.ne')
  rw [Nat.card_congr (liftsMulEquiv a b c hc P), Nat.card_sigma]
  simp [H', ← H, Nat.card_eq_fintype_card]

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]

/-- At a prime already dividing the lower level, every division point has the required order. -/
private theorem repeatedPrimeLiftCount (W : WeierstrassCurve K) [W.IsElliptic] {a p : ℕ}
    (hp : p.Prime) (hpa : p ∣ a) (P : W.toAffine.Point) (hP : addOrderOf P = a) :
    Nat.card (Lifts a p P) = p^2 := by
  obtain ⟨S,hS⟩ := W.toAffine.nsmul_surjective (n := p) (Nat.cast_ne_zero.mpr hp.ne_zero) P
  have ho {Q : W.toAffine.Point} (h : p • Q = P) : addOrderOf Q = a*p := by
    have ht : addOrderOf (p • Q) = a := h ▸ hP
    have hoQ : addOrderOf (p • Q) ∣ addOrderOf Q := by
      apply addOrderOf_dvd_of_nsmul_eq_zero
      rw [smul_comm, addOrderOf_nsmul_eq_zero, smul_zero]
    have hd : p ∣ addOrderOf Q := hpa.trans (ht ▸ hoQ)
    rw [addOrderOf_nsmul_of_dvd hp.ne_zero hd] at ht
    rw [← ht, Nat.div_mul_cancel hd]
  let e : Lifts a p P ≃ AddSubgroup.torsionBy W.toAffine.Point (p : ℤ) :=
    { toFun := fun Q ↦ ⟨Q.val-S, by change (p : ℤ) • (Q.val-S) = 0; simp [natCast_zsmul, smul_sub,Q.property.2,hS]⟩
      invFun := fun T ↦ by
        have hT : p • (T.val+S) = P := by
          have ht : (p : ℤ) • T.val = 0 := T.property
          simpa only [smul_add, ← natCast_zsmul, ht, zero_add] using
            (show (p : ℤ) • T.val + (p : ℤ) • S = P by simpa [ht] using hS)
        exact ⟨T.val+S, ho hT,hT⟩
      left_inv := fun _ ↦ Subtype.ext (sub_add_cancel ..)
      right_inv := fun _ ↦ Subtype.ext (add_sub_cancel_right ..) }
  rw [Nat.card_congr e]
  obtain ⟨e'⟩ : Nonempty (AddSubgroup.torsionBy W.toAffine.Point (p : ℤ) ≃+
      ZMod p × ZMod p) := by
    convert W.torsion_addEquiv_prod p (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [Nat.card_congr e'.toEquiv, Nat.card_prod, Nat.card_zmod, pow_two]

/-- For fixed levels, the lift count is positive and uniform in the elliptic curve and marking. -/
private theorem uniformLiftCount (d : ℕ) : ∀ a : ℕ, 0 < a → 0 < d → ∃ t > 0,
    ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
      (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point), addOrderOf P = a →
        Nat.card (Lifts a d P) = t := by
  induction d using Nat.recOnMul with
  | zero => omega
  | one =>
    intro a ha _
    refine ⟨primitiveCount 1, primitiveCount_pos (by decide), ?_⟩
    intro K _ _ _ _ W _ P hP
    exact natCard_coprimeMarkingLifts W ha (Nat.coprime_one_right _) (by norm_num) hP
  | prime p hp =>
    intro a ha _
    by_cases h : p ∣ a
    · exact ⟨p^2, pow_pos hp.pos _, fun K _ _ _ _ W _ P hP ↦ repeatedPrimeLiftCount W hp h P hP⟩
    · refine ⟨primitiveCount p, primitiveCount_pos hp.pos, ?_⟩
      intro K _ _ _ _ W _ P hP
      exact natCard_coprimeMarkingLifts W ha ((hp.coprime_iff_not_dvd.mpr h).symm)
        (Nat.cast_ne_zero.mpr hp.ne_zero) hP
  | mul b c ih ih' =>
    intro a ha hd
    have hb := Nat.pos_of_mul_pos_right hd
    have hc := Nat.pos_of_mul_pos_left hd
    obtain ⟨s,hs,H⟩ := ih a ha hb
    obtain ⟨t,ht,H'⟩ := ih' (a*b) (Nat.mul_pos ha hb) hc
    exact ⟨s*t, Nat.mul_pos hs ht, fun K _ _ _ _ W _ P hP ↦
      liftCount_mul a b c hc P hs ht (H K W P hP) (fun R ↦ H' K W R.val R.property.1)⟩

/-- The arithmetic degree of the forgetful map multiplies the number of primitive vectors at
the lower level to the number at the upper level. This includes shared prime factors. -/
theorem forgetLevel_degree_mul_primitiveCount {a d : ℕ} (ha : 4 ≤ a) (hd : 0 < d) :
    Module.finrank (forgetLevel a d ha hd).functionFieldMap.hom.fieldRange
      (curve (a*d) (by nlinarith)).functionField * primitiveCount a = primitiveCount (a*d) := by
  classical
  have ha' : 0 < a := by omega
  have had : 4 ≤ a*d := by nlinarith
  have : NeZero a := ⟨ha'.ne'⟩
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero (a*d) := ⟨Nat.mul_ne_zero ha'.ne' hd.ne'⟩
  let := rationalOpenIntegral a ha
  let := rationalOpenIntegral (a*d) had
  obtain ⟨t,ht,H⟩ := uniformLiftCount d a ha' hd
  let y := genericPoint (curve a ha)
  have hr : (forgetLevel a d ha hd).finrank y = t := by
    apply SectionFiveGenericDegree.finrank_eq_of_geometricFiberCard
      (inclusion (a*d) had) (inclusion a ha) _ (forgetful a d ha hd) (inclusion_forgetLevel ha hd)
    intro K _ _ _ z
    exact natCard_rationalForgetfulFiber_of_markingCount ha hd had (H K) z
  rw [← (forgetLevel a d ha hd).finrank_eq_finrank_fieldRange_functionFieldMap y, hr, Nat.mul_comm]
  let K := AlgebraicClosure ℚ
  let W := WeierstrassCurve.ofJ (0 : K)
  let P : W.toAffine.Point := 0
  have hP : addOrderOf P = 1 := addOrderOf_zero
  have hcount (n : ℕ) (hn : 0 < n) : Nat.card (Lifts 1 n P) = primitiveCount n :=
    natCard_coprimeMarkingLifts W (by decide : 0 < 1) (by simp : Nat.Coprime 1 n) (Nat.cast_ne_zero.mpr hn.ne') hP
  rw [← hcount (a*d) (Nat.mul_pos ha' hd)]
  symm
  apply liftCount_mul 1 a d hd P (primitiveCount_pos ha') ht (hcount a ha')
  rintro ⟨R, hR, _⟩
  change Nat.card (Lifts (1*a) d R) = t
  rw [one_mul]
  exact H K W R (by simpa only [one_mul] using hR)

theorem primitiveCount_eq_jordanTotient {n : ℕ} (hn : 0 < n) :
    (primitiveCount n : ℤ) = ArithmeticFunction.jordanTotient 2 n :=
  NajmanSupersingular.card_exactOrder_eq_jordanTotient hn.ne'

theorem primitiveCount_37 : primitiveCount 37 = 1368 := by
  have H := primitiveCount_eq_jordanTotient (n := 37) (by decide)
  rw [ArithmeticFunction.jordanTotient_apply_prime 2 (by decide : Nat.Prime 37)] at H
  exact_mod_cast (H.trans (by norm_num : (37 : ℤ)^2 - 1 = 1368))

/-- The Section 5 criterion on the actual forgetful map. Here `primitiveCount n`
is twice the paper's index, so the threshold denominator is 24(ℓ+1)². -/
theorem proposition51_of_density {a d : ℕ} (ha : 4 ≤ a) (hd : 0 < d) (ell : ℕ)
    (density : SporadicLifts.DensityBound (curve (a*d) (by nlinarith) ↘ Spec (.of ℚ))
      ((ell-1)*primitiveCount (a*d)) (24*(ell+1)^2))
    (y : curve (a*d) (by nlinarith))
    (hc : IsClosed ({forgetLevel a d ha hd y} : Set (curve a ha)))
    (hx : (24*(ell+1)^2)*(curve a ha ↘ Spec (.of ℚ)).residueDegree (forgetLevel a d ha hd y) <
      (ell-1)*primitiveCount a) :
    SporadicLifts.IsSporadic (curve (a*d) (by nlinarith) ↘ Spec (.of ℚ)) y := by
  let f := forgetLevel a d ha hd
  let r := Module.finrank f.functionFieldMap.hom.fieldRange (curve (a*d) (by nlinarith)).functionField
  have hR : r*primitiveCount a = primitiveCount (a*d) := forgetLevel_degree_mul_primitiveCount ha hd
  have hP := primitiveCount_pos (Nat.mul_pos (by omega : 0 < a) hd)
  have hr : 0 < r := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hR; omega
  have h := SporadicLifts.lift_degree_le (curve a ha ↘ Spec (.of ℚ)) f y
  rw [show f ≫ _ = _ from forgetLevel_over ha hd] at h
  apply SporadicLifts.isSporadic_of_densityBound _ density (closed_of_forgetLevel_closed ha hd y hc)
  let c := 24*(ell+1)^2
  calc
    _ ≤ c*(r*(curve a ha ↘ Spec (.of ℚ)).residueDegree (f y)) := Nat.mul_le_mul_left c h
    _ = r*(c*(curve a ha ↘ Spec (.of ℚ)).residueDegree (f y)) := by ac_rfl
    _ < r*((ell-1)*primitiveCount a) := Nat.mul_lt_mul_of_pos_left hx hr
    _ = (ell-1)*(r*primitiveCount a) := by ac_rfl
    _ = _ := by rw [hR]

private theorem level37_large : 4 ≤ 37 := by decide

/-- At each admissible multiple of 37, apply the density bounds of Theorem 1.3(a)
at an available prime among 2, 3 and 5 to every lift of every degree-six point. -/
theorem theorem14_of_density {d : ℕ} (hd : 0 < d) (hN : ¬30 ∣ 37*d)
    (density : ∀ ell ∈ ({2,3,5} : Finset ℕ), ¬ell ∣ 37*d →
      SporadicLifts.DensityBound (curve (37*d) (by nlinarith) ↘ Spec (.of ℚ))
        ((ell-1)*primitiveCount (37*d)) (24*(ell+1)^2))
    (y : curve (37*d) (by nlinarith only [hd]))
    (hc : IsClosed ({forgetLevel 37 d level37_large hd y} : Set (curve 37 level37_large)))
    (hx : (curve 37 level37_large ↘ Spec (.of ℚ)).residueDegree (forgetLevel 37 d level37_large hd y) = 6) :
    SporadicLifts.IsSporadic (curve (37*d) (by nlinarith) ↘ Spec (.of ℚ)) y := by
  obtain ⟨ell,hmem,hn⟩ := SporadicLifts.exists_auxiliary_prime (37*d) hN
  apply proposition51_of_density (by decide : 4 ≤ 37) hd ell (density ell hmem hn) y hc
  rw [hx, primitiveCount_37]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl <;> decide

end
end SectionFive

#print axioms SectionFive.forgetLevel_degree_mul_primitiveCount
#print axioms SectionFive.theorem14_of_density

