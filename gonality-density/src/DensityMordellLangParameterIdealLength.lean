import DensityMordellLangHilbertSamuel
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.Data.Nat.Choose.Sum

/-! # Polynomial bounds for lengths of powers of a parameter ideal -/

namespace GonalityDensity

open scoped DirectSum
open MvPolynomial

private theorem length_gradedPiece_le_multichoose
    {R σ : Type*} [CommRing R] [Fintype σ] (J : Ideal R) (a : σ → R)
    (ha : ∀ i, a i ∈ J) (hgen : J ≤ Ideal.span (Set.range a)) (n : ℕ) :
    Module.length R (J.GradedPiece n) ≤
      ((Fintype.card σ).multichoose n : ℕ∞) * Module.length R (R ⧸ J) := by
  classical
  let S := R ⧸ J
  let H := MvPolynomial.homogeneousSubmodule σ S n
  let A := Ideal.AssociatedGraded.mvPolynomialHom J ha
  let e : H →ₗ[R] J.GradedPiece n :=
    (DirectSum.component R ℕ J.GradedPiece n).comp
      ((A.toLinearMap.restrictScalars R).comp (H.subtype.restrictScalars R))
  have he : Function.Surjective e := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨F, hF, hFy⟩ :=
      (Ideal.mem_span_pow_iff_exists_isHomogeneous a (y : R)).mp (Ideal.pow_right_mono hgen n y.2)
    let g := F.map (Ideal.Quotient.mk J)
    have hg : g.IsHomogeneous n := hF.map (Ideal.Quotient.mk J)
    refine ⟨⟨g, hg⟩, ?_⟩
    change DirectSum.component R ℕ J.GradedPiece n (A g) = Submodule.Quotient.mk y
    have hVal : A g = Ideal.AssociatedGraded.mk J n y := by
      rw [Ideal.AssociatedGraded.mvPolynomialHom_map_of_isHomogeneous ha hF]
      congr 1
      exact Subtype.ext hFy
    rw [hVal, Ideal.AssociatedGraded.mk_apply]
    change DirectSum.component R ℕ J.GradedPiece n
      (DirectSum.lof R ℕ J.GradedPiece n (Submodule.Quotient.mk y)) = _
    rw [DirectSum.component.lof_self]
  have h : Module.length R (J.GradedPiece n) ≤ Module.length R H :=
    Module.length_le_of_surjective (R := R) (M := H) (P := J.GradedPiece n) e he
  let Exponents := {u : σ →₀ ℕ // u.degree = n}
  let B : Module.Basis Exponents S H := TauCeti.homogeneousMonomialBasis n
  have hCard : Nat.card Exponents = (Fintype.card σ).multichoose n := by
    change Nat.card ↥{u : σ →₀ ℕ | u.degree = n} = _
    rw [Nat.card_coe_set_eq, Finsupp.ncard_setOf_degree_eq]
  let enc (u : Exponents) (i : σ) : Fin (n + 1) :=
    ⟨u.1 i, by
      have h := Finsupp.le_degree i u.1
      rw [u.2] at h
      exact Nat.lt_succ_iff.mpr h⟩
  have hEnc : Function.Injective enc := by
    intro u v h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  let : Finite Exponents := Finite.of_injective enc hEnc
  calc
    _ ≤ Module.length R H := h
    _ = Module.length R (Exponents →₀ S) := (B.repr.restrictScalars R).length_eq
    _ = _ := by rw [Module.length_finsupp, ENat.card_eq_coe_natCard, hCard]

/-- If a finite-colength ideal has `d` generators, its colength after taking
the `(n+1)`st power is at most `(n+d).choose d` times its original colength. -/
theorem length_quotient_pow_succ_le_choose
    {R σ : Type*} [CommRing R] [Fintype σ] (J : Ideal R) (a : σ → R)
    (ha : ∀ i, a i ∈ J) (hgen : J ≤ Ideal.span (Set.range a)) (n : ℕ) :
    Module.length R (R ⧸ J ^ (n + 1)) ≤
      ((n + Fintype.card σ).choose (Fintype.card σ) : ℕ∞) *
        Module.length R (R ⧸ J) := by
  have hStep (k : ℕ) : Module.length R (R ⧸ J ^ (k + 1)) =
      Module.length R (J.GradedPiece k) + Module.length R (R ⧸ J ^ k) := by
    have h := J.length_quotient_pow_succ_smul_top (M := R) k
    have hTop (L : Ideal R) : L • (⊤ : Submodule R R) = L := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
    rw [hTop (J ^ (k + 1)), hTop (J ^ k)] at h
    have hSub : (J • (⊤ : Submodule R ↥(J ^ k))) =
        Submodule.comap (J ^ k).subtype (J ^ (k + 1)) := by
      rw [Ideal.smul_top_eq_comap_mul, pow_succ]
    rwa [(Submodule.quotEquivOfEq _ _ hSub).length_eq] at h
  have hSum (k : ℕ) : Module.length R (R ⧸ J ^ k) ≤
      (∑ i ∈ Finset.range k, ((Fintype.card σ).multichoose i : ℕ∞)) *
        Module.length R (R ⧸ J) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hStep, Finset.sum_range_succ, add_mul, add_comm _ (((Fintype.card σ).multichoose k : ℕ∞) * _)]
      exact add_le_add (length_gradedPiece_le_multichoose J a ha hgen k) ih
  simpa only [← Nat.cast_sum, Nat.sum_range_multichoose] using hSum (n + 1)

end GonalityDensity

#print axioms GonalityDensity.length_quotient_pow_succ_le_choose
