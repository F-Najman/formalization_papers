import DensityMordellLangProjectiveHilbert
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample

/-!
# Euler polynomials of arbitrary line bundles

High twists by a fixed ample globally generated line bundle are
globally generated. A linear substitution removes these twists and
preserves the degree bound, including for negative exponents.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] [Infinite k] {N r : ℕ}

local notation "P" => Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (N + 1) → k))
local notation "B" => Spec (CommRingCat.of k)

private def removeTwistLin (p : Fin r → ℕ) : Fin (r + 1) → MvPolynomial (Fin r) ℚ :=
  Fin.cons (-(∑ i, MvPolynomial.C (p i : ℚ) * MvPolynomial.X i)) MvPolynomial.X

private theorem removeTwistLin_degree_le (p : Fin r → ℕ) (i : Fin (r + 1)) :
    (removeTwistLin p i).totalDegree ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · unfold removeTwistLin
    rw [Fin.cons_zero, MvPolynomial.totalDegree_neg]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    exact (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add])
  · simp [removeTwistLin]

private theorem eval_removeTwistLin (p : Fin r → ℕ) (m : Fin r → ℤ) (i : Fin (r + 1)) :
    MvPolynomial.eval (fun j => (m j : ℚ)) (removeTwistLin p i) =
      ((Fin.cons (α := fun _ => ℤ) (-(∑ j, (p j : ℤ) * m j)) m i) : ℚ) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [removeTwistLin]
  · simp [removeTwistLin]

set_option backward.isDefEq.respectTransparency false in
/-- The Euler characteristic is polynomial in arbitrary line-bundle
directions. The fixed auxiliary ample line can be the projective twist. -/
theorem exists_eulerPolynomial_of_ample {X : Scheme.{u}} [X.Over B]
    (e : X ⟶ P) [IsClosedImmersion e] [e.IsOver B]
    (d : ℕ) (hd : topologicalKrullDim X ≤ (d : WithBot ℕ∞))
    (A : InvertibleSheaf X) (hA : (LineBundleClass.mk A).IsAmple) (hAG : A.IsGloballyGenerated)
    (L : Fin r → InvertibleSheaf X) :
    ∃ Q : MvPolynomial (Fin r) ℚ, Q.totalDegree ≤ d ∧
      ∀ m : Fin r → ℤ, MvPolynomial.eval (fun i => (m i : ℚ)) Q =
        eulerTwists (k := k) (N := N) L m := by
  classical
  have hProjective : X.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k e
  have hT (i : Fin r) : ∃ p : ℕ, ((L i).tensorProduct (TauCeti.tensorPow A p)).IsGloballyGenerated := by
    obtain ⟨p, hp⟩ := InvertibleSheaf.exists_isGloballyGenerated_tensorProduct_tensorPow A hA (L i)
    exact ⟨p, hp p le_rfl⟩
  choose p hp using hT
  let F : Fin (r + 1) → InvertibleSheaf X := Fin.cons A (fun i =>
    (L i).tensorProduct (TauCeti.tensorPow A (p i)))
  have hF : ∀ i, (F i).IsGloballyGenerated := Fin.cases hAG (fun i => hp i)
  obtain ⟨Q, hQ, hEval⟩ := exists_eulerPolynomial_globallyGenerated d e hd F hF
  let Q' := Q.eval₂ MvPolynomial.C (removeTwistLin p)
  have hQ' : Q'.totalDegree ≤ d := by
    have h := MvPolynomial.totalDegree_eval₂_C_comp_le Q (RingHom.id ℚ)
      (D := 1) (fun i _ => removeTwistLin_degree_le p i)
    simpa only [RingHom.comp_id, mul_one] using h.trans (by simpa only [mul_one] using hQ)
  refine ⟨Q', hQ', fun m => ?_⟩
  let m' : Fin (r + 1) → ℤ := Fin.cons (-(∑ j, (p j : ℤ) * m j)) m
  have hQEval : MvPolynomial.eval (fun i => (m i : ℚ)) Q' =
      MvPolynomial.eval (fun i => (m' i : ℚ)) Q := by
    change MvPolynomial.eval (fun i => (m i : ℚ))
      (MvPolynomial.eval₂Hom MvPolynomial.C (removeTwistLin p) Q) = _
    rw [MvPolynomial.map_eval₂Hom]
    have hId : (MvPolynomial.eval (fun i => (m i : ℚ))).comp MvPolynomial.C = RingHom.id ℚ := by
      ext x
      simp
    rw [hId, show (fun i => MvPolynomial.eval (fun j => (m j : ℚ)) (removeTwistLin p i)) =
        fun i => (m' i : ℚ) from funext fun i => eval_removeTwistLin p m i]
    rfl
  rw [hQEval, hEval m']
  unfold eulerTwists
  congr 2
  rw [Fin.prod_univ_succ]
  simp only [F, m', Fin.cons_zero, Fin.cons_succ, LineBundleClass.mk_tensorProduct,
    LineBundleClass.mk_tensorPow, mul_zpow, ← zpow_natCast, ← zpow_mul]
  rw [Finset.prod_mul_distrib]
  let c := LineBundleClass.mk A
  have hProd (s : Finset (Fin r)) : (∏ i ∈ s, c ^ ((p i : ℤ) * m i)) =
      c ^ ∑ i ∈ s, (p i : ℤ) * m i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]
  change c ^ (-(∑ i, (p i : ℤ) * m i)) *
      ((∏ i, LineBundleClass.mk (L i) ^ m i) * ∏ i, c ^ ((p i : ℤ) * m i)) = _
  rw [hProd, zpow_neg]
  generalize hc : c ^ (∑ i, (p i : ℤ) * m i) = t
  calc
    _ = (t⁻¹ * t) * (∏ i, LineBundleClass.mk (L i) ^ m i) := by ac_rfl
    _ = _ := by simp

end
end GonalityDensity

#print axioms GonalityDensity.exists_eulerPolynomial_of_ample
