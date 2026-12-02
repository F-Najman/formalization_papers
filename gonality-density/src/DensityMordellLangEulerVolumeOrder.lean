import DensityMordellLangMixedEulerDifference

/-!
# Leading Euler coefficients and globally generated comparison

The leading univariate Euler coefficient is a factorial-normalized
mixed Euler difference. Tensoring by a globally generated class cannot
decrease it.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

section Algebra

private theorem cast_mixedDifference_replicate_eq_fwdDiff {A : Type*} [CommGroup A]
    (f : A → ℤ) (a : A) (Q : Polynomial ℚ) (hQ : ∀ m : ℕ, Q.eval (m : ℚ) = (f (a ^ m) : ℚ))
    (d n : ℕ) :
    ((mixedDifference f (List.replicate d a) (a ^ n) : ℤ) : ℚ) =
      (fwdDiff (1 : ℚ))^[d] Q.eval (n : ℚ) := by
  induction d generalizing n with
  | zero => simpa [mixedDifference] using (hQ n).symm
  | succ d ih =>
    rw [List.replicate_succ, mixedDifference, Int.cast_sub, ← pow_succ a n,
      Function.iterate_succ_apply', fwdDiff, ← Nat.cast_succ]
    rw [ih, ih]

private theorem fwdDiff_eval_eq_factorial_mul_coeff (Q : Polynomial ℚ) (d : ℕ)
    (hQ : Q.natDegree ≤ d) :
    (fwdDiff (1 : ℚ))^[d] Q.eval 0 = (d.factorial : ℚ) * Q.coeff d := by
  rcases lt_or_eq_of_le hQ with hd | hd
  · rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hd,
      Q.coeff_eq_zero_of_natDegree_lt hd, mul_zero, Pi.zero_apply]
  · subst d
    have h := congrFun (Q.fwdDiff_iter_degree_eq_factorial) (0 : ℚ)
    change (fwdDiff (1 : ℚ))^[Q.natDegree] Q.eval 0 =
      Q.coeff Q.natDegree * (Q.natDegree.factorial : ℚ) at h
    exact h.trans (mul_comm _ _)

end Algebra

section Geometry

variable {k : Type u} [Field k] [Infinite k] {N : ℕ}
local notation "S" => Spec (CommRingCat.of k)
local notation "P" => Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (N + 1) → k))

/-- A polynomial computing the Euler characteristic of integer powers of one class. -/
def IsPowerEulerPolynomial {X : Scheme.{u}} [X.Over S] (a : LineBundleClass X) (Q : Polynomial ℚ) : Prop :=
  ∀ m : ℤ, Q.eval (m : ℚ) = (eulerAt (k := k) (N := N) (a ^ m) : ℚ)

omit [Infinite k] in
theorem cast_mixedEulerDifference_eq_factorial_mul_coeff
    {X : Scheme.{u}} [X.Over S] {a : LineBundleClass X} (Q : Polynomial ℚ) (d : ℕ)
    (hQ : IsPowerEulerPolynomial (k := k) (N := N) a Q) (hd : Q.natDegree ≤ d) :
    ((mixedDifference (eulerAt (k := k) (N := N)) (List.replicate d a) 1 : ℤ) : ℚ) =
      (d.factorial : ℚ) * Q.coeff d := by
  have h (n : ℕ) : Q.eval (n : ℚ) = (eulerAt (k := k) (N := N) (a ^ n) : ℚ) := by
    simpa only [Int.cast_natCast, zpow_natCast] using hQ (n : ℤ)
  have hu := cast_mixedDifference_replicate_eq_fwdDiff _ a Q h d 0
  simpa only [pow_zero, Nat.cast_zero, fwdDiff_eval_eq_factorial_mul_coeff Q d hd] using hu

/-- A globally generated power direction has nonnegative leading Euler coefficient. -/
theorem coeff_nonneg_of_globallyGeneratedClass
    {X : Scheme.{u}} [X.Over S] (e : X ⟶ P) [IsClosedImmersion e] [e.IsOver S] (d : ℕ)
    (hDim : topologicalKrullDim X ≤ (d : WithBot ℕ∞))
    {a : LineBundleClass X} (ha : globallyGeneratedClass a)
    (Q : Polynomial ℚ) (hQ : IsPowerEulerPolynomial (k := k) (N := N) a Q)
    (hd : Q.natDegree ≤ d) : 0 ≤ Q.coeff d := by
  have h := mixedEulerDifference_nonneg d e hDim (List.replicate d a) (by simp)
    (fun b hb => (List.eq_of_mem_replicate hb).symm ▸ ha) 1
  have h' : 0 ≤ ((mixedDifference (eulerAt (k := k) (N := N))
      (List.replicate d a) 1 : ℤ) : ℚ) := by exact_mod_cast h
  rw [cast_mixedEulerDifference_eq_factorial_mul_coeff Q d hQ hd] at h'
  exact nonneg_of_mul_nonneg_right h' (by exact_mod_cast Nat.factorial_pos d)

private theorem mixedEulerDifference_replicate_le_of_mul_globallyGenerated
    {X : Scheme.{u}} [X.Over S] (e : X ⟶ P) [IsClosedImmersion e] [e.IsOver S] (d : ℕ)
    (hDim : topologicalKrullDim X ≤ (d : WithBot ℕ∞))
    {a b : LineBundleClass X} (ha : globallyGeneratedClass a) (hb : globallyGeneratedClass b) :
    mixedDifference (eulerAt (k := k) (N := N)) (List.replicate d a) 1 ≤
      mixedDifference (eulerAt (k := k) (N := N)) (List.replicate d (a * b)) 1 := by
  let f := eulerAt (k := k) (N := N) (X := X)
  have hab := globallyGeneratedClass_mul ha hb
  have hAux (m : ℕ) :
      ∀ p : List (LineBundleClass X), (∀ c ∈ p, globallyGeneratedClass c) →
        p.length + m = d → ∀ x,
          mixedDifference f (p ++ List.replicate m a) x ≤
          mixedDifference f (p ++ List.replicate m (a * b)) x := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro p hp hLen x
      simp only [List.replicate_succ]
      have hRemaining : (p ++ [a * b]).length + m = d := by
        simp at hLen ⊢
        omega
      have hCombined (c : LineBundleClass X) (hc : c ∈ p ++ [a * b]) :
          globallyGeneratedClass c := by
        rcases List.mem_append.mp hc with h | h
        · exact hp c h
        · simpa using (List.mem_singleton.mp h).symm ▸ hab
      have hStep := ih (p ++ [a * b]) hCombined hRemaining x
      simp only [List.append_assoc, List.singleton_append] at hStep
      refine le_trans ?_ hStep
      rw [mixedDifference_mul_direction f p (List.replicate m a) a b x]
      have hPositive := mixedEulerDifference_nonneg d e hDim
        (p ++ b :: List.replicate m a) (by simp; omega) (fun c hc => ?_) (x * a)
      · change 0 ≤ mixedDifference f (p ++ b :: List.replicate m a) (x * a) at hPositive
        exact le_add_of_nonneg_right hPositive
      · rcases List.mem_append.mp hc with h | h
        · exact hp c h
        · rcases List.mem_cons.mp h with rfl | h
          · exact hb
          · exact (List.eq_of_mem_replicate h).symm ▸ ha
  simpa using hAux d [] (by simp) (by simp) 1

/-- Tensoring with a globally generated class orders the leading Euler coefficients,
even when the original class is only globally generated. -/
theorem coeff_le_of_globallyGenerated_complement
    {X : Scheme.{u}} [X.Over S] (e : X ⟶ P) [IsClosedImmersion e] [e.IsOver S] (d : ℕ)
    (hDim : topologicalKrullDim X ≤ (d : WithBot ℕ∞))
    {a b : LineBundleClass X} (ha : globallyGeneratedClass a) (hb : globallyGeneratedClass b)
    (Q R : Polynomial ℚ) (hQ : IsPowerEulerPolynomial (k := k) (N := N) a Q)
    (hR : IsPowerEulerPolynomial (k := k) (N := N) (a * b) R)
    (hQd : Q.natDegree ≤ d) (hRd : R.natDegree ≤ d) : Q.coeff d ≤ R.coeff d := by
  have h := mixedEulerDifference_replicate_le_of_mul_globallyGenerated e d hDim ha hb
  have h' : ((mixedDifference (eulerAt (k := k) (N := N)) (List.replicate d a) 1 : ℤ) : ℚ) ≤
      ((mixedDifference (eulerAt (k := k) (N := N)) (List.replicate d (a * b)) 1 : ℤ) : ℚ) := by
    exact_mod_cast h
  rw [cast_mixedEulerDifference_eq_factorial_mul_coeff Q d hQ hQd,
    cast_mixedEulerDifference_eq_factorial_mul_coeff R d hR hRd] at h'
  exact le_of_mul_le_mul_left h' (by exact_mod_cast Nat.factorial_pos d)

end Geometry

end
end GonalityDensity

#print axioms GonalityDensity.cast_mixedEulerDifference_eq_factorial_mul_coeff
#print axioms GonalityDensity.coeff_nonneg_of_globallyGeneratedClass
#print axioms GonalityDensity.coeff_le_of_globallyGenerated_complement
