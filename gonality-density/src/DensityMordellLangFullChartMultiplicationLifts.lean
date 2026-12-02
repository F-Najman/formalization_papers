import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Matrix.Basic

namespace GonalityDensity

open MvPolynomial Finset Matrix

/-- The parameter coordinates and the normalized denominator act by
scalar matrices, whose coefficients already occur in the denominator
tuple of the complementary lifts. -/
theorem exists_fullChart_multiplication_lifts
    {k A σ I V : Type*} [Field k] [CommRing A] [Fintype I] [DecidableEq I] {r : ℕ}
    [Algebra (MvPolynomial (Fin r) k) A] (y : σ → A) (u : I → A)
    (δ : MvPolynomial (Fin r) k) (M : σ → Matrix I I (MvPolynomial (Fin r) k))
    (hM : ∀ l b, algebraMap (MvPolynomial (Fin r) k) A δ * (y l * u b) =
      ∑ a, algebraMap (MvPolynomial (Fin r) k) A (M l a b) * u a)
    (E : ℕ) (hD : ∀ t, δ.degreeOf t ≤ E ∧ ∀ l a b, (M l a b).degreeOf t ≤ E)
    (v : V → k)
    (hδ : ∀ e, δ.coeff e = 0 ∨ ∃ a, δ.coeff e = v a)
    (hV : ∀ l a b e, (M l a b).coeff e = 0 ∨ ∃ j, (M l a b).coeff e = v j) :
    let R := MvPolynomial (Fin r) k
    let x := fun o : Option (σ ⊕ Fin r) ↦ o.elim (1 : A)
      (Sum.elim y (fun t ↦ algebraMap R A (X t)))
    ∃ T : Option (σ ⊕ Fin r) → Matrix I I R,
      (∀ l b, algebraMap R A δ * (x l * u b) = ∑ a, algebraMap R A (T l a b) * u a) ∧
      (∀ l a b t, (T l a b).degreeOf t ≤ E+1) ∧
      (∀ l a b e, (T l a b).coeff e = 0 ∨ ∃ j, (T l a b).coeff e = v j) := by
  classical
  intro R x
  let diag (P : R) : Matrix I I R := fun a b ↦ if a=b then P else 0
  let T (l : Option (σ ⊕ Fin r)) := l.elim (diag δ) (Sum.elim M (fun t ↦ diag (δ * X t)))
  have hdiag (P : R) (b : I) :
      ∑ a, algebraMap R A (diag P a b) * u a = algebraMap R A P * u b := by
    simp [diag,apply_ite,ite_mul]
  have hde (P : R) (C : ℕ) (hP : ∀ t, P.degreeOf t ≤ C) (a b : I) (t : Fin r) :
      (diag P a b).degreeOf t ≤ C := by
    by_cases h : a=b <;> simp [diag,h,hP]
  have hce (P : R) (hP : ∀ e, P.coeff e = 0 ∨ ∃ j, P.coeff e = v j) (a b : I) (e : Fin r →₀ ℕ) :
      (diag P a b).coeff e = 0 ∨ ∃ j, (diag P a b).coeff e = v j := by
    by_cases h : a=b
    · simpa only [diag,if_pos h] using hP e
    · simp [diag,h]
  refine ⟨T,?_,?_,?_⟩
  · intro l b
    cases l with
    | none =>
      dsimp [T,x]
      rw [hdiag,one_mul]
    | some l =>
      cases l with
      | inl l => exact hM l b
      | inr l =>
        dsimp [T,x]
        rw [hdiag,map_mul,mul_assoc]
  · intro l a b t
    cases l with
    | none => exact (hde δ E (fun t ↦ (hD t).1) a b t).trans (Nat.le_succ _)
    | some l =>
      cases l with
      | inl l => exact ((hD t).2 l a b).trans (Nat.le_succ _)
      | inr l =>
        apply hde
        intro j
        exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (hD j).1
          ((degreeOf_le_totalDegree _ _).trans (totalDegree_X l).le))
  · intro l a b e
    cases l with
    | none => exact hce δ hδ a b e
    | some l =>
      cases l with
      | inl l => exact hV l a b e
      | inr l =>
        apply hce
        intro t
        rw [coeff_mul_X']
        split
        · exact hδ _
        · exact Or.inl rfl

end GonalityDensity

#print axioms GonalityDensity.exists_fullChart_multiplication_lifts
