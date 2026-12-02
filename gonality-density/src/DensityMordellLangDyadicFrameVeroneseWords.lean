import DensityMordellLangDyadicFrameCoefficientProducts
import DensityMordellLangMonomialWords

open Finset MvPolynomial
open scoped BigOperators

namespace GonalityDensity

variable {α β : Type*} {m : ℕ}

/-- The word in original left factor coordinates obtained from a
word of Veronese coordinates of the two factors. -/
def leftVeroneseWord : List ((Fin m → α) ⊕ (Fin m → β)) → List α
  | [] => []
  | Sum.inl t :: w => List.ofFn t ++ leftVeroneseWord w
  | Sum.inr _ :: w => leftVeroneseWord w

/-- The word in original right factor coordinates obtained from a
word of Veronese coordinates of the two factors. -/
def rightVeroneseWord : List ((Fin m → α) ⊕ (Fin m → β)) → List β
  | [] => []
  | Sum.inl _ :: w => rightVeroneseWord w
  | Sum.inr t :: w => List.ofFn t ++ rightVeroneseWord w

theorem length_leftVeroneseWord (w : List ((Fin m → α) ⊕ (Fin m → β))) :
    (leftVeroneseWord w).length = m * (w.map (Sum.elim (fun _ => 1) (fun _ => 0))).sum := by
  induction w with
  | nil => simp [leftVeroneseWord]
  | cons a w ih => cases a <;> simp [leftVeroneseWord, ih, Nat.mul_add]

theorem length_rightVeroneseWord (w : List ((Fin m → α) ⊕ (Fin m → β))) :
    (rightVeroneseWord w).length = m * (w.map (Sum.elim (fun _ => 0) (fun _ => 1))).sum := by
  induction w with
  | nil => simp [rightVeroneseWord]
  | cons a w ih => cases a <;> simp [rightVeroneseWord, ih, Nat.mul_add]

/-- Expanding both Veronese input vectors recovers the product of the
two words in original coordinates. -/
theorem eval_veroneseWord_eq {R : Type*} [CommMonoid R]
    (x : α → R) (y : β → R) (w : List ((Fin m → α) ⊕ (Fin m → β))) :
    (w.map (Sum.elim (fun a => ∏ i, x (a i)) (fun b => ∏ j, y (b j)))).prod =
      ((leftVeroneseWord w).map x).prod * ((rightVeroneseWord w).map y).prod := by
  induction w with
  | nil => simp [leftVeroneseWord, rightVeroneseWord]
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, ih]
    cases a <;> simp [leftVeroneseWord, rightVeroneseWord, List.prod_ofFn, Function.comp_def] <;> ac_rfl

/-- The monomial specified by a coefficient index in the power frame
evaluates as separate words in its two original projective factors. -/
theorem dyadicFrame_monomial_eval {R : Type*} [CommMonoid R]
    (x : α → R) (y : β → R) (a : ((Fin m → α) ⊕ (Fin m → β)) →₀ ℕ) :
    a.prod (fun j e => (Sum.elim (fun a => ∏ i, x (a i)) (fun b => ∏ j, y (b j)) j)^e) =
      ((leftVeroneseWord (monomialWord a)).map x).prod *
        ((rightVeroneseWord (monomialWord a)).map y).prod := by
  let z : ((Fin m → α) ⊕ (Fin m → β)) → R :=
    Sum.elim (fun a => ∏ i, x (a i)) (fun b => ∏ j, y (b j))
  have h : ((monomialWord a).map z).prod = a.prod (fun j e => (z j)^e) := by
    classical
    unfold monomialWord
    simp only [List.map_flatten, List.prod_flatten, List.map_map, Finsupp.prod]
    rw [← Finset.prod_map_toList]
    congr 1
    apply List.map_congr_left
    intro j _
    simp
  exact h.symm.trans (eval_veroneseWord_eq x y (monomialWord a))

end GonalityDensity

#print axioms GonalityDensity.dyadicFrame_monomial_eval
#print axioms GonalityDensity.length_leftVeroneseWord
#print axioms GonalityDensity.length_rightVeroneseWord
