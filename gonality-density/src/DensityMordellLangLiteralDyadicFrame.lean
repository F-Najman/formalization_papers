import DensityMordellLangDyadicFrameExactWords
import TauCeti.RingTheory.MvPolynomial.MultiHomogeneous

open MvPolynomial Finset
open scoped BigOperators

namespace GonalityDensity

variable {k α : Type*} [Field k] {n m : ℕ}

local notation "V'" => ((Fin m → α) ⊕ (Fin m → α))
local notation "V" => (Fin (n+1) × α)

/-- The actual selected plus frame as literal polynomials in the
original coordinate blocks. -/
noncomputable def literalDyadicFrame
    (P : Fin n → α → MvPolynomial V' k) (p : ℕ) (a : Fin n → α) : MvPolynomial V k :=
  ∏ i : Fin n, (aeval (Sum.elim (fun w : Fin m → α => ∏ t, X (i.succ,w t))
    (fun w : Fin m → α => ∏ t, X (i.castSucc,w t))) (P i (a i)))^p

/-- Literal ambient polynomials and the original frame test give the
same arithmetic function on every chart where the coordinates live. -/
theorem aeval_literalDyadicFrame {R : Type*} [CommRing R] [Algebra k R]
    (P : Fin n → α → MvPolynomial V' k) (p : ℕ) (a : Fin n → α) (v : V → R) :
    aeval v (literalDyadicFrame P p a) =
      ∏ i : Fin n, (aeval (Sum.elim (fun w : Fin m → α => ∏ t, v (i.succ,w t))
        (fun w : Fin m → α => ∏ t, v (i.castSucc,w t))) (P i (a i)))^p := by
  classical
  rw [literalDyadicFrame, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow, ← AlgHom.comp_apply]
  congr 2
  ext j
  cases j <;> simp only [AlgHom.comp_apply, aeval_X, Sum.elim_inl, Sum.elim_inr, map_prod]

private theorem isMultiHomogeneous_listWord (i : Fin (n+1)) (l : List α) :
    (((l.map (fun a => (X (i,a) : MvPolynomial V k))).prod)).IsMultiHomogeneous (Pi.single i l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    have h := (isMultiHomogeneous_X (R := k) i a).mul ih
    convert h using 1
    ext j
    by_cases hj : i = j <;> simp [hj, eq_comm, Nat.add_comm]

/-- Every literal frame polynomial has exactly the common source block
degrees available to the bounded arithmetic compatibility matrix. -/
theorem literalDyadicFrame_isMultiHomogeneous [Fintype α]
    (P : Fin n → α → MvPolynomial V' k) (d : Fin (n+1) → ℕ)
    (hL : ∀ i a, (P i a).IsWeightedHomogeneous (Sum.elim (fun _ => 1) (fun _ => 0)) (d i.succ))
    (hR : ∀ i a, (P i a).IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => 1)) (d i.castSucc))
    (p : ℕ) (a : Fin n → α) :
    (literalDyadicFrame P p a).IsMultiHomogeneous
      (fun i => p * (adjacentFactorMultiplicity i * (m * d i))) := by
  classical
  unfold literalDyadicFrame
  rw [eval_dyadicFrame_eq_sum_blockWords P (fun i j => X (i,j)) p a]
  apply IsMultiHomogeneous.sum
  intro u _
  rw [show algebraMap k (MvPolynomial V k) (dyadicFrameTermCoefficient P p u a) =
    C (dyadicFrameTermCoefficient P p u a) from rfl]
  apply IsMultiHomogeneous.C_mul
  have hh (i : Fin (n+1)) :=
    isMultiHomogeneous_listWord (k := k) i (dyadicFrameBlockWord P p u i)
  have he := IsMultiHomogeneous.prod Finset.univ _ _
    (fun i _ => hh i)
  convert he using 1
  ext i
  simp [Finset.sum_apply, Pi.single_apply, dyadicFrameBlockWord_length P d hL hR p u, eq_comm]


/-- Original disjoint-union coordinates for the bounded literal frame. -/
noncomputable def literalDyadicFrameSigma
    (P : Fin n → α → MvPolynomial V' k) (p : ℕ) (a : Fin n → α) :
    MvPolynomial (Σ _ : Fin (n+1), α) k :=
  rename (Equiv.sigmaEquivProd (Fin (n+1)) α).symm (literalDyadicFrame P p a)

theorem aeval_literalDyadicFrameSigma {R : Type*} [CommRing R] [Algebra k R]
    (P : Fin n → α → MvPolynomial V' k) (p : ℕ) (a : Fin n → α)
    (v : (Σ _ : Fin (n+1), α) → R) :
    aeval v (literalDyadicFrameSigma P p a) =
      ∏ i : Fin n, (aeval (Sum.elim (fun w : Fin m → α => ∏ t, v ⟨i.succ,w t⟩)
        (fun w : Fin m → α => ∏ t, v ⟨i.castSucc,w t⟩)) (P i (a i)))^p := by
  rw [literalDyadicFrameSigma, aeval_rename, aeval_literalDyadicFrame]
  rfl

theorem literalDyadicFrameSigma_isWeightedHomogeneous [Fintype α]
    (P : Fin n → α → MvPolynomial V' k) (d : Fin (n+1) → ℕ)
    (hL : ∀ i a, (P i a).IsWeightedHomogeneous (Sum.elim (fun _ => 1) (fun _ => 0)) (d i.succ))
    (hR : ∀ i a, (P i a).IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => 1)) (d i.castSucc))
    (p : ℕ) (a : Fin n → α) (j : Fin (n+1)) :
    (literalDyadicFrameSigma P p a).IsWeightedHomogeneous
      (fun q : Σ _ : Fin (n+1), α => if q.1 = j then 1 else 0)
      (p * (adjacentFactorMultiplicity j * (m * d j))) := by
  unfold literalDyadicFrameSigma
  rw [rename_eq_aeval]
  apply (literalDyadicFrame_isMultiHomogeneous P d hL hR p a j).aeval
  intro i
  exact isWeightedHomogeneous_X _ _ _

end GonalityDensity

#print axioms GonalityDensity.aeval_literalDyadicFrame
#print axioms GonalityDensity.literalDyadicFrame_isMultiHomogeneous

#print axioms GonalityDensity.literalDyadicFrameSigma_isWeightedHomogeneous
