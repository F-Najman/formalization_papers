import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Quotient

/-! # A monomial basis for a coordinatewise power substitution -/

namespace GonalityDensity

open MvPolynomial Finset Module
open scoped TensorProduct

variable {k σ τ : Type*} [CommRing k] [Fintype σ]

/-- Multiply each exponent by the degree of the corresponding coordinate cover. -/
noncomputable def powerSliceExponent (a : σ → ℕ) : (σ →₀ ℕ) →+ (σ →₀ ℕ) where
  toFun p := Finsupp.equivFunOnFinite.symm (fun i ↦ a i * p i)
  map_zero' := by ext i; simp
  map_add' p q := by ext i; simp [Nat.mul_add]

@[simp]
theorem powerSliceExponent_apply (a : σ → ℕ) (p : σ →₀ ℕ) (i : σ) :
    powerSliceExponent a p i = a i * p i :=
  rfl

/-- Send each coordinate to a positive power of its corresponding target
coordinate, leaving the coefficient field fixed. -/
noncomputable def powerSliceHom (e : σ ≃ τ) (a : σ → ℕ) :
    MvPolynomial σ k →ₐ[k] MvPolynomial τ k :=
  AddMonoidAlgebra.mapDomainAlgHom k k ((Finsupp.domCongr e).toAddMonoidHom.comp
    (powerSliceExponent a))

@[simp]
theorem powerSliceHom_monomial (e : σ ≃ τ) (a : σ → ℕ) (p : σ →₀ ℕ) (c : k) :
    powerSliceHom e a (monomial p c) = monomial (Finsupp.domCongr e (powerSliceExponent a p)) c :=
  AddMonoidAlgebra.mapDomain_single

@[simp]
theorem powerSliceHom_X (e : σ ≃ τ) (a : σ → ℕ) (i : σ) :
    powerSliceHom (k := k) e a (X i) = X (e i) ^ a i := by
  classical
  have hX : (X i : MvPolynomial σ k) = monomial (Finsupp.single i 1) 1 :=
    (pow_one _).symm.trans X_pow_eq_monomial
  rw [hX, powerSliceHom_monomial, X_pow_eq_monomial]
  apply congrArg (fun p : τ →₀ ℕ ↦ monomial p (1 : k))
  apply Finsupp.ext
  intro j
  obtain ⟨j, rfl⟩ := e.surjective j
  change Finsupp.equivMapDomain e (powerSliceExponent a (Finsupp.single i 1)) (e j) = _
  rw [Finsupp.equivMapDomain_apply]
  by_cases h : j = i <;> simp [h]

/-- The embedding of monomial indices under a positive power substitution. -/
noncomputable def powerSliceExponentEmbedding (e : σ ≃ τ) {a : σ → ℕ}
    (ha : ∀ i, 0 < a i) : (σ →₀ ℕ) ↪ (τ →₀ ℕ) where
  toFun p := Finsupp.domCongr e (powerSliceExponent a p)
  inj' p q h := by
    have hh := (Finsupp.domCongr e).injective h
    apply Finsupp.ext
    intro i
    exact Nat.eq_of_mul_eq_mul_left (ha i) (by
      simpa only [powerSliceExponent_apply] using DFunLike.congr_fun hh i)

theorem powerSliceHom_injective (e : σ ≃ τ) {a : σ → ℕ} (ha : ∀ i, 0 < a i) :
    Function.Injective (powerSliceHom (k := k) e a) :=
  AddMonoidAlgebra.mapDomain_injective (powerSliceExponentEmbedding e ha).injective

/-- Each original coefficient occurs at its scaled monomial index. -/
theorem powerSliceHom_coeff (e : σ ≃ τ) {a : σ → ℕ} (ha : ∀ i, 0 < a i)
    (p : MvPolynomial σ k) (v : σ →₀ ℕ) :
    (powerSliceHom e a p).coeff (powerSliceExponentEmbedding e ha v) = p.coeff v :=
  Finsupp.mapDomain_apply_of_injective (powerSliceExponentEmbedding e ha).injective _ _

/-- Power substitution reindexes the monomial support injectively. -/
theorem powerSliceHom_support (e : σ ≃ τ) {a : σ → ℕ} (ha : ∀ i, 0 < a i)
    (p : MvPolynomial σ k) :
    (powerSliceHom e a p).support = p.support.map (powerSliceExponentEmbedding e ha) :=
  Finsupp.support_mapDomain_embedding (powerSliceExponentEmbedding e ha) p.coeff

/-- View the target polynomial ring as an algebra over the source through
the coordinatewise power substitution. -/
@[instance_reducible]
noncomputable def powerSliceAlgebra (e : σ ≃ τ) (a : σ → ℕ) :
    Algebra (MvPolynomial σ k) (MvPolynomial τ k) :=
  (powerSliceHom (k := k) e a).toRingHom.toAlgebra

/-- The basis exponent represented by a tuple of residues. -/
noncomputable def powerSliceResidue {a : σ → ℕ} (u : ∀ i, Fin (a i)) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ (u i).val)

@[simp]
theorem powerSliceResidue_apply {a : σ → ℕ} (u : ∀ i, Fin (a i)) (i : σ) :
    powerSliceResidue u i = (u i).val :=
  rfl

private theorem powerSlice_add_residue_eq_iff {a : σ → ℕ} (ha : ∀ i, 0 < a i)
    (p q : σ →₀ ℕ) (u v : ∀ i, Fin (a i)) :
    powerSliceExponent a p + powerSliceResidue u = powerSliceExponent a q + powerSliceResidue v
      ↔ p = q ∧ u = v := by
  constructor
  · intro h
    have hh (i : σ) : a i * p i + (u i).val = a i * q i + (v i).val := by
      simpa only [Finsupp.add_apply, powerSliceExponent_apply, powerSliceResidue_apply] using
        DFunLike.congr_fun h i
    refine ⟨?_, ?_⟩
    · ext i
      simpa only [Nat.mul_add_div (ha i), Nat.div_eq_of_lt (u i).isLt,
        Nat.div_eq_of_lt (v i).isLt, Nat.add_zero] using congrArg (· / a i) (hh i)
    · funext i
      apply Fin.ext
      simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt (u i).isLt,
        Nat.mod_eq_of_lt (v i).isLt] using congrArg (· % a i) (hh i)
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem powerSlice_coeff_mul_monomial (e : σ ≃ τ) {a : σ → ℕ} (ha : ∀ i, 0 < a i)
    (p : MvPolynomial σ k) (u v : ∀ i, Fin (a i)) (q : σ →₀ ℕ) :
    (powerSliceHom e a p * monomial (Finsupp.domCongr e (powerSliceResidue u)) 1).coeff
        (Finsupp.domCongr e (powerSliceExponent a q + powerSliceResidue v)) =
      if v = u then p.coeff q else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [powerSliceHom_monomial, monomial_mul_monomial, mul_one, ← map_add,
      coeff_monomial, coeff_monomial]
    have heq : Finsupp.domCongr e (powerSliceExponent a d + powerSliceResidue u) =
        Finsupp.domCongr e (powerSliceExponent a q + powerSliceResidue v) ↔ d = q ∧ u = v :=
      (Finsupp.domCongr e).injective.eq_iff.trans (powerSlice_add_residue_eq_iff ha d q u v)
    simp only [heq]
    by_cases h : u = v
    · subst v
      simp
    · simp [h, Ne.symm h]
  | add p p' hp hp' =>
    rw [map_add (powerSliceHom e a), add_mul]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hp']
    split <;> simp only [add_zero]

private theorem powerSlice_independent (e : σ ≃ τ) {a : σ → ℕ} (ha : ∀ i, 0 < a i) :
    letI := powerSliceAlgebra (k := k) e a
    LinearIndependent (MvPolynomial σ k)
      (fun u : ∀ i, Fin (a i) ↦ monomial (Finsupp.domCongr e (powerSliceResidue u)) (1 : k)) := by
  classical
  let := powerSliceAlgebra (k := k) e a
  rw [Fintype.linearIndependent_iffₛ]
  intro f g h v
  ext q
  have hh := congrArg (fun p : MvPolynomial τ k ↦ p.coeff
    (Finsupp.domCongr e (powerSliceExponent a q + powerSliceResidue v))) h
  change (∑ u, powerSliceHom e a (f u) * monomial (Finsupp.domCongr e (powerSliceResidue u)) 1).coeff _ =
    (∑ u, powerSliceHom e a (g u) * monomial (Finsupp.domCongr e (powerSliceResidue u)) 1).coeff _ at hh
  simpa only [MvPolynomial.coeff_sum, powerSlice_coeff_mul_monomial e ha,
    Finset.sum_ite_eq, mem_univ, ite_true] using hh

private theorem powerSlice_spanning (e : σ ≃ τ) {a : σ → ℕ} (ha : ∀ i, 0 < a i) :
    letI := powerSliceAlgebra (k := k) e a
    ⊤ ≤ Submodule.span (MvPolynomial σ k)
      (Set.range (fun u : ∀ i, Fin (a i) ↦ monomial (Finsupp.domCongr e (powerSliceResidue u)) (1 : k))) := by
  classical
  let := powerSliceAlgebra (k := k) e a
  intro p
  suffices hh : p ∈ Submodule.span (MvPolynomial σ k)
    (Set.range (fun u : ∀ i, Fin (a i) ↦ monomial (Finsupp.domCongr e (powerSliceResidue u)) (1 : k))) by
    exact fun _ ↦ hh
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => exact Submodule.add_mem _ hp hq
  | monomial d c =>
    let q : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ d (e i) / a i)
    let u (i : σ) : Fin (a i) := ⟨d (e i) % a i, Nat.mod_lt _ (ha i)⟩
    have hd : Finsupp.domCongr e (powerSliceExponent a q + powerSliceResidue u) = d := by
      ext i
      obtain ⟨i, rfl⟩ := e.surjective i
      change Finsupp.equivMapDomain e (powerSliceExponent a q + powerSliceResidue u) (e i) = d (e i)
      rw [Finsupp.equivMapDomain_apply]
      rw [Equiv.symm_apply_apply, Finsupp.add_apply, powerSliceExponent_apply, powerSliceResidue_apply]
      exact Nat.div_add_mod (d (e i)) (a i)
    have hmono : (monomial q c : MvPolynomial σ k) •
        monomial (Finsupp.domCongr e (powerSliceResidue u)) 1 = monomial d c := by
      change powerSliceHom e a (monomial q c) * monomial (Finsupp.domCongr e (powerSliceResidue u)) 1 = _
      rw [powerSliceHom_monomial, monomial_mul_monomial, mul_one, ← map_add, hd]
    rw [← hmono]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self u))

/-- The coordinatewise power substitution is free on the monomials whose
corresponding exponents are below the cover degrees. -/
noncomputable def powerSliceBasis (e : σ ≃ τ) {a : σ → ℕ} (ha : ∀ i, 0 < a i) :
    letI := powerSliceAlgebra (k := k) e a
    Module.Basis (∀ i, Fin (a i)) (MvPolynomial σ k) (MvPolynomial τ k) :=
  letI := powerSliceAlgebra (k := k) e a
  Module.Basis.mk (powerSlice_independent (k := k) e ha) (powerSlice_spanning e ha)

@[simp]
theorem powerSliceBasis_apply (e : σ ≃ τ) {a : σ → ℕ} (ha : ∀ i, 0 < a i) (u : ∀ i, Fin (a i)) :
    powerSliceBasis (k := k) e ha u = monomial (Finsupp.domCongr e (powerSliceResidue u)) 1 := by
  let := powerSliceAlgebra (k := k) e a
  exact Basis.mk_apply _ _ _

/-- After imposing arbitrary cuts, the coordinate cover still has the
same basis, represented by the same monomials in the cut quotient. -/
noncomputable def powerSliceQuotientBasis (e : σ ≃ τ) {a : σ → ℕ} (ha : ∀ i, 0 < a i)
    (I : Ideal (MvPolynomial σ k)) :
    letI := powerSliceAlgebra (k := k) e a
    Module.Basis (∀ i, Fin (a i)) (MvPolynomial σ k ⧸ I)
      (MvPolynomial τ k ⧸ I.map (algebraMap (MvPolynomial σ k) (MvPolynomial τ k))) :=
  letI := powerSliceAlgebra (k := k) e a
  ((powerSliceBasis (k := k) e ha).baseChange (MvPolynomial σ k ⧸ I)).map
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (MvPolynomial τ k) I).symm.toLinearEquiv

@[simp]
theorem powerSliceQuotientBasis_apply (e : σ ≃ τ) {a : σ → ℕ} (ha : ∀ i, 0 < a i)
    (I : Ideal (MvPolynomial σ k)) (u : ∀ i, Fin (a i)) :
    letI := powerSliceAlgebra (k := k) e a
    powerSliceQuotientBasis e ha I u = Ideal.Quotient.mk _ (monomial (Finsupp.domCongr e (powerSliceResidue u)) (1 : k)) := by
  let := powerSliceAlgebra (k := k) e a
  apply (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (MvPolynomial τ k) I).injective
  simp [powerSliceQuotientBasis]

/-- The basis has one element for each tuple of residues in the coordinate covers. -/
theorem powerSliceBasis_card [DecidableEq σ] (a : σ → ℕ) :
    Fintype.card (∀ i, Fin (a i)) = ∏ i, a i := by
  classical
  simp [Fintype.card_pi]

end GonalityDensity

#print axioms GonalityDensity.powerSliceHom_X
#print axioms GonalityDensity.powerSliceBasis_apply
#print axioms GonalityDensity.powerSliceQuotientBasis_apply
#print axioms GonalityDensity.powerSliceBasis_card

#print axioms GonalityDensity.powerSliceHom_coeff
#print axioms GonalityDensity.powerSliceHom_support
