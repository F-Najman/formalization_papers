import DensityMordellLangCoordinateFlag
import DensityMordellLangLocalIndexLength
import Mathlib.FieldTheory.AlgebraicClosure
import TauCeti.RingTheory.KrullDimension.FiniteType

/-! # Residue coordinates and codimension of polynomial primes -/

namespace GonalityDensity

open MvPolynomial

/-- The values of the polynomial coordinates in the residue field of a prime. -/
noncomputable def residueCoordinates {k σ : Type*} [Field k]
    (p : Ideal (MvPolynomial σ k)) [p.IsPrime] (i : σ) : p.ResidueField :=
  algebraMap (MvPolynomial σ k) p.ResidueField (X i)

theorem aeval_residueCoordinates {k σ : Type*} [Field k]
    (p : Ideal (MvPolynomial σ k)) [p.IsPrime] (q : MvPolynomial σ k) :
    MvPolynomial.aeval (residueCoordinates p) q =
      algebraMap (MvPolynomial σ k) p.ResidueField q := by
  have h : MvPolynomial.aeval (R := k) (residueCoordinates p) =
      IsScalarTower.toAlgHom k (MvPolynomial σ k) p.ResidueField := by
    ext i
    simp [residueCoordinates]
  exact DFunLike.congr_fun h q

/-- The generic evaluation at a polynomial prime recovers that very prime. -/
theorem coordinateEvaluationPrime_residueCoordinates {k σ : Type*} [Field k]
    (p : Ideal (MvPolynomial σ k)) [p.IsPrime] :
    coordinateEvaluationPrime (k := k) (residueCoordinates p) = p := by
  ext q
  change MvPolynomial.aeval (residueCoordinates p) q = 0 ↔ q ∈ p
  rw [aeval_residueCoordinates, Ideal.algebraMap_residueField_eq_zero]

/-- A maximal algebraically independent collection of residue coordinates is
a transcendence basis of the full residue field. Every element of the latter
is a quotient of polynomial values in the coordinates. -/
theorem isTranscendenceBasis_residueCoordinates {k σ : Type*} [Field k]
    (p : Ideal (MvPolynomial σ k)) [p.IsPrime] (B : Set σ)
    (hInd : AlgebraicIndepOn k (residueCoordinates p) B)
    (hAlg : ∀ i : σ, IsAlgebraic (Algebra.adjoin k (residueCoordinates p '' B))
      (residueCoordinates p i)) :
    IsTranscendenceBasis k (residueCoordinates p ∘ (Subtype.val : B → σ)) := by
  let R := MvPolynomial σ k
  let F := p.ResidueField
  let a := residueCoordinates p
  let K := IntermediateField.adjoin k (a '' B)
  let T := algebraicClosure K F
  have hRange : Set.range (a ∘ (Subtype.val : B → σ)) = a '' B := by
    ext x
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, i.2, hi⟩, fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩⟩
  apply hInd.isTranscendenceBasis_iff_isAlgebraic.mpr
  change Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (a ∘ (Subtype.val : B → σ)))) F
  rw [hRange, ← IntermediateField.isAlgebraic_adjoin_iff_top]
  constructor
  intro z
  apply (mem_algebraicClosure_iff (F := K) (E := F)).mp
  have hX (i : σ) : a i ∈ (T.restrictScalars k).toSubalgebra :=
    mem_algebraicClosure_iff.mpr (IntermediateField.isAlgebraic_adjoin_iff.mpr (hAlg i))
  have hPoly (q : R) : algebraMap R F q ∈ T := by
    have hh : Algebra.adjoin k (Set.range a) ≤ (T.restrictScalars k).toSubalgebra :=
      Algebra.adjoin_le fun _ ⟨i, hi⟩ ↦ hi ▸ hX i
    have hq : MvPolynomial.aeval a q ∈ Algebra.adjoin k (Set.range a) := by
      rw [← MvPolynomial.aeval_range]
      exact ⟨q, rfl⟩
    change MvPolynomial.aeval (residueCoordinates p) q ∈ _ at hq
    rw [aeval_residueCoordinates] at hq
    exact hh hq
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (R ⧸ p) z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.algebraMap_quotient_residueField_mk, Ideal.algebraMap_quotient_residueField_mk]
  exact T.div_mem (hPoly x) (hPoly y)

/-- The codimension is the number of complementary formal coordinates. -/
theorem height_eq_natCard_compl_of_residueCoordinates {k σ : Type*}
    [Field k] [Finite σ] (p : Ideal (MvPolynomial σ k)) [p.IsPrime] (B : Set σ)
    (hInd : AlgebraicIndepOn k (residueCoordinates p) B)
    (hAlg : ∀ i : σ, IsAlgebraic (Algebra.adjoin k (residueCoordinates p '' B))
      (residueCoordinates p i)) :
    p.height = (Nat.card (Bᶜ : Set σ) : ℕ∞) := by
  have hB := isTranscendenceBasis_residueCoordinates p B hInd hAlg
  have hCard : (Algebra.trdeg k p.ResidueField).toNat = Nat.card B := by
    have h := congrArg Cardinal.toNat hB.lift_cardinalMk_eq_trdeg
    simpa only [Cardinal.toNat_lift, Nat.card] using h.symm
  have h := p.height_add_ringKrullDim_quotient_of_finiteType k
  rw [p.ringKrullDim_quotient_eq_toNat_trdeg_residueField k, hCard,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add] at h
  have hc : Nat.card (Bᶜ : Set σ) + Nat.card B = Nat.card σ := by
    classical
    rw [add_comm, ← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl fun i : σ ↦ i ∈ B)
  rw [← hc, Nat.cast_add] at h
  change (↑(p.height + (Nat.card B : ℕ∞)) : WithBot ℕ∞) =
    ↑((Nat.card (Bᶜ : Set σ) : ℕ∞) + (Nat.card B : ℕ∞)) at h
  exact ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top _) (WithBot.coe_injective h)

/-- At the generic point of a polynomial prime, one can choose complementary
coordinates adapted to every stage of a finite flag. -/
theorem exists_residueCoordinates_of_flag
    {k σ : Type*} [Field k] (p : Ideal (MvPolynomial σ k)) [p.IsPrime]
    (U : ℕ → Set σ) (hU : Monotone U) (N : ℕ) (hN : U N = Set.univ) :
    ∃ B, AlgebraicIndepOn k (residueCoordinates p) B ∧
      (∀ i : σ, IsAlgebraic (Algebra.adjoin k (residueCoordinates p '' B))
        (residueCoordinates p i)) ∧
      ∀ n ≤ N, ∀ i ∈ U n,
        IsAlgebraic (Algebra.adjoin k (residueCoordinates p '' (B ∩ U n)))
          (residueCoordinates p i) := by
  obtain ⟨B, _, hB, hFlag⟩ :=
    exists_residueCoordinateBasis_inter_of_flag (k := k) (residueCoordinates p) U hU N
  have hWhole := hFlag N le_rfl
  rw [hN, Set.inter_univ] at hWhole
  exact ⟨B, hB, fun i ↦ hWhole i (Set.mem_univ _), hFlag⟩

end GonalityDensity

#print axioms GonalityDensity.coordinateEvaluationPrime_residueCoordinates
#print axioms GonalityDensity.isTranscendenceBasis_residueCoordinates
#print axioms GonalityDensity.height_eq_natCard_compl_of_residueCoordinates
#print axioms GonalityDensity.exists_residueCoordinates_of_flag
