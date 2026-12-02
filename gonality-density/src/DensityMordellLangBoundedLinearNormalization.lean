import DensityMordellLangBoundedCuttingEquations
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-! # Successive bounded center-avoiding linear forms -/

namespace GonalityDensity

open Finset

variable {k R σ : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [IsNoetherianRing R] [Fintype σ]

/-- Minimal primes over the current cut that still meet the projective spectrum.
Ordinary primes suffice here, so no homogeneity of minimal primes is required. -/
def cutNonirrelevantMinimalPrimes (I J : Ideal R) :=
  {p : Ideal R // p ∈ I.minimalPrimes ∧ ¬ J ≤ p}

noncomputable instance (I J : Ideal R) : Fintype (cutNonirrelevantMinimalPrimes I J) :=
  ((Ideal.finite_minimalPrimes_of_isNoetherianRing R I).subset
    (show {p : Ideal R | p ∈ I.minimalPrimes ∧ ¬ J ≤ p} ⊆ I.minimalPrimes from
      fun _ hp ↦ hp.1)).fintype

/-- Primes above a cut that do not contain the ideal of the cone vertex. -/
def cutNonirrelevantPrimes (I J : Ideal R) :=
  {p : PrimeSpectrum R // I ≤ p.asIdeal ∧ ¬ J ≤ p.asIdeal}

instance (I J : Ideal R) : PartialOrder (cutNonirrelevantPrimes I J) :=
  inferInstanceAs (PartialOrder {p : PrimeSpectrum R // I ≤ p.asIdeal ∧ ¬ J ≤ p.asIdeal})

variable (x : σ → R)

noncomputable def centerLinearForm (c : σ → ℕ) : R :=
  ∑ j, (c j : k) • x j

/-- A small integral linear form avoids every minimal prime that still meets the
projective cone. -/
theorem exists_centerLinearForm_avoiding (I : Ideal R) :
    ∃ c : σ → ℕ,
      (∑ j, c j) ≤ Fintype.card (cutNonirrelevantMinimalPrimes I (Ideal.span (Set.range x))) ∧
      ∀ p : cutNonirrelevantMinimalPrimes I (Ideal.span (Set.range x)),
        centerLinearForm (k := k) x c ∉ p.val := by
  let J := Ideal.span (Set.range x)
  let V (p : cutNonirrelevantMinimalPrimes I J) := p.val
  have hx : ∀ p : cutNonirrelevantMinimalPrimes I J, ∃ i, x i ∉ V p := by
    intro p
    by_contra! h
    exact p.property.2 (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i))
  obtain ⟨c, hc, -, h⟩ := exists_small_cutting_equation_avoiding_ideals (k := k) J x
    (fun j ↦ Ideal.subset_span (Set.mem_range_self j)) V hx
  exact ⟨c, hc, h⟩

omit [Field k] [CharZero k] [Algebra k R] [IsNoetherianRing R] [Fintype σ] in
private theorem radical_of_empty_nonirrelevant (I J : Ideal R)
    (h : IsEmpty (cutNonirrelevantPrimes I J)) : J ≤ I.radical := by
  rw [I.radical_eq_sInf, le_sInf_iff]
  rintro p ⟨hp, hPrime⟩
  by_contra hJ
  exact h.false ⟨⟨p,hPrime⟩,hp,hJ⟩
omit [IsNoetherianRing R] in

/-- Cutting by a form outside the nonirrelevant minimal primes removes at least one
term from every remaining strict chain of primes. -/
theorem centerCut_chain_length_succ {I J : Ideal R} {L : R}
    (hL : ∀ p : cutNonirrelevantMinimalPrimes I J, L ∉ p.val)
    (c : LTSeries (cutNonirrelevantPrimes (I ⊔ Ideal.span {L}) J)) :
    ∃ c' : LTSeries (cutNonirrelevantPrimes I J), c'.length = c.length + 1 := by
  let p := c.head.val
  let : p.asIdeal.IsPrime := p.isPrime
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (J := p.asIdeal)
    (le_sup_left.trans c.head.property.1)
  have hqJ : ¬ J ≤ q := fun h ↦ c.head.property.2 (h.trans hqp)
  let q' : cutNonirrelevantPrimes I J :=
    ⟨⟨q, hq.1.1⟩, hq.1.2, hqJ⟩
  let f (z : cutNonirrelevantPrimes (I ⊔ Ideal.span {L}) J) :
      cutNonirrelevantPrimes I J :=
    ⟨z.val, le_sup_left.trans z.property.1, z.property.2⟩
  have hf : StrictMono f := fun _ _ h ↦ h
  have hL_in : L ∈ p.asIdeal := (le_sup_right.trans c.head.property.1)
    (Ideal.subset_span (Set.mem_singleton L))
  have hlt : q' < (c.map f hf).head := lt_of_le_of_ne hqp fun e ↦ by
    have he : q = p.asIdeal := congrArg (fun z ↦ z.val.asIdeal) e
    exact hL ⟨q, hq, hqJ⟩ (he.symm ▸ hL_in)
  exact ⟨(c.map f hf).cons q' hlt, by simp⟩

/-- Starting from a projective cone of chain dimension less than `n`, at most
`n` linear cuts suffice to leave only the vertex. Each row has coefficient
sum at most the number of nonirrelevant minimal primes of the preceding cut. -/
theorem exists_centerCut_sequence (I : Ideal R) (n : ℕ)
    (h : ∀ c : LTSeries (cutNonirrelevantPrimes I (Ideal.span (Set.range x))), c.length < n) :
    ∃ rows : List (σ → ℕ), rows.length = n ∧
      (∀ j : Fin rows.length, (∑ i, rows[j] i) ≤ Fintype.card
        (cutNonirrelevantMinimalPrimes
          (I ⊔ Ideal.span (centerLinearForm (k := k) x '' {c | c ∈ rows.take j}))
          (Ideal.span (Set.range x)))) ∧
      Ideal.span (Set.range x) ≤ (I ⊔ Ideal.span (centerLinearForm (k := k) x '' {c | c ∈ rows})).radical := by
  classical
  induction n generalizing I with
  | zero =>
    have he : IsEmpty (cutNonirrelevantPrimes I (Ideal.span (Set.range x))) :=
      ⟨fun p ↦ (Nat.not_lt_zero _) (h (RelSeries.singleton _ p))⟩
    refine ⟨[], rfl, (fun j ↦ Fin.elim0 j), ?_⟩
    simpa using radical_of_empty_nonirrelevant I (Ideal.span (Set.range x)) he
  | succ n ih =>
    obtain ⟨c, hc, hAvoid⟩ := exists_centerLinearForm_avoiding (k := k) x I
    let L := centerLinearForm (k := k) x c
    let I' := I ⊔ Ideal.span {L}
    have h' (q : LTSeries (cutNonirrelevantPrimes I' (Ideal.span (Set.range x)))) :
        q.length < n := by
      obtain ⟨q', hq'⟩ := centerCut_chain_length_succ hAvoid q
      have hh := h q'
      omega
    obtain ⟨rows, hrows, hbound, hrad⟩ := ih I' h'
    have hspan (t : List (σ → ℕ)) :
        I ⊔ Ideal.span (centerLinearForm (k := k) x '' {q | q ∈ c :: t}) =
          I' ⊔ Ideal.span (centerLinearForm (k := k) x '' {q | q ∈ t}) := by
      have he : {q | q ∈ c :: t} = {c} ∪ {q | q ∈ t} := by ext q; simp
      rw [he, Set.image_union, Set.image_singleton, Ideal.span_union, sup_assoc]
    refine ⟨c :: rows, by simp [hrows], ?_, by rwa [hspan]⟩
    intro j
    cases j using Fin.cases with
    | zero =>
      change (∑ i, c i) ≤ Fintype.card (cutNonirrelevantMinimalPrimes
        (I ⊔ Ideal.span (centerLinearForm (k := k) x '' {q | q ∈ ([] : List (σ → ℕ))}))
        (Ideal.span (Set.range x)))
      simpa using hc
    | succ j =>
      change (∑ i, rows[j] i) ≤ Fintype.card (cutNonirrelevantMinimalPrimes
        (I ⊔ Ideal.span (centerLinearForm (k := k) x '' {q | q ∈ c :: rows.take j}))
        (Ideal.span (Set.range x)))
      rw [hspan]
      exact hbound j

end GonalityDensity

#print axioms GonalityDensity.exists_centerCut_sequence
