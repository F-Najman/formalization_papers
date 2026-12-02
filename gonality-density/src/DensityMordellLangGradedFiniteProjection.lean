import DensityMordellLangBoundedLinearNormalization
import TauCeti.RingTheory.GradedAlgebra.FiniteType
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Finiteness.Ideal

/-! # Finiteness of linear projections without a center -/

namespace GonalityDensity

open DirectSum

variable {k A β : Type*} [Field k] [CommRing A] [Algebra k A] [Fintype β]
  (G : ℕ → Submodule k A) [GradedAlgebra G]

/-- If every sufficiently high homogeneous degree belongs to the ideal of a finite
family of degree-one forms, the algebra is a finite module over their polynomial
algebra. Low homogeneous pieces generate by induction on degree. -/
theorem finite_aeval_of_high_pieces (L : β → A) (hL : ∀ i, L i ∈ G 1)
    [∀ n, Module.Finite k (G n)] (N : ℕ)
    (hN : ∀ n ≥ N, G n ≤ (Ideal.span (Set.range L)).restrictScalars k) :
    (MvPolynomial.aeval (R := k) L).toRingHom.Finite := by
  classical
  let f := MvPolynomial.aeval (R := k) L
  let : Algebra (MvPolynomial β k) A := f.toRingHom.toAlgebra
  change Module.Finite (MvPolynomial β k) A
  let S : Set A := ⋃ i : Fin (N + 1), (G (i : ℕ) : Set A)
  let U := Submodule.span (MvPolynomial β k) S
  have hU (n : ℕ) : ∀ a ∈ G n, a ∈ U := by
    induction n with
    | zero =>
      intro a ha
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, ha⟩)
    | succ n ih =>
      intro a ha
      by_cases hn : n + 1 ≤ N
      · exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨⟨n+1, by omega⟩, ha⟩)
      obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hN (n + 1) (by omega) ha)
      have hs : a = ∑ j, L j * (decompose G (b j) n : A) := by
        have h := congrArg (fun z : A ↦ (decompose G z (n+1) : A)) hb
        rw [decompose_of_mem_same G ha] at h
        rw [← h]
        rw [decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_comm (b j), add_comm n 1, coe_decompose_mul_add_of_left_mem G (hL j)]
      rw [hs]
      apply U.sum_mem
      intro j _
      have h := U.smul_mem (MvPolynomial.X j : MvPolynomial β k)
        (ih _ (decompose G (b j) n).property)
      rw [Algebra.smul_def] at h
      change f (MvPolynomial.X j) * _ ∈ U at h
      simpa only [f, MvPolynomial.aeval_X] using h
  have htop : U = ⊤ := by
    rw [eq_top_iff]
    intro a _
    rw [← DirectSum.sum_support_decompose G a]
    exact U.sum_mem (fun n _ ↦ hU n _ (decompose G a n).property)
  choose T hT using fun i : Fin (N+1) ↦
    (Module.finite_def.mp (inferInstance : Module.Finite k (G (i : ℕ))))
  let D : Finset A := Finset.univ.biUnion (fun i : Fin (N+1) ↦ (T i).image Subtype.val)
  refine Module.finite_def.mpr ⟨D, ?_⟩
  apply top_unique
  rw [← htop]
  apply Submodule.span_le.mpr
  intro a ha
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
  let ai : G (i : ℕ) := ⟨a, hi⟩
  have haT : ai ∈ Submodule.span k (T i : Set (G (i : ℕ))) := hT i ▸ Submodule.mem_top
  change (ai : A) ∈ Submodule.span (MvPolynomial β k) (D : Set A)
  refine Submodule.span_induction (p := fun (z : G (i : ℕ)) _ ↦
    (z : A) ∈ Submodule.span (MvPolynomial β k) (D : Set A)) ?_ ?_ ?_ ?_ haT
  · intro z hz
    apply Submodule.subset_span
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  · exact Submodule.zero_mem _
  · intro z w _ _ hz hw
    exact Submodule.add_mem _ hz hw
  · intro c z _ hz
    have hc := (Submodule.span (MvPolynomial β k) (D : Set A)).smul_mem (MvPolynomial.C c) hz
    rw [Algebra.smul_def] at hc
    change f (MvPolynomial.C c) * (z : A) ∈ _ at hc
    rw [show f (MvPolynomial.C c) = algebraMap k A c from MvPolynomial.aeval_C L c] at hc
    change c • (z : A) ∈ _
    rw [Algebra.smul_def]
    exact hc

/-- The center criterion for a standard graded algebra. -/
theorem finite_aeval_of_irrelevant_le_radical
    (L : β → A) (hL : ∀ i, L i ∈ G 1) [∀ n, Module.Finite k (G n)]
    (hstd : ∀ n : ℕ, (G 1) ^ n = G n)
    (J : Ideal A) (hJfg : J.FG) (hJ : G 1 ≤ J.restrictScalars k)
    (hcenter : J ≤ (Ideal.span (Set.range L)).radical) :
    (MvPolynomial.aeval (R := k) L).toRingHom.Finite := by
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hcenter hJfg
  refine finite_aeval_of_high_pieces G L hL (N + 1) (fun n hn ↦ ?_)
  rw [← hstd]
  refine (pow_le_pow_left' hJ n).trans ?_
  rw [← Submodule.restrictScalars_pow (A := k) (show n ≠ 0 by omega)]
  exact Submodule.restrictScalars_mono k ((Ideal.pow_le_pow_right (show N ≤ n by omega)).trans hN)

section Existence

variable {σ : Type*} [Fintype σ] [CharZero k] [IsNoetherianRing A]
  [∀ n, Module.Finite k (G n)]

/-- Bounded center avoidance yields a finite homogeneous algebra map from a
polynomial algebra, with each row bounded by its preceding component count. -/
theorem exists_centerCut_finite (x : σ → A) (hx : ∀ i, x i ∈ G 1)
    (hxspan : G 1 ≤ (Ideal.span (Set.range x)).restrictScalars k)
    (hstd : ∀ n : ℕ, (G 1) ^ n = G n) (n : ℕ)
    (h : ∀ c : LTSeries (cutNonirrelevantPrimes (⊥ : Ideal A) (Ideal.span (Set.range x))),
      c.length < n) :
    ∃ (rows : List (σ → ℕ)), rows.length = n ∧
      (∀ j : Fin rows.length, (∑ i, rows[j] i) ≤ Fintype.card
        (cutNonirrelevantMinimalPrimes
          (Ideal.span (centerLinearForm (k := k) x '' {c | c ∈ rows.take j}))
          (Ideal.span (Set.range x)))) ∧
      (MvPolynomial.aeval (R := k)
        (fun j : Fin rows.length ↦ centerLinearForm (k := k) x rows[j])).toRingHom.Finite := by
  classical
  obtain ⟨rows, hrows, hcounts, hrad⟩ := exists_centerCut_sequence (k := k) x ⊥ n h
  simp only [bot_sup_eq] at hcounts hrad
  refine ⟨rows, hrows, hcounts, ?_⟩
  let L : Fin rows.length → A := fun j ↦ centerLinearForm (k := k) x rows[j]
  have hL (j : Fin rows.length) : L j ∈ G 1 :=
    (G 1).sum_mem fun i _ ↦ (G 1).smul_mem _ (hx i)
  apply finite_aeval_of_irrelevant_le_radical G L hL hstd _ (IsNoetherian.noetherian _) hxspan
  have he : Set.range L = centerLinearForm (k := k) x '' {c | c ∈ rows} := by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨rows[j], List.get_mem rows j, rfl⟩
    · rintro ⟨c,hc,rfl⟩
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp hc
      exact ⟨j, congrArg (centerLinearForm (k := k) x) hj⟩
  rwa [he]

end Existence

end GonalityDensity

#print axioms GonalityDensity.finite_aeval_of_high_pieces

#print axioms GonalityDensity.exists_centerCut_finite
