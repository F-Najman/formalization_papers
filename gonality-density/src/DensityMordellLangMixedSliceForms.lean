import DensityMordellLangBoundedCuttingEquations
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Simultaneous bounded block projections

Different components may have independent coordinate selections with the
same block counts. A simultaneous replacement of the rows by bounded
linear forms gives one actual projection working on all these components.
-/

namespace GonalityDensity

open Set Finset

section

variable {k σ ι β S : Type*} [Field k] [CharZero k]
variable [Fintype σ] [Fintype ι] [Fintype S]
variable (E : S → Type*) [∀ s, Field (E s)] [∀ s, Algebra k (E s)]
variable (a : ∀ s, σ → E s) (b : σ → β) (v : ι → β)

open Classical in
/-- The actual linear form defining the given row of the projection. -/
noncomputable def mixedSliceLinearForm (c : σ → ℕ) (i : ι) : MvPolynomial σ k :=
  ∑ j : σ, if b j = v i then (c j : k) • MvPolynomial.X j else 0

omit [CharZero k] [Fintype ι] [Fintype S] in
open Classical in
theorem aeval_mixedSliceLinearForm (c : σ → ℕ) (i : ι) (s : S) :
    MvPolynomial.aeval (a s) (mixedSliceLinearForm (k := k) b v c i) =
      ∑ j : σ, (c j : k) • (if b j = v i then a s j else 0) := by
  rw [mixedSliceLinearForm, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : b j = v i <;> simp [h]

omit [Fintype ι] in
open Classical in
private theorem exists_small_independent_replacement (x : ∀ s, ι → E s)
    (hx : ∀ s, AlgebraicIndependent k (x s))
    (i : ι) (j₀ : S → σ) (hb : ∀ s, b (j₀ s) = v i)
    (h : ∀ s, a s (j₀ s) = x s i) :
    ∃ c : σ → ℕ, (∑ j, c j) ≤ Fintype.card S ∧
      ∀ s, AlgebraicIndependent k (Function.update (x s) i
        (∑ j : σ, (c j : k) • (if b j = v i then a s j else 0))) := by
  let T (s : S) := (x s) '' ({i}ᶜ : Set ι)
  let K (s : S) := IntermediateField.adjoin k (T s)
  let W (s : S) : Submodule k (E s) :=
    ((algebraicClosure (K s) (E s)).restrictScalars k).toSubalgebra.toSubmodule
  have hW (s : S) (z : E s) : z ∉ W s ↔ Transcendental (Algebra.adjoin k (T s)) z := by
    change z ∉ algebraicClosure (K s) (E s) ↔ _
    rw [mem_algebraicClosure_iff, IntermediateField.isAlgebraic_adjoin_iff]
    rfl
  let f (j : σ) (s : S) : E s := if b j = v i then a s j else 0
  let U (s : S) : Submodule k (∀ s, E s) := Submodule.pi {s} W
  have hU (s : S) : ∃ t : σ → k, (0 : ∀ s, E s) + ∑ j, t j • f j ∉ U s := by
    refine ⟨Pi.single (j₀ s) 1, ?_⟩
    intro ht
    have hmem := (Submodule.mem_pi.mp ht) s (Set.mem_singleton s)
    have hEval : ((0 : ∀ s, E s) + ∑ j : σ, (Pi.single (j₀ s) (1 : k) : σ → k) j • f j) s =
        x s i := by
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single (j₀ s)]
      · simp [f, hb s, h s]
      · intro j _ hj
        simp [hj]
      · simp
    rw [hEval] at hmem
    exact (hW s _).mpr ((AlgebraicIndependent.iff_transcendental_adjoin_image i).mp (hx s)).2 hmem
  obtain ⟨c, hc, hAvoid⟩ := exists_small_affine_combination_avoiding_submodules
    (0 : ∀ s, E s) f U hU
  refine ⟨c, hc, fun s => ?_⟩
  let z : E s := ∑ j : σ, (c j : k) • (if b j = v i then a s j else 0)
  have hz : z ∉ W s := by
    intro hmem
    apply hAvoid s
    apply Submodule.mem_pi.mpr
    intro s' hs'
    have hEq : s' = s := hs'
    subst s'
    simpa only [Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply, f, z]
      using hmem
  have hi := (AlgebraicIndependent.iff_transcendental_adjoin_image i).mp (hx s)
  apply (AlgebraicIndependent.iff_transcendental_adjoin_image i).mpr
  have hEq : Function.update (x s) i z '' ({i}ᶜ : Set ι) = T s :=
    Set.EqOn.image_eq (fun j hj => Function.update_of_ne hj _ _)
  rw [hEq, Function.update_self]
  refine ⟨?_, (hW s _).mp hz⟩
  convert hi.1 using 1
  funext j
  exact Function.update_of_ne j.property _ _

open Classical in
/-- For a finite family of components admitting independent coordinate
selections of the same block profile, one system of block linear forms
is independent on all components. Each row has nonnegative integer
coefficients of sum at most the number of components. -/
theorem exists_simultaneous_bounded_mixedSlice_forms
    (pick : S → ι → σ) (hPick : ∀ s i, b (pick s i) = v i)
    (hInd : ∀ s, AlgebraicIndependent k (a s ∘ pick s)) :
    ∃ c : ι → σ → ℕ, (∀ i, (∑ j, c i j) ≤ Fintype.card S) ∧
      ∀ s, AlgebraicIndependent k (fun i =>
        MvPolynomial.aeval (a s) (mixedSliceLinearForm (k := k) b v (c i) i)) := by
  have hAux (T : Finset ι) :
      ∃ c : ι → σ → ℕ, (∀ i ∈ T, (∑ j, c i j) ≤ Fintype.card S) ∧
        ∀ s, AlgebraicIndependent k (fun i =>
          if i ∈ T then MvPolynomial.aeval (a s) (mixedSliceLinearForm (k := k) b v (c i) i)
          else a s (pick s i)) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simp, fun s => by simpa [Function.comp_def] using hInd s⟩
    | insert i T hi hT =>
      obtain ⟨c, hc, hC⟩ := hT
      let x (s) (j : ι) := if j ∈ T then
        MvPolynomial.aeval (a s) (mixedSliceLinearForm (k := k) b v (c j) j)
        else a s (pick s j)
      obtain ⟨d, hd, hD⟩ := exists_small_independent_replacement E a b v x hC i
        (fun s => pick s i) (fun s => hPick s i) (fun s => by simp [x, hi])
      let c' := Function.update c i d
      refine ⟨c', ?_, fun s => ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa only [c', Function.update_self] using hd
        · simpa only [c', Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] using hc j hj
      convert hD s using 1
      funext j
      by_cases hj : j = i
      · subst j
        simp [c', aeval_mixedSliceLinearForm]
      · simp [c', hj, x]
  obtain ⟨c, hc, h⟩ := hAux Finset.univ
  exact ⟨c, fun i => hc i (Finset.mem_univ i), fun s => by simpa using h s⟩

end
end GonalityDensity

#print axioms GonalityDensity.aeval_mixedSliceLinearForm
#print axioms GonalityDensity.exists_simultaneous_bounded_mixedSlice_forms
