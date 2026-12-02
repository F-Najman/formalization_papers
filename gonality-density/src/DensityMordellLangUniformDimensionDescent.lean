import DensityMordellLangWeightedCutDescent

/-! # Uniform constants for arithmetic descent through bounded presentations -/

namespace GonalityDensity

/-- A proper cut can enlarge the degree and equation-count bounds. Constants
for the next cut depend on those new bounds. Choosing them recursively on the
remaining dimension gives a single separation threshold and height estimate
before the point, weights or intermediate presentations are specified. -/
theorem uniform_one_coordinate_of_bounded_dimension_descent
    {P ι W : Type*} (State : P → Type*) (mass size : ∀ p, State p → ℕ)
    (value : P → W → ι → ℝ) (difference : P → W → ℝ)
    (budget : ∀ p, State p → W → ℝ)
    (hdiff : ∀ p w, 0 ≤ difference p w) (hbudget : ∀ p s w, 0 ≤ budget p s w)
    (separated : ℕ → W → Prop)
    (hmono : ∀ {C C' w}, C ≤ C' → separated C' w → separated C w)
    (step : ∀ U : ℕ, ∃ (C V : ℕ) (A B K : ℝ), 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ K ∧
      ∀ p (s : State p) w, size p s ≤ U → separated C w →
        (∃ i, value p w i ≤ A*difference p w + B*budget p s w) ∨
          ∃ t : State p, mass p t < mass p s ∧ size p t ≤ V ∧ budget p t w ≤ K*budget p s w) :
    ∀ D U : ℕ, ∃ (C : ℕ) (A B : ℝ), 0 ≤ A ∧ 0 ≤ B ∧
      ∀ p (s : State p) w, mass p s ≤ D → size p s ≤ U → separated C w →
        ∃ i, value p w i ≤ A*difference p w + B*budget p s w := by
  intro D
  induction D with
  | zero =>
    intro U
    obtain ⟨C,V,A,B,K,hA,hB,hK,hs⟩ := step U
    refine ⟨C,A,B,hA,hB,fun p s w hd hu hw ↦ ?_⟩
    rcases hs p s w hu hw with done | ⟨t,ht,_,_⟩
    · exact done
    · omega
  | succ D ih =>
    intro U
    obtain ⟨C,V,A,B,K,hA,hB,hK,hs⟩ := step U
    obtain ⟨C',A',B',hA',hB',hr⟩ := ih V
    refine ⟨max C C',max A A',max B (B'*K),hA.trans (le_max_left ..),hB.trans (le_max_left ..),?_⟩
    intro p s w hdim hsize hsep
    rcases hs p s w hsize (hmono (le_max_left ..) hsep) with ⟨i,hi⟩ | ⟨t,hm,hu,hh⟩
    · exact ⟨i,hi.trans (add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left ..) (hdiff p w))
        (mul_le_mul_of_nonneg_right (le_max_left ..) (hbudget p s w)))⟩
    · obtain ⟨i,hi⟩ := hr p t w (by omega) hu (hmono (le_max_right ..) hsep)
      refine ⟨i,hi.trans (add_le_add
        (mul_le_mul_of_nonneg_right (le_max_right ..) (hdiff p w)) ?_)⟩
      calc
        B'*budget p t w ≤ B'*(K*budget p s w) := mul_le_mul_of_nonneg_left hh hB'
        _ = (B'*K)*budget p s w := (mul_assoc ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (hbudget p s w)

end GonalityDensity

#print axioms GonalityDensity.uniform_one_coordinate_of_bounded_dimension_descent
