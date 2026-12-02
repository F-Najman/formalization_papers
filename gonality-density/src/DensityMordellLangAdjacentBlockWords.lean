import DensityMordellLangWeightedFactorExternal

open scoped BigOperators

namespace GonalityDensity

variable {α R : Type*} {n : ℕ}

/-- The word in one factor combines its two adjacent contributions,
with only one contribution at either endpoint. -/
def adjacentBlockWord (a b : Fin n → List α) (i : Fin (n+1)) : List α :=
  (if h : i = 0 then [] else a (i.pred h)) ++
    (if h : i.val < n then b (i.castLT h) else [])

theorem length_adjacentBlockWord (a b : Fin n → List α) (d : Fin (n+1) → ℕ)
    (ha : ∀ i, (a i).length = d i.succ) (hb : ∀ i, (b i).length = d i.castSucc)
    (i : Fin (n+1)) : (adjacentBlockWord a b i).length = adjacentFactorMultiplicity i * d i := by
  unfold adjacentBlockWord adjacentFactorMultiplicity
  rw [List.length_append, Nat.add_mul]
  congr 1
  · by_cases hi : i = 0
    · subst i
      simp
    · have hp : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
      simp [hi, hp, ha, Fin.succ_pred]
  · by_cases hi : i.val < n
    · simp [hi, hb]
    · simp [hi]

/-- Regrouping the original coordinate words by block preserves their
common evaluation in a commutative receiver. -/
theorem prod_adjacentBlockWord [CommMonoid R] (x : Fin (n+1) → α → R)
    (a b : Fin n → List α) :
    (∏ i : Fin n, ((a i).map (x i.succ)).prod * ((b i).map (x i.castSucc)).prod) =
      ∏ i : Fin (n+1), ((adjacentBlockWord a b i).map (x i)).prod := by
  let L (i : Fin (n+1)) := if h : i = 0 then ([] : List α) else a (i.pred h)
  let H (i : Fin (n+1)) := if h : i.val < n then b (i.castLT h) else ([] : List α)
  have hL : (∏ i : Fin (n+1), ((L i).map (x i)).prod) =
      ∏ i : Fin n, ((a i).map (x i.succ)).prod := by
    rw [Fin.prod_univ_succ]
    simp [L]
  have hH : (∏ i : Fin (n+1), ((H i).map (x i)).prod) =
      ∏ i : Fin n, ((b i).map (x i.castSucc)).prod := by
    rw [Fin.prod_univ_castSucc]
    simp [H, Fin.is_lt]
  simp only [adjacentBlockWord, List.map_append, List.prod_append]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  exact congrArg₂ (· * ·) hL.symm hH.symm

/-- Concatenating the contributions from all repeated frame factors
preserves the sum of their word lengths. -/
theorem length_flatten_ofFn_adjacentBlockWord {p : ℕ} (a b : Fin p → Fin n → List α)
    (d : Fin (n+1) → ℕ)
    (ha : ∀ t i, (a t i).length = d i.succ) (hb : ∀ t i, (b t i).length = d i.castSucc)
    (i : Fin (n+1)) :
    ((List.ofFn (fun t => adjacentBlockWord (a t) (b t) i)).flatten).length =
      p * (adjacentFactorMultiplicity i * d i) := by
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  simp [length_adjacentBlockWord _ _ d (ha _) (hb _)]

end GonalityDensity

#print axioms GonalityDensity.prod_adjacentBlockWord
#print axioms GonalityDensity.length_flatten_ofFn_adjacentBlockWord
