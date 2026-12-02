import DensityMordellLangTensorFrameProjectiveReplacement
import DensityMordellLangBoundedDyadicPairLawsOverExtensions

open scoped BigOperators

namespace GonalityDensity

/-- Raising the pure-coordinate slices of the bounded dyadic laws to a
uniform power gives the actual power-frame vector in the generic field
up to a single nonzero projective scalar. -/
theorem tensorFrame_projective_match_of_adjacent_values
    {T L κ : Type*} [CommRing T] [Field L] (φ : T →+* L)
    {n : ℕ} (d b : ℕ) (Q : Fin n → κ → T)
    (v : Fin n → κ → L) (c : Fin n → κ)
    (z : Fin n → L) (hz : ∀ i, z i ≠ 0) (hc : ∀ i, v i (c i) ≠ 0)
    (hQ : ∀ i j, φ (Q i j) = z i * (v i j)^d)
    (C : (Fin n → κ) → T) (r : L) (hr : r ≠ 0)
    (hC : ∀ a, φ (C a) = r * ∏ i, (v i (a i))^(d*b) / (v i (c i))^(d*b)) :
    ∃ s : L, s ≠ 0 ∧ ∀ a, φ (C a) = s * φ (∏ i, (Q i (a i))^b) := by
  let t (i : Fin n) := (v i (c i))^(d*b) * (z i)^b
  have ht (i : Fin n) : t i ≠ 0 := mul_ne_zero (pow_ne_zero _ (hc i)) (pow_ne_zero _ (hz i))
  refine ⟨r * ∏ i, (t i)⁻¹, mul_ne_zero hr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    inv_ne_zero (ht i)), ?_⟩
  intro a
  rw [hC, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow, hQ, mul_pow, ← pow_mul]
  dsimp only [t]
  have hi : (z i)^b ≠ 0 := pow_ne_zero _ (hz i)
  field_simp [hi]

/-- Once a bounded dyadic-law slice is evaluated in the tensor chart, its
polynomial cross-products define exactly the geometric frame equations. -/
theorem tensorFrame_crossProducts_iff_of_adjacent_values
    {T L κ : Type*} [CommRing T] [Field L] (φ : T →+* L)
    (hφ : Function.Injective φ)
    {n : ℕ} (d b : ℕ) (Q : Fin n → κ → T)
    (v : Fin n → κ → L) (c : Fin n → κ)
    (z : Fin n → L) (hz : ∀ i, z i ≠ 0) (hc : ∀ i, v i (c i) ≠ 0)
    (hQ : ∀ i j, φ (Q i j) = z i * (v i j)^d)
    (C a : (Fin n → κ) → T) (r : L) (hr : r ≠ 0)
    (hC : ∀ a, φ (C a) = r * ∏ i, (v i (a i))^(d*b) / (v i (c i))^(d*b)) :
    (∀ i j, a i * C j = a j * C i) ↔
      (∀ i j, a i * (∏ l, (Q l (j l))^b) = a j * (∏ l, (Q l (i l))^b)) := by
  obtain ⟨s,hs,h⟩ := tensorFrame_projective_match_of_adjacent_values φ d b Q v c z hz hc hQ C r hr hC
  exact tensorFrame_crossProducts_iff_of_projective_match φ hφ a C _ s hs h

end GonalityDensity

#print axioms GonalityDensity.tensorFrame_crossProducts_iff_of_adjacent_values
