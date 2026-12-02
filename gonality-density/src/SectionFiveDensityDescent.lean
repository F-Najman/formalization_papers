import SectionFiveGeneralDegree

/-! # Descent of the density estimate along all level maps -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace SectionFive
noncomputable section

/-- Finiteness of points in degrees below a fixed multiple of the modular index
descends to any divisor of the level, with the same multiple. -/
theorem density_descends_primitiveCount {M k : ℕ} (hM : 4 ≤ M) (hk : 0 < k)
    (b c : ℕ)
    (H : SporadicLifts.DensityBound (curve (M*k) (by nlinarith) ↘ Spec (.of ℚ))
      (b*primitiveCount (M*k)) c) :
    SporadicLifts.DensityBound (curve M hM ↘ Spec (.of ℚ)) (b*primitiveCount M) c := by
  let f := forgetLevel M k hM hk
  let r := Module.finrank f.functionFieldMap.hom.fieldRange (curve (M*k) (by nlinarith)).functionField
  have hR : r*primitiveCount M = primitiveCount (M*k) := forgetLevel_degree_mul_primitiveCount hM hk
  have hp := primitiveCount_pos (Nat.mul_pos (by omega : 0 < M) hk)
  have hr : r ≠ 0 := by intro he; simp [he] at hR; omega
  apply density_descends_forgetLevel hM hk r (b*primitiveCount M) c (Nat.pos_of_ne_zero hr) le_rfl
  rwa [show r*(b*primitiveCount M) = b*(r*primitiveCount M) by ac_rfl, hR]

/-- At three the estimate for even levels alone implies it for every level prime to three. -/
theorem density_at_three_of_even_levels
    (H : ∀ M (hM : 4 ≤ M), 2 ∣ M → ¬ 3 ∣ M →
      SporadicLifts.DensityBound (curve M hM ↘ Spec (.of ℚ)) (primitiveCount M) 192)
    (N : ℕ) (hN : 4 ≤ N) (h3 : ¬ 3 ∣ N) :
    SporadicLifts.DensityBound (curve N hN ↘ Spec (.of ℚ)) (primitiveCount N) 192 := by
  have h3' : ¬3 ∣ N*2 := fun h ↦ (Nat.prime_three.dvd_mul.mp h).elim h3 (by decide)
  have H' := H (N*2) (by omega) (dvd_mul_left 2 N) h3'
  simpa only [one_mul] using density_descends_primitiveCount hN (by decide : 0 < 2)
    1 192 (by simpa only [one_mul] using H')

private theorem h37 : 4 ≤ 37 := by decide

/-- The ternary density estimate implies the full-fibre assertion for a level prime to three. -/
theorem theorem14_of_ternary_density {k : ℕ} (hk : 0 < k)
    (H : SporadicLifts.DensityBound (curve (37*k) (by omega) ↘ Spec (.of ℚ))
      (primitiveCount (37*k)) 192)
    (y : curve (37*k) (by omega))
    (hc : IsClosed ({forgetLevel 37 k h37 hk y} : Set (curve 37 h37)))
    (hx : (curve 37 h37 ↘ Spec (.of ℚ)).residueDegree
      (forgetLevel 37 k h37 hk y) = 6) :
    SporadicLifts.IsSporadic (curve (37*k) (by omega) ↘ Spec (.of ℚ)) y := by
  refine proposition51_of_density (by decide : 4 ≤ 37) hk 3 ?_ y hc ?_
  · intro e he
    exact H e (by norm_num at he; omega)
  · rw [hx, primitiveCount_37]
    decide

#print axioms density_descends_primitiveCount
#print axioms density_at_three_of_even_levels
#print axioms theorem14_of_ternary_density

end
end SectionFive
