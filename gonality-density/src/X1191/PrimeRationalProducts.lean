import X1191.PrimeMarkedFourierDescent
import X1191.PrimeRationalUnitCriterion
import X1191.PrimeProductLaurent

/-! Admissible Siegel products give global units over the rationals. -/

open AlgebraicGeometry TauCeti TauCeti.RiemannSurface Subgroup.CompactifiedQuotient
open _root_.UpperHalfPlane

namespace X1191.PrimeRationalProducts
open PrimeProduct PrimeSiegelOrders PrimeArithmeticPeriod

noncomputable section

variable (p : ℕ) [Fact p.Prime] [Fact (4 ≤ p)] [Algebra ℚ (PeriodField p)] (hp : 5 ≤ p)

/-- A meromorphic representative of an admissible product is the period pullback of a
global regular unit on the fine rational modular curve. -/
theorem exists_unit (e : Idx p → ℤ) (s : ℤ) (ha : Admissible p e s)
    (G : PeriodField p)
    (hG : ∀ τ : ℍ, G (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ)) :
    ∃ u : Γ(PrimeModuli.Y p, ⊤)ˣ, analyticUnit p hp u = G := by
  obtain ⟨f, hf⟩ := (PrimeMarkedFourierDescent.mem_range_iff p G).mpr
    (PrimeProductLaurent.rational_coefficients hp e s ha G hG)
  have hval (τ : ℍ) : ∃ z : ℂ, z ≠ 0 ∧ embedding p f
      (ofQuotient (Quotient.mk _ τ)) = (z : OnePoint ℂ) := by
    rw [hf]
    exact ⟨_, product_ne_zero hp e τ, hG τ⟩
  obtain ⟨u, hu⟩ := PrimeRationalUnitCriterion.exists_unit p hp f hval
  refine ⟨u, ?_⟩
  change embedding p ((PrimeModuliComparison.equiv p hp).symm
    ((PrimeModuli.Y p).germToFunctionField ⊤ u.val)) = G
  rw [hu, AlgEquiv.symm_apply_apply, hf]

include hp in
/-- Every admissible prime-level product occurs as the period values of a global rational unit. -/
theorem period_values (e : Idx p → ℤ) (s : ℤ) (ha : Admissible p e s) :
    ∃ u : Γ(PrimeModuli.Y p, ⊤)ˣ, ∀ τ : ℍ,
      PrimeModuliTate.evaluate p u.val (ModularGroup.S • τ) = product p e τ := by
  obtain ⟨G, hG⟩ := PrimeProduct.exists_meromorphic (by omega : p ≠ 2) e s ha
  obtain ⟨u, hu⟩ := exists_unit p hp e s ha G hG
  refine ⟨u, fun τ ↦ OnePoint.coe_injective ?_⟩
  have h := regular_value p hp u.val τ
  change analyticUnit p hp u _ = _ at h
  rw [hu, hG] at h
  exact h.symm

#print axioms period_values

end
end X1191.PrimeRationalProducts
