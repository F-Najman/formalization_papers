import SectionFiveGoodPrimeSpecialSmooth
import ModularCanonicalGoodReduction

/-! # Good reduction from regularity above j-infinity -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry NajmanSupersingular.YOneModel

namespace SectionFive.GoodPrime

noncomputable section

variable (p : ℕ) [Fact p.Prime] (N : ℕ) [NeZero N] (hp : ¬ p ∣ N)

theorem level_nonzero_residue (m : ℕ) (h : ¬ p ∣ m) : (m : ZMod p) ≠ 0 :=
  fun hz ↦ h ((ZMod.natCast_eq_zero_iff m p).mp hz)

set_option backward.isDefEq.respectTransparency false in
/-- If the finite j-chart is the fine moduli scheme, regularity above j-infinity gives
good reduction of the actual arithmetic normalization at the given prime. -/
theorem model_good_of_infinity_regular_of_affine_finite (hN : 4 ≤ N)
    [IsFinite (primeToLevelModularAffineJMap N)]
    (hInfinity :
      letI := modularJLineCoefficientAlgebra N (ZMod p) (level_nonzero_residue p N hp)
      ∀ y : canonicalJLineModelOverField N (ZMod p),
        canonicalJLineMapOverField N (ZMod p) y ∈ Set.range (projectiveLine.infinitySection (ZMod p)) →
        IsRegularLocalRing ((canonicalJLineModelOverField N (ZMod p)).presheaf.stalk y)) :
    SmoothOfRelativeDimension 1 (modelStructure p N hp) ∧
      IsProper (modelStructure p N hp) ∧ GeometricallyIntegral (modelStructure p N hp) := by
  apply model_good_of_special_smooth p N hp hN
  apply special_smooth_of_boundary_regular p N hp hN
  let k := ZMod p
  let hk := level_nonzero_residue p N hp
  let _ := modularJLineCoefficientAlgebra N k hk
  let e := fieldFibreIso p N hp (reduction p) hk
  let f := canonicalJLineModelOverField_iso_fiber N k hk
  intro x hx
  have hx' : e.hom x ∉ Set.range (openToModularJLineFiber N k hk) := by
    rintro ⟨y, hy⟩
    apply hx
    refine ⟨y, ?_⟩
    change e.inv (openToModularJLineFiber N k hk y) = x
    rw [hy, ← Scheme.Hom.comp_apply, e.hom_inv_id]
    rfl
  have h := modularJLineFiber_boundary_above_infinity_of_finite N k hk (e.hom x) hx'
  have hReg := hInfinity (f.inv (e.hom x)) h
  have hReg' := (isRegularLocalRing_stalk_iff_of_isOpenImmersion f.inv (e.hom x)).mp hReg
  exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion e.hom x).mp hReg'

#print axioms model_good_of_infinity_regular_of_affine_finite

end
end SectionFive.GoodPrime
