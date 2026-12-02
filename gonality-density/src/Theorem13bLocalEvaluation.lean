import Theorem13bLocalWeierstrass
import TauCeti.RingTheory.MvPowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.AdicComplete

/-! # Evaluation of a formal power series at an element of an adic ideal -/

open PowerSeries IsLocalRing
open scoped PowerSeries
namespace Theorem13
noncomputable section

/-- Two formal power series evaluations agree if they agree on the coefficient
ring and on the image of the variable in an adic ideal of a Hausdorff ring. -/
theorem powerSeriesHom_ext_adic {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal S) [IsHausdorff I S] (f g : R⟦X⟧ →+* S)
    (hc : ∀ a : R, f (C a) = g (C a)) (hx : f X = g X) (hI : f X ∈ I) : f = g := by
  have hp (p : Polynomial R) : f (p : R⟦X⟧) = g (p : R⟦X⟧) := by
    have e := Polynomial.ringHom_ext (f := f.comp Polynomial.coeToPowerSeries.ringHom)
      (g := g.comp Polynomial.coeToPowerSeries.ringHom)
      (fun r ↦ by simpa using hc r) (by simpa using hx)
    exact RingHom.congr_fun e p
  ext s
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
  rw [s.eq_X_pow_mul_shift_add_trunc n]
  simp only [map_add, map_mul, map_pow, hp, ← hx, add_sub_add_right_eq_sub, ← mul_sub]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hI _)

/-- Evaluation at a point of an adic ideal, allowing a nonzero constant
coefficient in the point. -/
theorem exists_powerSeriesHom_adic {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal S) [IsAdicComplete I S] (s : R →+* S) (x : S) (hx : x ∈ I) :
    ∃ f : R⟦X⟧ →+* S, f.comp C = s ∧ f X = x := by
  let : WithIdeal S := ⟨I⟩
  let : UniformSpace R := ⊥
  have hI : IsAdic I := rfl
  obtain ⟨_, _⟩ := hI.isAdicComplete_iff.mp ‹_›
  let a : Unit → S := fun _ ↦ x
  have hs : Continuous s := continuous_of_discreteTopology
  have ha : MvPowerSeries.HasEval a := MvPowerSeries.hasEval_of_mem hI fun _ ↦ hx
  refine ⟨MvPowerSeries.eval₂Hom hs ha, ?_, ?_⟩
  · ext r
    simp [C, MvPowerSeries.coe_eval₂Hom]
  · change MvPowerSeries.eval₂Hom hs ha (MvPowerSeries.X ()) = x
    simp [MvPowerSeries.coe_eval₂Hom, a]

end
#print axioms powerSeriesHom_ext_adic
#print axioms exists_powerSeriesHom_adic
end Theorem13
