import Theorem13bCuspArithmeticCharts
import Theorem12ArithmeticFullStrictHensel
import TauCeti.RingTheory.Henselian.Basic

/-! Primitive cyclotomic coefficients in the strict henselization of the good-prime DVR. -/

open TauCeti Polynomial IsLocalRing
open SectionFive.GoodPrime TheoremTwelve.ArithmeticFull
open NajmanSupersingular.YOneModel

namespace Theorem13
noncomputable section

variable (p : ℕ) [Fact p.Prime] (N : ℕ) [NeZero N] (hg : ¬ p ∣ N)

local notation "R" => StrictDVR p

/-- The arithmetic prime-to-level algebra on the strict henselization. -/
abbrev strictTateCoefficientAlgebra : Algebra (PrimeToLevelRing N) R :=
  ((algebraMap (DVR p) R).comp (coefficientMap p N hg)).toAlgebra

include hg in
/-- The strict arithmetic coefficient DVR contains a root of the level cyclotomic polynomial. -/
theorem strictDVR_exists_cyclotomic_root :
    ∃ ζ : Rˣ, (cyclotomic N R).IsRoot (ζ : R) := by
  let k := ResidueField R
  let f := cyclotomic N R
  let a := residue R
  have hn := strictDVR_levelUnit p N hg
  have hn' : NeZero (N : k) := ⟨by simpa only [map_natCast] using (hn.map a).ne_zero⟩
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (cyclotomic N k)
    (degree_cyclotomic_pos N k (NeZero.pos N)).ne'
  obtain ⟨x, hx⟩ := residue_surjective («R» := R) b
  have hm : f.map a = cyclotomic N k := map_cyclotomic N a
  have hroot : f.eval x ∈ maximalIdeal R := by
    apply (residue_eq_zero_iff _).mp
    rw [← eval_map_apply, hm, hx]
    exact hb
  have hder : IsUnit (Ideal.Quotient.mk (maximalIdeal R) (f.derivative.eval x)) := by
    change IsUnit (a (f.derivative.eval x))
    rw [← eval_map_apply, ← derivative_map, hm, hx]
    apply isUnit_iff_ne_zero.mpr
    simpa only [eval₂_id] using
      (separable_cyclotomic N k).eval₂_derivative_ne_zero (RingHom.id k)
        (by simpa only [eval₂_id, Polynomial.IsRoot] using hb)
  obtain ⟨r, hr, -⟩ := f.exists_isRoot_sub_mem hroot hder
  have hprim := (isRoot_cyclotomic_iff_forall_isPrimitiveRoot hn).mp hr
  exact ⟨(rootsOfUnity.mkOfPowEq r hprim.1 : Rˣ), by
    simpa only [rootsOfUnity.coe_mkOfPowEq] using hr⟩

#print axioms strictDVR_exists_cyclotomic_root

end
end Theorem13
