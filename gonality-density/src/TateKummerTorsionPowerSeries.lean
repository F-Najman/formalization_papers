import TateKummerNormalRepresentatives
import TateLaurentSpecialization
import TateKummerRootUnits

/-!
# Points of tame Tate torsion have Kummer power-series coordinates
-/

open TauCeti Polynomial
open scoped PowerSeries LaurentSeries

namespace NajmanSupersingular.YOneModel

noncomputable section

variable {R F : Type*} [CommRing R] [Field F]

local instance : NormedField F⸨X⸩ := tateLaurentNormedField F

/-- Every nonzero point killed by the tame level on the Laurent Tate curve already has
coordinates in the Kummer power series ring. Its integral coordinates solve the actual
expanded formal equation and give back the Laurent point. -/
theorem tateKummerFormalCurve_contains_nonzero_torsion [DecidableEq F⸨X⸩]
    (f : R →+* F) (hf : Function.Injective f) (N : ℕ) [NeZero N] (hN : IsUnit (N : R))
    (ζ : Rˣ) (hζ : (cyclotomic N R).IsRoot (ζ : R))
    (P : (tateCurveAt (tateLaurentUniformizer F ^ N)
      (norm_tateLaurentUniformizer_pow_lt_one F N (NeZero.ne N))).toAffine.Point)
    (hP : N • P = 0) (hP₀ : P ≠ 0) :
    let q := tateLaurentUniformizer F ^ N
    let hq := norm_tateLaurentUniformizer_pow_lt_one F N (NeZero.ne N)
    let j := tatePowerSeriesLaurentRingHom f
    ∃ x y : R⟦X⟧, (tateKummerFormalCurve R N (NeZero.ne N)).toAffine.Equation x y ∧
      ∃ h : (tateCurveAt q hq).toAffine.Nonsingular (j x) (j y),
        P = .some (j x) (j y) h := by
  let t := tateLaurentUniformizer F
  let q := t ^ N
  let hq := norm_tateLaurentUniformizer_pow_lt_one F N (NeZero.ne N)
  let j := tatePowerSeriesLaurentRingHom f
  let g := j.comp PowerSeries.C
  let c := Units.map g.toMonoidHom ζ
  have hunit : IsUnit (N : F⸨X⸩) := by
    simpa only [map_natCast] using hN.map g
  let : NeZero (N : F⸨X⸩) := ⟨hunit.ne_zero⟩
  have hc : IsPrimitiveRoot (c : F⸨X⸩) N := by
    apply isRoot_cyclotomic_iff.mp
    rw [← map_cyclotomic N g]
    exact hζ.map g
  obtain ⟨a, b, ha, hb, hrep⟩ := tateUniformization_exists_torsion_normalRep t c hc hq P hP
  let u := c ^ b * t ^ a
  have hu : u ∉ Subgroup.zpowers q := by
    intro hu
    have hz : (u : F⸨X⸩ˣ ⧸ Subgroup.zpowers q) = 1 := (QuotientGroup.eq_one_iff _).mpr hu
    change tateUniformization q hq (u : F⸨X⸩ˣ ⧸ Subgroup.zpowers q) = P at hrep
    rw [hz, tateUniformization_one] at hrep
    exact hP₀ hrep.symm
  have hζN := ((isRoot_cyclotomic_iff_forall_isPrimitiveRoot hN).mp hζ).1
  have hζb : ((ζ ^ b : Rˣ) : R) ^ N = 1 := by
    rw [Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_comm, pow_mul, hζN, one_pow]
  have hcentral (ha₀ : a = 0) : IsUnit (1 - ((ζ ^ b : Rˣ) : R)) := by
    apply isUnit_one_sub_pow_of_cyclotomic_root hN hζ
    intro hNb
    have hb₀ := Nat.eq_zero_of_dvd_of_lt hNb hb
    apply hu
    simp [u, ha₀, hb₀]
  have hU : Units.map g.toMonoidHom (ζ ^ b) * t ^ a = u := by
    rw [map_pow]
  have hu' : Units.map g.toMonoidHom (ζ ^ b) * t ^ a ∉ Subgroup.zpowers q := by
    rwa [hU]
  obtain ⟨x, y, heq, hx, hy⟩ :=
    tateKummerFormalCurve_hasAffineCoordinates F f hf ha (ζ ^ b) hζb hcentral hu'
  refine ⟨x, y, heq, ?_⟩
  change j x = tateUniformizationX q (Units.map g.toMonoidHom (ζ ^ b) * t ^ a) at hx
  change j y = tateUniformizationY q (Units.map g.toMonoidHom (ζ ^ b) * t ^ a) at hy
  rw [hU] at hx hy
  have h := equation_tateUniformizationX_tateUniformizationY_of_notMem_zpowers q u hq hu
  have hns := WeierstrassCurve.Affine.equation_iff_nonsingular.mp h
  have he := tateUniformization_mk_of_notMem_zpowers q u hq hu
  change tateUniformization q hq (u : F⸨X⸩ˣ ⧸ Subgroup.zpowers q) = P at hrep
  rw [hrep] at he
  rw [hx, hy]
  exact ⟨hns, he⟩

#print axioms tateKummerFormalCurve_contains_nonzero_torsion

end
end NajmanSupersingular.YOneModel
