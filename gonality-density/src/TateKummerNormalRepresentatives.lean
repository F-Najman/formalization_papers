import TateKummerLaurentCoordinates
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Normal representatives for torsion on a Tate curve
-/

open TauCeti WeierstrassCurve
open scoped PowerSeries LaurentSeries Pointwise

namespace NajmanSupersingular.YOneModel

noncomputable section

private theorem exists_tateKummer_normalRep {K : Type*} [Field K] {N : ℕ} [NeZero N]
    (t u c : Kˣ) (hc : IsPrimitiveRoot (c : K) N) (k : ℤ) (hu : u ^ N = (t ^ N) ^ k) :
    ∃ a b : ℕ, a < N ∧ b < N ∧ ∃ j : ℤ, u = (c ^ b * t ^ a) * (t ^ N) ^ j := by
  let a := (k % (N : ℤ)).toNat
  let j := k / (N : ℤ)
  have hn : 0 < (N : ℤ) := by exact_mod_cast (NeZero.pos N)
  have ha : (a : ℤ) = k % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')
  have haN : a < N := by exact_mod_cast (ha.symm ▸ Int.emod_lt_of_pos k hn)
  let η := u * (t ^ k)⁻¹
  have hη : η ^ N = 1 := by
    dsimp [η]
    rw [mul_pow, inv_pow, hu, ← zpow_natCast (t ^ k), ← zpow_natCast t, ← zpow_mul,
      ← zpow_mul, mul_comm k (N : ℤ), mul_inv_cancel]
  have hηK : (η : K) ^ N = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun v : Kˣ ↦ (v : K)) hη
  obtain ⟨b, hb, hbc⟩ := hc.eq_pow_of_pow_eq_one hηK
  have hcη : c ^ b = η := by
    apply Units.ext
    exact hbc
  refine ⟨a, b, haN, hb, j, ?_⟩
  have hk : t ^ k = t ^ a * (t ^ N) ^ j := by
    rw [← zpow_natCast t a, ← zpow_natCast t N, ← zpow_mul, ← zpow_add, ha]
    congr 1
    dsimp [j]
    exact (Int.mul_ediv_add_emod k (N : ℤ)).symm.trans (add_comm _ _)
  rw [hcη, mul_assoc, ← hk]
  simp [η, mul_assoc]

/-- Every point killed by (N) has a Tate representative with Kummer exponent in ([0,N))
and root-of-unity exponent in the same range. The equality is on the actual Tate curve. -/
theorem tateUniformization_exists_torsion_normalRep {K : Type*} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [DecidableEq K] {N : ℕ} [NeZero N] (t c : Kˣ) (hc : IsPrimitiveRoot (c : K) N)
    (hq : ‖((t ^ N : Kˣ) : K)‖ < 1)
    (P : (tateCurveAt (t ^ N) hq).toAffine.Point) (hP : N • P = 0) :
    ∃ a b : ℕ, a < N ∧ b < N ∧
      tateUniformization (t ^ N) hq ((c ^ b * t ^ a : Kˣ) : Kˣ ⧸ Subgroup.zpowers (t ^ N)) = P := by
  classical
  let q := t ^ N
  let H := (tateUniformizationHom q hq).comp (QuotientGroup.mk' (Subgroup.zpowers q)).toAdditive
  obtain ⟨v, hv⟩ := (tateUniformization_bijective q hq).surjective P
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers q) v
  have hv' : H (Additive.ofMul u) = P := hv
  have hu₀ : H (Additive.ofMul (u ^ N)) = 0 := by
    change H (N • Additive.ofMul u) = 0
    rw [map_nsmul, hv', hP]
  have hu₁ : (u ^ N : Kˣ) ∈ Subgroup.zpowers q :=
    (QuotientGroup.eq_one_iff _).mp ((tateUniformization_eq_zero_iff q hq _).mp hu₀)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu₁
  obtain ⟨a, b, ha, hb, j, hj⟩ := exists_tateKummer_normalRep t u c hc k hk.symm
  refine ⟨a, b, ha, hb, ?_⟩
  have hm : (c ^ b * t ^ a * q ^ j : Kˣ) / (c ^ b * t ^ a) ∈ Subgroup.zpowers q := by
    simpa only [mul_div_cancel_left] using
      (Subgroup.mem_zpowers_iff.mpr ⟨j, rfl⟩ : q ^ j ∈ Subgroup.zpowers q)
  have hquot := QuotientGroup.eq_iff_div_mem.mpr hm
  change tateUniformization q hq ((u : Kˣ) : Kˣ ⧸ Subgroup.zpowers q) = P at hv
  rw [hj, hquot] at hv
  exact hv

/-- A primitive root of unity and a root of the period supply the full (N^2) Tate torsion
points over the specified complete extension. -/
theorem natCard_tate_torsion_of_kummer {K L : Type*} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [NormedField L] [NormedAlgebra K L] [CompleteSpace L]
    [IsUltrametricDist L] [DecidableEq L]
    (q : Kˣ) (hq : ‖(q : K)‖ < 1) (N : ℕ) [NeZero N]
    {ζ : L} (hζ : IsPrimitiveRoot ζ N) (t : Lˣ)
    (ht : t ^ N = Units.map (algebraMap K L : K →* L) q) :
    Nat.card (Submodule.torsionBy ℤ ((tateCurveAt q hq)⁄L).toAffine.Point (N : ℤ)) = N ^ 2 := by
  let exponent := (tateTorsionExponent L q hq N).toAddMonoidHom
  let inclusion := tateRootsOfUnityHom L q hq N
  have hker : exponent.ker = inclusion.range := AddSubgroup.ext fun x ↦
    (exact_tateRootsOfUnityHom_tateTorsionExponent L q hq N) x
  have hcardKer : Nat.card exponent.ker = N := by
    rw [hker]
    change Nat.card (Set.range inclusion) = N
    rw [← Nat.card_congr (Equiv.ofInjective inclusion
      (tateRootsOfUnityHom_injective L q hq N (NeZero.ne N)))]
    exact hζ.card_rootsOfUnity
  have hcardTarget : Nat.card (QuotSMulTop (N : ℤ) ℤ) = N := by
    have h : ((N : ℤ) • ⊤ : Submodule ℤ ℤ) = Ideal.span {(N : ℤ)} := by
      rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
    rw [Nat.card_congr ((Submodule.quotEquivOfEq _ _ h).toEquiv.trans
      (Int.quotientSpanEquivZMod (N : ℤ)).toEquiv), Nat.card_zmod, Int.natAbs_natCast]
  have hprod := AddSubgroup.card_ker_mul_card_of_surjective (f := exponent)
    (tateTorsionExponent_surjective L q hq N t ht)
  rw [hcardKer, hcardTarget] at hprod
  exact hprod.symm.trans (pow_two N).symm

#print axioms tateUniformization_exists_torsion_normalRep
#print axioms natCard_tate_torsion_of_kummer

end
end NajmanSupersingular.YOneModel
