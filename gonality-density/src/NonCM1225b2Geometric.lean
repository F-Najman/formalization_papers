import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Trace
import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.GoodPrimes
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Torsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Frobenius
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Determinant
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Galois
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Geometric non-CM of the elliptic curve 1225.b2

Check with `lake env lean /path/to/NonCM1225b2Geometric.lean` in a built Tau Ceti checkout
at commit `0f7badd622bda95ada899548faae284fd15f0cde` (Lean 4.37.0-rc1).

The final theorem, `NajmanNonCM1225b2.rationalCurve_not_hasGeometricCM`, excludes geometric
complex multiplication for the rational Weierstrass curve with coefficients
`[1, 1, 1, -8, 6]` and j-invariant `-9317`. Its proof uses the actual Frobenius
actions at 2 and 3 on the geometric five-torsion.
-/

section

/-!
# Ordinary reductions of 1225.b2 and an endomorphism specialization obstruction

Check with `lake env lean /path/to/NonCM1225b2.lean` in a built Tau Ceti checkout
at commit `0f7badd622bda95ada899548faae284fd15f0cde` (Lean 4.37.0-rc1).

The arithmetic and endomorphism-ring obstruction are checked. The final theorem
takes injective specialization on geometric endomorphism rings as a hypothesis.
-/

open WeierstrassCurve TauCeti.Isogeny

namespace NajmanNonCM1225b2

/-- The integral minimal equation of 1225.b2. -/
def integralCurve : WeierstrassCurve ℤ := ⟨1, 1, 1, -8, 6⟩

/-- The rational curve 1225.b2. -/
abbrev rationalCurve : WeierstrassCurve ℚ := integralCurve.map (Int.castRingHom ℚ)

/-- The equation of 1225.b2 reduced modulo `p`. -/
abbrev reducedCurve (p : ℕ) : WeierstrassCurve (ZMod p) :=
  integralCurve.map (Int.castRingHom (ZMod p))

theorem integralCurve_discriminant : integralCurve.Δ = -6125 := by
  norm_num [integralCurve, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]

instance : rationalCurve.IsElliptic :=
  ⟨by rw [map_Δ, integralCurve_discriminant]; norm_num⟩

theorem rationalCurve_j : rationalCurve.j = -9317 := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ', map_Δ, integralCurve_discriminant, map_c₄]
  norm_num [integralCurve, c₄, b₂, b₄]

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

instance : (reducedCurve 2).IsElliptic := ⟨by
  rw [map_Δ, integralCurve_discriminant]
  exact isUnit_iff_ne_zero.mpr (by decide)⟩

instance : (reducedCurve 3).IsElliptic := ⟨by
  rw [map_Δ, integralCurve_discriminant]
  exact isUnit_iff_ne_zero.mpr (by decide)⟩

theorem goodReduction_padic_two : (integralCurve.baseChange ℚ_[2]).HasGoodReduction ℤ_[2] := by
  apply (integralCurve.hasGoodReduction_baseChange_padic_iff ⟨2, Nat.prime_two⟩).mpr
  rw [integralCurve_discriminant]
  decide

theorem goodReduction_padic_three : (integralCurve.baseChange ℚ_[3]).HasGoodReduction ℤ_[3] := by
  apply (integralCurve.hasGoodReduction_baseChange_padic_iff ⟨3, Nat.prime_three⟩).mpr
  rw [integralCurve_discriminant]
  decide

theorem goodReductionAt_two : rationalCurve.HasGoodReductionAt ⟨2, Nat.prime_two⟩ := by
  apply integralCurve.hasGoodReductionAt_baseChange_of_not_dvd
  rw [integralCurve_discriminant]
  decide

theorem goodReductionAt_three : rationalCurve.HasGoodReductionAt ⟨3, Nat.prime_three⟩ := by
  apply integralCurve.hasGoodReductionAt_baseChange_of_not_dvd
  rw [integralCurve_discriminant]
  decide

/-- Reducing the integral equation over the p-adic integers gives the same model used in the point
count, under the canonical residue field isomorphism. -/
theorem padicReduction_map_eq (p : ℕ) [Fact p.Prime]
    [IsMinimal ℤ_[p] (integralCurve.baseChange ℚ_[p])] :
    (((integralCurve.baseChange ℚ_[p]).reduction ℤ_[p]).map
      (PadicInt.residueField (p := p)).toRingHom) = reducedCurve p := by
  rw [WeierstrassCurve.reduction, integralModel_baseChange_eq_map, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1
  exact Subsingleton.elim _ _

private def affineEquation (p : ℕ) (P : ZMod p × ZMod p) : Prop :=
  P.2 ^ 2 + P.1 * P.2 + P.2 = P.1 ^ 3 + P.1 ^ 2 - 8 * P.1 + 6

private instance (p : ℕ) : DecidablePred (affineEquation p) := fun P ↦
  inferInstanceAs (Decidable (P.2 ^ 2 + P.1 * P.2 + P.2 = P.1 ^ 3 + P.1 ^ 2 - 8 * P.1 + 6))

private theorem pointCount_eq_card_affineEquation (p : ℕ) [Fact p.Prime] :
    (reducedCurve p).pointCount = Fintype.card {P // affineEquation p P} + 1 := by
  rw [pointCount_def, Nat.card_congr (Equiv.subtypeEquivRight
    (q := affineEquation p) fun P ↦ by
      rw [Affine.equation_iff]
      simp [affineEquation, integralCurve, sub_eq_add_neg]), Nat.card_eq_fintype_card]

theorem pointCount_two : (reducedCurve 2).pointCount = 4 := by
  rw [pointCount_eq_card_affineEquation]
  decide

theorem pointCount_three : (reducedCurve 3).pointCount = 5 := by
  rw [pointCount_eq_card_affineEquation]
  decide

theorem frobeniusTrace_two : (reducedCurve 2).frobeniusTrace = -1 := by
  rw [frobeniusTrace_def, pointCount_two, Nat.card_zmod]
  norm_num

theorem frobeniusTrace_three : (reducedCurve 3).frobeniusTrace = -1 := by
  rw [frobeniusTrace_def, pointCount_three, Nat.card_zmod]
  norm_num

theorem ordinary_two : (reducedCurve 2).IsOrdinary 2 := by
  rw [isOrdinary_iff_not_dvd_frobeniusTrace, frobeniusTrace_two]
  decide

theorem ordinary_three : (reducedCurve 3).IsOrdinary 3 := by
  rw [isOrdinary_iff_not_dvd_frobeniusTrace, frobeniusTrace_three]
  decide

section Endomorphisms

open QuadraticMap

variable {K : Type*} [Field K] {W : WeierstrassCurve.Affine K} [W.IsElliptic]

private noncomputable abbrev traceEnd (f : Hom W W) : ℤ :=
  polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1

private theorem intCast_of_zsmul_eq_intCast (f : Hom W W) {n m : ℤ} (hn : n ≠ 0)
    (hm : n • f = (m : Hom W W)) : ∃ z : ℤ, (z : Hom W W) = f :=
  Hom.mem_range_of_zsmul_mem_range
    (ι := Int.castRingHom (Hom W W)) Int.cast_injective hn ⟨m, hm.symm⟩

private theorem traceZero_of_square_eq_intCast (f : Hom W W)
    (hf : ∀ n : ℤ, (n : Hom W W) ≠ f) {d : ℤ} (hfSq : f * f = (d : Hom W W)) :
    f.dual = -f := by
  have heq : traceEnd f • f = ((d + f.degree : ℤ) : Hom W W) := by
    have h := Hom.mul_self_eq_polar_smul_sub_degree f
    rw [hfSq, eq_sub_iff_add_eq] at h
    simpa only [Int.cast_add, zsmul_eq_mul, mul_one] using h.symm
  have ht : traceEnd f = 0 := by
    by_contra hn
    obtain ⟨m, hm⟩ := intCast_of_zsmul_eq_intCast f hn heq
    exact hf m hm
  rw [Hom.dual_eq_polar_smul_one_sub, show (polar _ f 1 : ℤ) = traceEnd f by rfl, ht, zero_smul,
    zero_sub]

private theorem exists_square_of_mul_traceZero {u v : Hom W W}
    (hu : u.dual = -u) (hv : v.dual = -v) (hcomm : u * v = v * u)
    {a b : ℤ} (ha : u * u = (a : Hom W W)) (hb : v * v = (b : Hom W W)) :
    ∃ t : ℤ, t ^ 2 = 4 * a * b := by
  let w := u * v
  have hw : w.dual = w := by
    change (u * v).dual = u * v
    rw [Hom.mul_def u v, Hom.dual_comp, ← Hom.mul_def, hu, hv, neg_mul_neg]
    exact hcomm.symm
  let t := traceEnd w
  use t
  have htw : (t : Hom W W) = 2 • w := by
    have hd := Hom.dual_eq_polar_smul_one_sub w
    rw [hw, eq_sub_iff_add_eq] at hd
    simpa only [two_nsmul, zsmul_eq_mul, mul_one] using hd.symm
  have hwSq : w * w = ((a * b : ℤ) : Hom W W) := by
    change (u * v) * (u * v) = _
    rw [mul_assoc u v, ← mul_assoc v u v, ← hcomm, mul_assoc u v v, ← mul_assoc u u, ha, hb,
      Int.cast_mul]
  apply (Int.cast_injective (α := Hom W W))
  rw [Int.cast_pow, _root_.sq, htw, smul_mul_smul_comm, hwSq]
  simp [mul_assoc]

private noncomputable def centeredFrobenius {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F)
    [W.IsElliptic] (L : Type*) [Field L] [Algebra F L] :
    Hom (W.baseChange L).toAffine (W.baseChange L).toAffine :=
  (2 : ℤ) • Hom.ofIsogeny (baseChangeFrobenius L W.toAffine) -
    W.frobeniusTrace • 1

private theorem traceEnd_baseChangeFrobenius {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] (L : Type*) [Field L] [Algebra F L] :
    traceEnd (Hom.ofIsogeny (baseChangeFrobenius L W.toAffine)) = W.frobeniusTrace := by
  let π := Hom.ofIsogeny (baseChangeFrobenius L W.toAffine)
  have h₁ : ((1 - π).degree : ℤ) = W.pointCount := by
    change ((1 - Hom.ofIsogeny (baseChangeFrobenius L W.toAffine)).degree : ℤ) = W.pointCount
    rw [Hom.one_def, Hom.degree_id_sub_ofIsogeny_baseChangeFrobenius_eq_pointCount]
  have h₂ : π.degree = Nat.card F := by
    change (Hom.ofIsogeny (baseChangeFrobenius L W.toAffine)).degree = Nat.card F
    rw [Hom.degree_ofIsogeny, baseChangeFrobenius_def]
    exact (degree_map _ (algebraMap F L)).trans (degree_frobeniusIsogeny _)
  rw [WeierstrassCurve.frobeniusTrace_def, ← h₁, ← h₂]
  have h₃ := (Hom.degreeForm _ _).polar_neg_left π 1
  have h₄ : (1 : Hom (W.baseChange L).toAffine (W.baseChange L).toAffine).degree = 1 :=
    Hom.degree_id _
  change traceEnd π = _
  rw [show 1 - π = -π + 1 by abel]
  simp only [traceEnd, polar, Hom.degreeForm_apply, h₄, Hom.degree_neg, Nat.cast_one] at h₃ ⊢
  omega

private theorem centeredFrobenius_dual {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F)
    [W.IsElliptic] (L : Type*) [Field L] [Algebra F L] :
    (centeredFrobenius W L).dual = -(centeredFrobenius W L) := by
  unfold centeredFrobenius
  rw [← traceEnd_baseChangeFrobenius W L]
  exact Hom.dual_two_nsmul_sub_polar_smul_one _

private theorem centeredFrobenius_square {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F)
    [W.IsElliptic] (L : Type*) [Field L] [IsSepClosed L] [Algebra F L] :
    centeredFrobenius W L * centeredFrobenius W L =
      ((W.frobeniusTrace ^ 2 - 4 * Nat.card F : ℤ) :
        Hom (W.baseChange L).toAffine (W.baseChange L).toAffine) := by
  have h := Hom.degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_eq_frobeniusTrace
    (K := L) W.toAffine 2 W.frobeniusTrace
  change ((centeredFrobenius W L).degree : ℤ) = _ at h
  rw [Hom.mul_self_eq_neg_degree_of_dual_eq_neg (centeredFrobenius_dual W L), zsmul_eq_mul,
    mul_one, ← Int.cast_neg, h]
  congr 1
  ring

private theorem no_common_square {a s t : ℤ} (ha : a ≠ 0)
    (hs : s ^ 2 = 4 * a * (-7)) (ht : t ^ 2 = 4 * a * (-11)) : False := by
  have hsn : s ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
    omega
  have hsq : IsSquare (11 / 7 : ℚ) := by
    use (t : ℚ) / s
    have hs' : (s : ℚ) ≠ 0 := by exact_mod_cast hsn
    have h : (7 : ℚ) * (t : ℚ) ^ 2 = 11 * (s : ℚ) ^ 2 := by exact_mod_cast (by linarith : 7 * t ^ 2 = 11 * s ^ 2)
    field_simp
    linear_combination -h
  exact (by norm_num : ¬IsSquare (11 / 7 : ℚ)) hsq

/-- Injective geometric endomorphism specialization at the two explicit ordinary reductions
would certify that 1225.b2 has no geometric complex multiplication. -/
theorem not_hasGeometricCM_of_specialization
    (s₂ : rationalCurve.GeometricEnd →+* (reducedCurve 2).GeometricEnd)
    (s₃ : rationalCurve.GeometricEnd →+* (reducedCurve 3).GeometricEnd)
    (hi₂ : Function.Injective s₂) (hi₃ : Function.Injective s₃) :
    ¬rationalCurve.HasGeometricCM := by
  rintro ⟨f, hf⟩
  let u : rationalCurve.GeometricEnd := (2 : ℤ) • f - traceEnd f • 1
  have hnon (n : ℤ) : (n : rationalCurve.GeometricEnd) ≠ u := by
    intro hn
    have h : (2 : ℤ) • f = ((n + traceEnd f : ℤ) : rationalCurve.GeometricEnd) := by
      have heq := hn.symm
      rw [show u = (2 : ℤ) • f - traceEnd f • 1 by rfl, sub_eq_iff_eq_add] at heq
      simpa only [Int.cast_add, zsmul_eq_mul, mul_one] using heq
    exact hf (intCast_of_zsmul_eq_intCast f (by decide) h)
  have hzero : u ≠ 0 := fun h ↦ hnon 0 (by simpa only [Int.cast_zero] using h.symm)
  have hdu : u.dual = -u := Hom.dual_two_nsmul_sub_polar_smul_one f
  let a : ℤ := -(u.degree : ℤ)
  have ha : a ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr ((u.degree_eq_zero_iff).not.mpr hzero))
  have hua : u * u = (a : rationalCurve.GeometricEnd) := by
    simp only [a, Int.cast_neg, Hom.mul_self_eq_neg_degree_of_dual_eq_neg hdu, zsmul_eq_mul, mul_one]
  let v₂ := centeredFrobenius (reducedCurve 2) (SeparableClosure (ZMod 2))
  let v₃ := centeredFrobenius (reducedCurve 3) (SeparableClosure (ZMod 3))
  have h₂ : v₂ * v₂ = (-7 : (reducedCurve 2).GeometricEnd) := by
    dsimp only [v₂]
    rw [centeredFrobenius_square, frobeniusTrace_two, Nat.card_zmod]
    norm_num
  have h₃ : v₃ * v₃ = (-11 : (reducedCurve 3).GeometricEnd) := by
    dsimp only [v₃]
    rw [centeredFrobenius_square, frobeniusTrace_three, Nat.card_zmod]
    norm_num
  have hsq₂ : s₂ u * s₂ u = (a : (reducedCurve 2).GeometricEnd) := by
    simpa only [map_mul, map_intCast] using congrArg s₂ hua
  have hsq₃ : s₃ u * s₃ u = (a : (reducedCurve 3).GeometricEnd) := by
    simpa only [map_mul, map_intCast] using congrArg s₃ hua
  have hd₂ := traceZero_of_square_eq_intCast (s₂ u)
    (fun n h ↦ hnon n (hi₂ (by simpa using h))) hsq₂
  have hd₃ := traceZero_of_square_eq_intCast (s₃ u)
    (fun n h ↦ hnon n (hi₃ (by simpa using h))) hsq₃
  have ho₂ : ((reducedCurve 2).baseChange (SeparableClosure (ZMod 2))).IsOrdinary 2 :=
    ((reducedCurve 2).isOrdinary_baseChange_iff _).mpr ordinary_two
  have ho₃ : ((reducedCurve 3).baseChange (SeparableClosure (ZMod 3))).IsOrdinary 3 :=
    ((reducedCurve 3).isOrdinary_baseChange_iff _).mpr ordinary_three
  have hc₂ : s₂ u * v₂ = v₂ * s₂ u := mul_comm_of_isOrdinary ho₂ _ _
  have hc₃ : s₃ u * v₃ = v₃ * s₃ u := mul_comm_of_isOrdinary ho₃ _ _
  obtain ⟨s, hs⟩ := exists_square_of_mul_traceZero hd₂
    (centeredFrobenius_dual _ _) hc₂ hsq₂ (b := -7) (by push_cast; exact h₂)
  obtain ⟨t, ht⟩ := exists_square_of_mul_traceZero hd₃
    (centeredFrobenius_dual _ _) hc₃ hsq₃ (b := -11) (by push_cast; exact h₃)
  exact no_common_square ha hs ht

end Endomorphisms

#print axioms not_hasGeometricCM_of_specialization

#print axioms goodReduction_padic_two
#print axioms goodReduction_padic_three
#print axioms goodReductionAt_two
#print axioms goodReductionAt_three
#print axioms padicReduction_map_eq
#print axioms rationalCurve_j
#print axioms pointCount_two
#print axioms pointCount_three
#print axioms ordinary_two
#print axioms ordinary_three

end NajmanNonCM1225b2

end

section

/-!
# A primitive endomorphism on prime torsion

In characteristic zero geometric complex multiplication forces a trace-zero endomorphism
whose action on the geometric five-torsion is nonscalar.
-/

open WeierstrassCurve TauCeti.Isogeny

namespace NajmanNonCM1225b2

section Primitive

variable {F : Type*} [Field F]
  {W : WeierstrassCurve.Affine F} [W.IsElliptic]

private noncomputable abbrev endTrace (f : Hom W W) : ℤ :=
  QuadraticMap.polar (fun g : Hom W W ↦ (g.degree : ℤ)) f 1

private noncomputable def traceMap : Hom W W →ₗ[ℤ] ℤ :=
  (Hom.degreeForm W W).polarBilin.flip 1

private theorem traceMap_apply (f : Hom W W) : traceMap f = endTrace f := by
  simp [traceMap, endTrace, QuadraticMap.polar, Hom.degreeForm_apply]

private theorem traceMap_one : traceMap (1 : Hom W W) = 2 := by
  rw [traceMap_apply, endTrace, Hom.polar_degree_self, Hom.one_def, Hom.degree_id]
  norm_num

private theorem is_intCast_of_zsmul_eq_intCast (f : Hom W W) {n m : ℤ} (hn : n ≠ 0)
    (hm : n • f = (m : Hom W W)) : ∃ z : ℤ, (z : Hom W W) = f :=
  Hom.mem_range_of_zsmul_mem_range
    (ι := Int.castRingHom (Hom W W)) Int.cast_injective hn ⟨m, hm.symm⟩

private theorem exists_nonzero_traceZero_of_exists_noninteger
    (h : ∃ f : Hom W W, f ∉ Set.range ((↑) : ℤ → Hom W W)) :
    ∃ g : Hom W W, g ≠ 0 ∧ traceMap g = 0 := by
  obtain ⟨f, hf⟩ := h
  let g := (2 : ℤ) • f - traceMap f • 1
  refine ⟨g, ?_, ?_⟩
  · intro hg
    have heq : (2 : ℤ) • f = (traceMap f : Hom W W) := by
      simpa only [g, sub_eq_zero, zsmul_eq_mul, mul_one] using hg
    exact hf (is_intCast_of_zsmul_eq_intCast f (by decide) heq)
  · change traceMap ((2 : ℤ) • f - traceMap f • 1) = 0
    rw [map_sub, map_smul, map_smul, traceMap_one, smul_eq_mul, smul_eq_mul, mul_comm 2,
      sub_self]

variable [IsSepClosed F] [DecidableEq F] [CharZero F]

/-- If an endomorphism kills the geometric `n`-torsion and `n` is invertible, the
endomorphism is divisible by `n`. -/
theorem exists_zsmul_eq_of_pointMap_eq_zero_on_torsion (f : Hom W W) {n : ℤ}
    (hn : (n : F) ≠ 0) (hf : ∀ P : W.Point, n • P = 0 → f.pointMap P = 0) :
    ∃ g : Hom W W, f = n • g := by
  classical
  rcases f.eq_zero_or_exists_ofIsogeny with rfl | ⟨φ, rfl⟩
  · exact ⟨0, (smul_zero n).symm⟩
  let hm := psiFunctionField_ne_zero W hn
  let m := mulByIntIsogeny W hm
  have hdeg : Nat.card m.ker = m.degree := card_ker_mulByIntIsogeny_eq_degree W hn
  have hker : m.ker ≤ φ.ker := by
    intro P hP
    obtain ⟨Q, rfl⟩ := (Affine.Point.equivBaseChangeSelf W).surjective P
    have hPt := (mem_ker_mulByIntIsogeny_iff W hm).mp hP
    have hQ : n • Q = 0 := (Affine.Point.equivBaseChangeSelf W).injective (by
      simpa only [map_zsmul, map_zero] using hPt)
    apply (mem_ker_iff_toPointHom_eq_zero φ Q).mpr
    rw [← Hom.pointMap_ofIsogeny_eq_toPointHom]
    exact hf Q hQ
  obtain ⟨g, hg, -⟩ := (existsUnique_comp_eq_iff_ker_le hdeg φ).mpr hker
  refine ⟨Hom.ofIsogeny g, ?_⟩
  have hcomp := congrArg Hom.ofIsogeny hg
  rw [← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.mul_def] at hcomp
  rw [← hcomp, show m = mulByIntIsogeny W hm by rfl, ofIsogeny_mulByIntIsogeny,
    ← Hom.one_def, mul_smul_comm, mul_one]

/-- A noninteger endomorphism in characteristic zero implies a trace-zero endomorphism that
does not act as any scalar on geometric five-torsion. -/
theorem exists_trace_zero_nonscalar_on_five_torsion
    (h : ∃ f : Hom W W, f ∉ Set.range ((↑) : ℤ → Hom W W)) :
    ∃ f : Hom W W, f.dual = -f ∧
      ∀ n : ℤ, ∃ P : W.Point, (5 : ℤ) • P = 0 ∧ f.pointMap P ≠ n • P := by
  classical
  have hex : ∃ d : ℕ, ∃ f : Hom W W, f ≠ 0 ∧ traceMap f = 0 ∧ f.degree = d := by
    obtain ⟨f, hf, ht⟩ := exists_nonzero_traceZero_of_exists_noninteger h
    exact ⟨f.degree, f, hf, ht, rfl⟩
  obtain ⟨f, hf, ht, hdeg⟩ := Nat.find_spec hex
  have htrace := (traceMap_apply f).symm.trans ht
  refine ⟨f, ?_, ?_⟩
  · rw [Hom.dual_eq_polar_smul_one_sub, show (QuadraticMap.polar _ f 1 : ℤ) = endTrace f by rfl,
      htrace, zero_smul, zero_sub]
  · intro n
    by_contra hn
    push Not at hn
    have hkill (P : W.Point) (hP : (5 : ℤ) • P = 0) :
        (f - (n : Hom W W)).pointMap P = 0 := by
      rw [Hom.sub_pointMap, ← zsmul_one, Hom.zsmul_pointMap, Hom.one_def,
        Hom.id_pointMap, hn P hP, sub_self]
    obtain ⟨g, hg⟩ := exists_zsmul_eq_of_pointMap_eq_zero_on_torsion
      (f - (n : Hom W W)) (n := 5) (by norm_num) hkill
    have heq : f = (n : Hom W W) + (5 : ℤ) • g := by
      rw [sub_eq_iff_eq_add] at hg
      exact hg.trans (add_comm _ _)
    have hre : (0 : ℤ) = n * 2 + 5 * traceMap g := by
      rw [← ht, heq, map_add, map_smul, ← zsmul_one, map_smul, traceMap_one,
        smul_eq_mul, smul_eq_mul]
    have hdvd : (5 : ℤ) ∣ n := by omega
    obtain ⟨n', hn'⟩ := hdvd
    let f' := (n' : Hom W W) + g
    have hfactor : f = (5 : ℤ) • f' := by
      change f = (5 : ℤ) • ((n' : Hom W W) + g)
      simp only [heq, hn', Int.cast_mul, smul_add, zsmul_eq_mul]
    have hnonzero : f' ≠ 0 := fun hzero ↦ hf (by simp [hfactor, hzero])
    have htrace' : traceMap f' = 0 := by
      rw [hfactor, map_smul, smul_eq_mul] at ht
      omega
    have hdegree' : f.degree = 25 * f'.degree := by
      rw [hfactor, Hom.degree_zsmul]
      norm_num
    have hpos : 0 < f'.degree := Nat.pos_of_ne_zero ((f'.degree_eq_zero_iff).not.mpr hnonzero)
    have hmin := Nat.find_min' hex (show ∃ x : Hom W W, x ≠ 0 ∧ traceMap x = 0 ∧
        x.degree = f'.degree from ⟨f', hnonzero, htrace', rfl⟩)
    omega

end Primitive

#print axioms exists_zsmul_eq_of_pointMap_eq_zero_on_torsion
#print axioms exists_trace_zero_nonscalar_on_five_torsion

end NajmanNonCM1225b2

end

section

/-!
# The two Frobenius squares on the five-torsion

The quadratic Frobenius identities at two and three force the common centralizer of the
squares to consist of scalar maps, provided the linear maps represent arithmetic Frobenius
on the same two-dimensional five-torsion space.
-/

namespace NajmanNonCM1225b2

section LinearAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
  (hV : Module.finrank F V = 2)

include hV in
omit [Module.Finite F V] in
private theorem ext_on_pair {A B : Module.End F V} {v w : V}
    (hv : v ≠ 0) (hw : ∀ a : F, w ≠ a • v) (he₁ : A v = B v) (he₂ : A w = B w) : A = B := by
  have hi : LinearIndependent F ![v, w] :=
    (LinearIndependent.pair_iff' hv).mpr fun a ha ↦ hw a ha.symm
  apply LinearMap.ext_on (s := Set.range ![v, w])
  · exact hi.span_eq_top_of_card_eq_finrank (by simp [hV])
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact he₁
    · exact he₂

include hV in
omit [Module.Finite F V] in
/-- In dimension two, the commuting endomorphisms common to an operator with no eigenvectors
and a nonscalar operator with an eigenvector are scalar. -/
theorem scalar_of_commutes_with_irred_and_split
    (A B U : Module.End F V) {b : F}
    (ha : ∀ (a : F) (v : V), v ≠ 0 → A v ≠ a • v)
    (hb : ∃ v : V, v ≠ 0 ∧ B v = b • v)
    (hB : B ≠ b • LinearMap.id) (hua : Commute U A) (hub : Commute U B) :
    ∃ z : F, U = z • LinearMap.id := by
  obtain ⟨v, hv, hBV⟩ := hb
  have hBU : B (U v) = b • U v := by
    calc
      B (U v) = U (B v) := DFunLike.congr_fun hub.eq.symm v
      _ = b • U v := by rw [hBV, map_smul]
  have hU : ∃ z : F, U v = z • v := by
    by_contra h
    push Not at h
    exact hB (ext_on_pair hV hv h hBV hBU)
  obtain ⟨z, hz⟩ := hU
  refine ⟨z, ext_on_pair hV hv (fun a ↦ ha a v hv) hz ?_⟩
  change U (A v) = z • A v
  calc
    U (A v) = A (U v) := DFunLike.congr_fun hua.eq v
    _ = z • A v := by rw [hz, map_smul]

end LinearAlgebra

section Five

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {V : Type*} [AddCommGroup V] [Module (ZMod 5) V] [Module.Finite (ZMod 5) V]
  (hV : Module.finrank (ZMod 5) V = 2)

private theorem five_sq_add_add_two_ne_zero (a : ZMod 5) : a ^ 2 + a + 2 ≠ 0 := by
  fin_cases a <;> decide

private theorem five_sq_add_add_three_eq_zero (a : ZMod 5) (ha : a ^ 2 + a + 3 = 0) :
    a = 1 ∨ a = 3 := by
  have h : ∀ a : ZMod 5, a ^ 2 + a + 3 = 0 → a = 1 ∨ a = 3 := by decide
  exact h a ha

include hV in
omit [Module.Finite (ZMod 5) V] in
/-- The mod-five Frobenius squares at two and three have only scalars in their common centralizer.
The constants are the Frobenius traces `-1` and determinants `2, 3`. -/
theorem common_frobenius_square_centralizer_mod_five
    (A B U : Module.End (ZMod 5) V)
    (ha : A ^ 2 + A + 2 = 0) (hb : B ^ 2 + B + 3 = 0)
    (hdet : LinearMap.det B = 3)
    (hua : Commute U (A ^ 2)) (hub : Commute U (B ^ 2)) :
    ∃ z : ZMod 5, U = z • LinearMap.id := by
  have hAe (a : ZMod 5) (v : V) (hv : v ≠ 0) : (A ^ 2) v ≠ a • v := by
    intro he
    have h0 := DFunLike.congr_fun ha v
    simp only [LinearMap.add_apply, LinearMap.zero_apply, Module.End.ofNat_apply,
      ← Nat.cast_smul_eq_nsmul (ZMod 5), Nat.cast_ofNat] at h0
    have h1 : A v = (-a - 2) • v := by
      calc
        A v = -(a • v + (2 : ZMod 5) • v) := eq_neg_iff_add_eq_zero.mpr (by
          simpa only [he, add_comm (a • v), add_assoc] using h0)
        _ = (-a - 2) • v := by simp [sub_eq_add_neg, add_smul, add_comm]
    have h2 : ((-a - 2) ^ 2 + (-a - 2) + (2 : ZMod 5)) • v = 0 := by
      have hr : (A ^ 2) v = (-a - 2) ^ 2 • v := by
        simp only [pow_two, mul_apply_eq_comp, h1, map_smul, smul_smul]
      rw [hr, h1, ← add_smul, ← add_smul] at h0
      exact h0
    exact (five_sq_add_add_two_ne_zero _ ) ((smul_eq_zero.mp h2).resolve_right hv)
  have hbpoly : (B ^ 2 - 1) * (B ^ 2 - 4) = 0 := by
    have hz5 : (5 : Module.End (ZMod 5) V) = 0 := by
      simpa only [map_ofNat, map_zero] using
        congrArg (algebraMap (ZMod 5) (Module.End (ZMod 5) V)) (show (5 : ZMod 5) = 0 by decide)
    have hz10 : (10 : Module.End (ZMod 5) V) = 0 := by
      rw [show (10 : Module.End (ZMod 5) V) = 2 * 5 by norm_num, hz5, mul_zero]
    have h : (B ^ 2 - 1) * (B ^ 2 - 4) =
        (B ^ 2 + B + 3) * (B ^ 2 - B + 3) - 10 * B ^ 2 - 5 := by
      noncomm_ring
      norm_num [zsmul_eq_mul]
    rw [h, hb, zero_mul, hz5, hz10, zero_mul, sub_zero, sub_zero]
  have hBs (b : ZMod 5) (he : B ^ 2 = b • LinearMap.id) : False := by
    have hBs' (v : V) : (B ^ 2) v = b • v := by rw [he]; rfl
    have hBsc : B = (-b - 3) • LinearMap.id := by
      ext v
      have h0 := DFunLike.congr_fun hb v
      simp only [LinearMap.add_apply, LinearMap.zero_apply, Module.End.ofNat_apply,
        ← Nat.cast_smul_eq_nsmul (ZMod 5), Nat.cast_ofNat] at h0
      change B v = (-b - 3) • v
      rw [hBs', add_comm (b • v), add_assoc] at h0
      calc
        B v = -(b • v + (3 : ZMod 5) • v) := eq_neg_iff_add_eq_zero.mpr h0
        _ = (-b - 3) • v := by simp [sub_eq_add_neg, add_smul, add_comm]
    have hnontriv : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hV]; decide)
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    let c := -b - 3
    have hc0 : c ^ 2 + c + 3 = 0 := by
      have hh := DFunLike.congr_fun hb v
      rw [hBsc] at hh
      have hm : (c ^ 2 + c + 3) • v = 0 := by
        simpa only [c, pow_two, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply,
          LinearMap.id_apply, smul_smul, ← add_smul, Module.End.ofNat_apply,
          ← Nat.cast_smul_eq_nsmul (ZMod 5), Nat.cast_ofNat, LinearMap.zero_apply] using hh
      exact (smul_eq_zero.mp hm).resolve_right hv
    have hd : c ^ 2 = 3 := by
      rw [hBsc, LinearMap.det_smul, LinearMap.det_id, mul_one, hV] at hdet
      exact hdet
    rcases five_sq_add_add_three_eq_zero c hc0 with hc | hc
    · rw [hc] at hd
      exact (by decide : (1 : ZMod 5) ^ 2 ≠ 3) hd
    · rw [hc] at hd
      exact (by decide : (3 : ZMod 5) ^ 2 ≠ 3) hd
  have hb₁ : B ^ 2 ≠ (1 : ZMod 5) • LinearMap.id := hBs 1
  have hb₄ : B ^ 2 ≠ (4 : ZMod 5) • LinearMap.id := hBs 4
  have hev : ∃ v : V, v ≠ 0 ∧ (B ^ 2) v = (1 : ZMod 5) • v := by
    have hb₄' : B ^ 2 - 4 ≠ 0 := by
      intro h
      apply hb₄
      rw [sub_eq_zero] at h
      refine h.trans ?_
      ext v
      simp only [LinearMap.smul_apply, LinearMap.id_apply, Module.End.ofNat_apply,
        ← Nat.cast_smul_eq_nsmul (ZMod 5), Nat.cast_ofNat]
    obtain ⟨v, hv⟩ : ∃ v, (B ^ 2 - 4 : Module.End (ZMod 5) V) v ≠ 0 := by
      by_contra h
      push Not at h
      exact hb₄' (LinearMap.ext h)
    refine ⟨_, hv, ?_⟩
    have h := DFunLike.congr_fun hbpoly v
    change (B ^ 2) ((B ^ 2 - 4 : Module.End (ZMod 5) V) v) -
      (B ^ 2 - 4 : Module.End (ZMod 5) V) v = 0 at h
    simpa only [sub_eq_zero, one_smul] using h
  exact scalar_of_commutes_with_irred_and_split hV (A ^ 2) (B ^ 2) U hAe hev hb₁ hua hub

end Five

#print axioms scalar_of_commutes_with_irred_and_split
#print axioms common_frobenius_square_centralizer_mod_five

end NajmanNonCM1225b2

end

section

/-!
# Galois squares centralize trace-zero endomorphisms in characteristic zero
-/

open WeierstrassCurve TauCeti.Isogeny

namespace NajmanNonCM1225b2

section Differential

variable {K : Type*} [Field K] {W : WeierstrassCurve.Affine K} [W.IsElliptic]

private noncomputable def differentialScalar (f : Hom W W) : K :=
  (f.existsUnique_pullbackDifferential_invariantDifferential_eq_smul).choose

private theorem differentialScalar_spec (f : Hom W W) :
    f.pullbackDifferential (Affine.invariantDifferential W) =
      differentialScalar f • Affine.invariantDifferential W :=
  (f.existsUnique_pullbackDifferential_invariantDifferential_eq_smul).choose_spec.1

private theorem differentialScalar_eq (f : Hom W W) {c : K}
    (hc : f.pullbackDifferential (Affine.invariantDifferential W) =
      c • Affine.invariantDifferential W) : differentialScalar f = c :=
  smul_left_injective K (Affine.invariantDifferential_ne_zero W)
    ((differentialScalar_spec f).symm.trans hc)

private noncomputable def differentialRingHom : Hom W W →+* K where
  toFun := differentialScalar
  map_zero' := differentialScalar_eq 0 (by simp)
  map_one' := differentialScalar_eq 1 (by rw [Hom.one_def, Hom.pullbackDifferential_id,
    LinearMap.id_apply, one_smul])
  map_add' f g := differentialScalar_eq _ (by
    rw [Hom.pullbackDifferential_add_invariantDifferential, differentialScalar_spec,
      differentialScalar_spec, add_smul])
  map_mul' f g := differentialScalar_eq _ (by
    rw [Hom.mul_def, Hom.pullbackDifferential_comp, LinearMap.comp_apply,
      differentialScalar_spec, map_smul, differentialScalar_spec, smul_smul])

variable [CharZero K]

private theorem differentialRingHom_injective :
    Function.Injective (differentialRingHom : Hom W W →+* K) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f h
  by_contra hf
  have he := differentialScalar_spec f
  change differentialScalar f = 0 at h
  rw [h, zero_smul] at he
  let φ := Hom.toIsogeny hf
  have hφ : Hom.ofIsogeny φ = f := Hom.ofIsogeny_toIsogeny hf
  have hsep : Algebra.IsSeparable φ.fieldPullback.fieldRange W.FunctionField := inferInstance
  exact (isSeparable_iff_pullbackDifferential_ne_zero φ).mp hsep (by
    rw [← Hom.pullbackDifferential_ofIsogeny, hφ]
    exact he)

/-- The elliptic endomorphism ring in characteristic zero is commutative because its
action on invariant differentials is faithful. -/
theorem endomorphism_mul_comm (f g : Hom W W) : f * g = g * f :=
  differentialRingHom_injective (by rw [map_mul, map_mul, mul_comm])

/-- An endomorphism whose square is scalar is fixed by the square of every ring
self-map. This applies to trace-zero endomorphisms and coefficient conjugation. -/
theorem ring_map_sq_apply_of_square_eq_intCast (σ : Hom W W →+* Hom W W)
    (f : Hom W W) {d : ℤ} (hf : f * f = (d : Hom W W)) : σ (σ f) = f := by
  have key : σ f * σ f = f * f := by rw [← map_mul, hf, map_intCast]
  have h : (σ f - f) * (σ f + f) = 0 := by
    rw [mul_add, sub_mul, sub_mul, endomorphism_mul_comm f (σ f), key]
    abel
  rcases mul_eq_zero.mp h with hs | hs
  · rw [sub_eq_zero] at hs
    rw [hs, hs]
  · rw [eq_neg_iff_add_eq_zero.mpr hs, map_neg, eq_neg_iff_add_eq_zero.mpr hs, neg_neg]

end Differential

section Galois

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]

private noncomputable def transportEnd {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    (h : E = E') : Hom E.toAffine E.toAffine →+* Hom E'.toAffine E'.toAffine := by
  cases h
  exact RingHom.id _

omit [DecidableEq K] in
private theorem transportEnd_heq {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    (h : E = E') (f : Hom E.toAffine E.toAffine) : HEq f (transportEnd h f) := by
  cases h
  rfl

variable (E : WeierstrassCurve F) [E.IsElliptic]

/-- Conjugation of geometric endomorphisms by an automorphism of their coefficient field. -/
noncomputable def endomorphismCoefficientConjugation (σ : K ≃ₐ[F] K) :
    Hom (E.baseChange K).toAffine (E.baseChange K).toAffine →+*
      Hom (E.baseChange K).toAffine (E.baseChange K).toAffine :=
  (transportEnd (E.map_baseChange σ.toAlgHom)).comp (Hom.mapRingHom σ.toRingEquiv.toRingHom)

theorem coefficientConjugation_pointMap (σ : K ≃ₐ[F] K)
    (f : Hom (E.baseChange K).toAffine (E.baseChange K).toAffine)
    (P : (E.baseChange K).toAffine.Point) :
    (endomorphismCoefficientConjugation E σ f).pointMap (Affine.Point.map σ.toAlgHom P) =
      Affine.Point.map σ.toAlgHom (f.pointMap P) := by
  let e := E.map_baseChange σ.toAlgHom
  let g := f.map σ.toRingEquiv.toRingHom
  change (transportEnd e g).pointMap (Affine.Point.map σ.toAlgHom P) = _
  simp only [Affine.Point.map_eq_cast_mapAlong]
  rw [Hom.pointMap_cast e e (transportEnd_heq e g)]
  exact congrArg _ (Hom.pointMap_map f σ.toRingEquiv.toRingHom P)

variable [CharZero K]

/-- Every arithmetic Galois square commutes on points with a geometric endomorphism
whose square is scalar. The endomorphism can be defined over the whole coefficient extension. -/
theorem pointMap_commutes_with_galois_square (σ : K ≃ₐ[F] K)
    (f : Hom (E.baseChange K).toAffine (E.baseChange K).toAffine) {d : ℤ}
    (hf : f * f = (d : Hom (E.baseChange K).toAffine (E.baseChange K).toAffine))
    (P : (E.baseChange K).toAffine.Point) :
    f.pointMap (Affine.Point.map σ.toAlgHom (Affine.Point.map σ.toAlgHom P)) =
      Affine.Point.map σ.toAlgHom (Affine.Point.map σ.toAlgHom (f.pointMap P)) := by
  let c := endomorphismCoefficientConjugation E σ
  have h : c (c f) = f := ring_map_sq_apply_of_square_eq_intCast c f hf
  rw [← h]
  change (endomorphismCoefficientConjugation E σ (endomorphismCoefficientConjugation E σ f)).pointMap
      (Affine.Point.map σ.toAlgHom (Affine.Point.map σ.toAlgHom P)) = _
  rw [coefficientConjugation_pointMap, coefficientConjugation_pointMap, h]

end Galois

#print axioms pointMap_commutes_with_galois_square
#print axioms endomorphism_mul_comm
#print axioms ring_map_sq_apply_of_square_eq_intCast

end NajmanNonCM1225b2

end

section

open WeierstrassCurve TauCeti.Isogeny

namespace NajmanNonCM1225b2

noncomputable section

section FiveTorsion

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [dec : DecidableEq K]
  (E : WeierstrassCurve F) [E.IsElliptic]

/-- The two-dimensional vector space of five-torsion on the coefficient extension. -/
abbrev fiveTorsion := AddSubgroup.torsionBy (E.baseChange K).toAffine.Point ((5 : ℕ) : ℤ)

/-- A coefficient automorphism's linear action on the elliptic five-torsion. -/
noncomputable def fiveTorsionGalois (σ : K ≃ₐ[F] K) : Module.End (ZMod 5) (fiveTorsion E (K := K)) :=
  (Multiplicative.toAdd (E.torsionGaloisAction ((5 : ℕ) : ℤ) σ)).toAddMonoidHom.toZModLinearMap 5

omit [E.IsElliptic] in
theorem fiveTorsionGalois_apply_coe (σ : K ≃ₐ[F] K) (P : fiveTorsion E (K := K)) :
    (fiveTorsionGalois E σ P : (E.baseChange K).toAffine.Point) =
      Affine.Point.map σ.toAlgHom P := by
  exact (E.torsionGaloisAction_apply_coe ((5 : ℕ) : ℤ) σ P).trans (E.pointGaloisAction_apply σ P)

variable [CharZero K] [IsSepClosed K]

theorem finrank_fiveTorsion : Module.finrank (ZMod 5) (fiveTorsion E (K := K)) = 2 := by
  have hdec : dec = Classical.decEq K := Subsingleton.elim _ _
  subst dec
  classical
  obtain ⟨e⟩ := (E.baseChange K).torsion_addEquiv_prod 5 (by norm_num)
  let e' : fiveTorsion E (K := K) ≃ₗ[ZMod 5] ZMod 5 × ZMod 5 :=
    LinearEquiv.ofBijective (e.toAddMonoidHom.toZModLinearMap 5) e.bijective
  rw [e'.finrank_eq, Module.finrank_prod, Module.finrank_self]

omit [IsSepClosed K] in
/-- A trace-zero endomorphism acts on five-torsion by a linear map centralizing every Galois
square. -/
theorem fiveTorsion_commutes_galois_square (σ : K ≃ₐ[F] K)
    (f : Hom (E.baseChange K).toAffine (E.baseChange K).toAffine) (hf : f.dual = -f) :
    Commute (f.torsionLinearMap 5) (fiveTorsionGalois E σ ^ 2) := by
  have h := Hom.mul_self_eq_neg_degree_of_dual_eq_neg hf
  simp only [zsmul_eq_mul, mul_one, ← Int.cast_neg] at h
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  simp only [pow_two, mul_apply_eq_comp, fiveTorsionGalois_apply_coe, Hom.torsionLinearMap_apply]
  exact pointMap_commutes_with_galois_square E σ f h P.val

end FiveTorsion

section Rational

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : DecidableEq (SeparableClosure ℚ) := Classical.decEq _

/-- The indicated Frobenius data on the actual geometric five-torsion of a rational elliptic
curve exclude geometric complex multiplication. -/
theorem not_hasGeometricCM_of_galois_on_five_torsion
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (σ τ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (ha : fiveTorsionGalois E σ ^ 2 + fiveTorsionGalois E σ + 2 = 0)
    (hb : fiveTorsionGalois E τ ^ 2 + fiveTorsionGalois E τ + 3 = 0)
    (hdet : LinearMap.det (fiveTorsionGalois E τ) = 3) :
    ¬E.HasGeometricCM := by
  intro hc
  obtain ⟨f, hf, hnon⟩ := exists_trace_zero_nonscalar_on_five_torsion hc
  obtain ⟨z, hz⟩ := common_frobenius_square_centralizer_mod_five
    (finrank_fiveTorsion E (K := SeparableClosure ℚ))
    (fiveTorsionGalois E σ) (fiveTorsionGalois E τ) (f.torsionLinearMap 5) ha hb hdet
    (fiveTorsion_commutes_galois_square E σ f hf) (fiveTorsion_commutes_galois_square E τ f hf)
  obtain ⟨P, hP, hne⟩ := hnon (ZMod.cast z : ℤ)
  let Q : fiveTorsion E (K := SeparableClosure ℚ) := ⟨P, hP⟩
  apply hne
  have hh := congrArg Subtype.val (DFunLike.congr_fun hz Q)
  rw [Hom.torsionLinearMap_apply, LinearMap.smul_apply, LinearMap.id_apply] at hh
  rw [← ZMod.intCast_zmod_cast z, Int.cast_smul_eq_zsmul] at hh
  exact hh

end Rational

#print axioms not_hasGeometricCM_of_galois_on_five_torsion

end

end NajmanNonCM1225b2

end

section

namespace NajmanNonCM1225b2

open WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

/-- A quadratic relation for a coefficient automorphism on five-torsion persists
on restricting the automorphism to the smaller normal field. -/
theorem fiveTorsionPolynomial_of_normalRestriction
    {F K Ω : Type*} [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra F Ω]
    [Algebra K Ω] [IsScalarTower F K Ω] [Normal F K] [DecidableEq K] [DecidableEq Ω]
    (E : WeierstrassCurve F) [E.IsElliptic] (τ : Ω ≃ₐ[F] Ω) (p : ℕ)
    (h : ∀ R : (E.baseChange Ω).toAffine.Point, (5 : ℕ) • R = 0 →
      Point.map τ.toAlgHom (Point.map τ.toAlgHom R) = -Point.map τ.toAlgHom R - p • R) :
    fiveTorsionGalois E (τ.restrictNormal K) ^ 2 +
      fiveTorsionGalois E (τ.restrictNormal K) + (p : ℕ) = 0 := by
  let i : K →ₐ[F] Ω := IsScalarTower.toAlgHom F K Ω
  let σ := τ.restrictNormal K
  have hi (x : K) : i (σ x) = τ (i x) := AlgEquiv.restrictNormal_commutes τ K x
  have he (R : (E.baseChange K).toAffine.Point) :
      Point.map i (Point.map σ.toAlgHom R) = Point.map τ.toAlgHom (Point.map i R) := by
    rw [Point.map_map, Point.map_map]
    exact congrArg (fun ψ : K →ₐ[F] Ω ↦ Point.map ψ R) (AlgHom.ext hi)
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  have hP₀ : (5 : ℕ) • P.val = 0 := AddSubgroup.torsionBy.nsmul_iff.mp P.property
  have hP : (5 : ℕ) • Point.map i P.val = 0 := by
    rw [← map_nsmul, hP₀, map_zero]
  have h' : Point.map σ.toAlgHom (Point.map σ.toAlgHom P.val) =
      -Point.map σ.toAlgHom P.val - p • P.val := by
    apply Point.map_injective i
    rw [he, he, h _ hP, map_sub, map_neg, he, map_nsmul]
  simp only [pow_two, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply,
    fiveTorsionGalois_apply_coe, natCast_apply_eq_smul, AddSubgroup.coe_add,
    AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]
  change Point.map σ.toAlgHom (Point.map σ.toAlgHom P.val) +
    Point.map σ.toAlgHom P.val + p • P.val = 0
  rw [h']
  abel

private def pointChangeEquiv {K : Type*} [Field K] [DecidableEq K]
    {A B : WeierstrassCurve K} (h : A = B) : A.toAffine.Point ≃+ B.toAffine.Point := by
  subst B
  exact AddEquiv.refl _

private theorem pointChangeEquiv_some {K : Type*} [Field K] [DecidableEq K]
    {A B : WeierstrassCurve K} (h : A = B) {x y : K}
    (hP : A.toAffine.Nonsingular x y) :
    pointChangeEquiv h (.some x y hP) = .some x y (h ▸ hP) := by
  subst B
  rfl

/-- Identifying the base-changed Weierstrass models also identifies the
pointwise Frobenius relation. -/
theorem pointPolynomial_of_baseChange
    {F L Ω : Type*} [Field F] [Field L] [Field Ω] [Algebra F L] [Algebra F Ω]
    [Algebra L Ω] [IsScalarTower F L Ω] [DecidableEq Ω]
    (E : WeierstrassCurve F) (B : WeierstrassCurve L) (hB : B = E.baseChange L)
    (τ : Ω ≃ₐ[L] Ω) (p : ℕ)
    (h : ∀ R : (B.baseChange Ω).toAffine.Point, (5 : ℕ) • R = 0 →
      Point.map τ.toAlgHom (Point.map τ.toAlgHom R) = -Point.map τ.toAlgHom R - p • R)
    (P : (E.baseChange Ω).toAffine.Point) (hP : (5 : ℕ) • P = 0) :
    Point.map (τ.restrictScalars F).toAlgHom (Point.map (τ.restrictScalars F).toAlgHom P) =
      -Point.map (τ.restrictScalars F).toAlgHom P - p • P := by
  subst B
  let e := pointChangeEquiv (E.baseChange_baseChange (A := L) Ω)
  have he (R : ((E.baseChange L).baseChange Ω).toAffine.Point) :
      Point.map (τ.restrictScalars F).toAlgHom (e R) = e (Point.map τ.toAlgHom R) := by
    dsimp only [e]
    cases R with
    | zero => simp only [← Point.zero_def, map_zero]
    | some x y h =>
      rw [Point.map_some (W' := E.baseChange L), pointChangeEquiv_some,
        pointChangeEquiv_some, Point.map_some (W' := E)]
      rfl
  obtain ⟨Q, rfl⟩ := e.surjective P
  have hQ : (5 : ℕ) • Q = 0 := e.injective (by simpa only [map_nsmul, map_zero] using hP)
  rw [he, he, h _ hQ, map_sub, map_neg, map_nsmul]

/-- The Frobenius polynomial and the action on fifth roots of unity both
restrict from a local algebraic closure to the global separable closure. -/
theorem exists_global_fiveTorsion_data_of_local
    {L Ω : Type*} [Field L] [CharZero L] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra L Ω] [DecidableEq Ω] (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (B : WeierstrassCurve L) (hB : B = E.baseChange L)
    (τ : Ω ≃ₐ[L] Ω) (p : ℕ)
    (h : ∀ R : (B.baseChange Ω).toAffine.Point, (5 : ℕ) • R = 0 →
      Point.map τ.toAlgHom (Point.map τ.toAlgHom R) = -Point.map τ.toAlgHom R - p • R)
    (hroot : ∀ ζ : Ω, ζ ^ 5 = 1 → τ ζ = ζ ^ p) :
    let _ : DecidableEq (SeparableClosure ℚ) := Classical.decEq _
    ∃ σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ,
      fiveTorsionGalois E σ ^ 2 + fiveTorsionGalois E σ + (p : ℕ) = 0 ∧
      ∀ ζ : SeparableClosure ℚ, ζ ^ 5 = 1 → σ ζ = ζ ^ p := by
  let : IsScalarTower ℚ L Ω := IsScalarTower.rat
  let i : SeparableClosure ℚ →ₐ[ℚ] Ω := IsAlgClosed.lift
  let : DecidableEq (SeparableClosure ℚ) := Classical.decEq _
  let : Algebra (SeparableClosure ℚ) Ω := i.toRingHom.toAlgebra
  let : IsScalarTower ℚ (SeparableClosure ℚ) Ω :=
    IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  let τ' := τ.restrictScalars ℚ
  let σ := τ'.restrictNormal (SeparableClosure ℚ)
  refine ⟨σ, fiveTorsionPolynomial_of_normalRestriction E τ' p
    (pointPolynomial_of_baseChange E B hB τ p h), ?_⟩
  intro ζ hζ
  have hi : i (σ ζ) = τ (i ζ) := AlgEquiv.restrictNormal_commutes τ' _ ζ
  apply i.injective
  change i (σ ζ) = i (ζ ^ p)
  rw [hi, map_pow]
  exact hroot (i ζ) (by rw [← map_pow, hζ, map_one])

#print axioms exists_global_fiveTorsion_data_of_local
#print axioms pointPolynomial_of_baseChange
#print axioms fiveTorsionPolynomial_of_normalRestriction

end

end NajmanNonCM1225b2

end

section

/-!
# Local Frobenius at two and three on the global five-torsion
-/

open TauCeti WeierstrassCurve TauCeti.Isogeny ValuativeRel

namespace NajmanNonCM1225b2

noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : DecidableEq (SeparableClosure ℚ) := Classical.decEq _

private def localResidueEquiv (p : ℕ) [Fact p.Prime] : 𝓀[ℚ_[p]] ≃+* ZMod p :=
  (IsLocalRing.ResidueField.mapEquiv (Padic.integerRingEquiv p)).trans PadicInt.residueField

theorem goodReduction_local (p : ℕ) [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ integralCurve.Δ) :
    (integralCurve.baseChange ℚ_[p]).HasGoodReduction 𝒪[ℚ_[p]] := by
  apply (hasGoodReduction_baseChange_iff_isUnit_algebraMap_Δ ..).mpr
  rw [algebraMap_int_eq]
  exact Padic.isUnit_intCast_integerRing hp

private theorem localReduction_map_eq (p : ℕ) [Fact p.Prime]
    [IsMinimal 𝒪[ℚ_[p]] (integralCurve.baseChange ℚ_[p])] :
    (((integralCurve.baseChange ℚ_[p]).reduction 𝒪[ℚ_[p]]).map
      (localResidueEquiv p).toRingHom) = reducedCurve p := by
  rw [WeierstrassCurve.reduction, integralModel_baseChange_eq_map, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1
  exact Subsingleton.elim _ _

private theorem pointCount_map_ringEquiv {F K : Type*} [Field F] [Field K] [Finite F] [Finite K]
    (W : WeierstrassCurve F) [W.IsElliptic] (e : F ≃+* K) :
    (W.map e.toRingHom).pointCount = W.pointCount := by
  classical
  rw [pointCount_eq_card_point, pointCount_eq_card_point]
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨
    Affine.Point.mapAlong_injective e.toRingHom e.injective,
    Affine.Point.mapAlong_surjective e.toRingHom e.injective e.surjective⟩)).symm

private theorem localReduction_trace (p : ℕ) [Fact p.Prime]
    (hg : (integralCurve.baseChange ℚ_[p]).HasGoodReduction 𝒪[ℚ_[p]]) :
    ((integralCurve.baseChange ℚ_[p]).reduction 𝒪[ℚ_[p]]).frobeniusTrace =
      (reducedCurve p).frobeniusTrace := by
  let W := integralCurve.baseChange ℚ_[p]
  let : W.IsMinimal 𝒪[ℚ_[p]] := hg.toIsMinimal
  have hred : (W.reduction 𝒪[ℚ_[p]]).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction 𝒪[ℚ_[p]]).mp hg
  have he := pointCount_map_ringEquiv (W.reduction 𝒪[ℚ_[p]]) (localResidueEquiv p)
  rw [localReduction_map_eq p] at he
  rw [frobeniusTrace_def, frobeniusTrace_def, ← he, Padic.natCard_residueField, Nat.card_zmod]

theorem localFrobenius_points (p : ℕ) [Fact p.Prime] (hp5 : Nat.Coprime 5 p)
    (hg : (integralCurve.baseChange ℚ_[p]).HasGoodReduction 𝒪[ℚ_[p]])
    (ht : (reducedCurve p).frobeniusTrace = -1)
    (τ : Field.absoluteGaloisGroup ℚ_[p]) (hτ : IsArithFrobeniusLift ℚ_[p] τ)
    [DecidableEq (AlgebraicClosure ℚ_[p])]
    (P : ((integralCurve.baseChange ℚ_[p]).baseChange (AlgebraicClosure ℚ_[p])).toAffine.Point)
    (hP : (5 : ℕ) • P = 0) :
    Affine.Point.map τ.toAlgHom (Affine.Point.map τ.toAlgHom P) =
      -Affine.Point.map τ.toAlgHom P - p • P := by
  let W := integralCurve.baseChange ℚ_[p]
  let : W.IsMinimal 𝒪[ℚ_[p]] := hg.toIsMinimal
  have h5 : (5 : 𝓀[ℚ_[p]]) ≠ 0 := by
    intro h
    have hdiv : p ∣ 5 := (CharP.cast_eq_zero_iff (ZMod p) p 5).mp (by
      simpa only [map_ofNat, map_zero, Nat.cast_ofNat] using congrArg (localResidueEquiv p) h)
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hp5.symm) hdiv
  have h := Affine.Point.map_map_eq_of_isArithFrobeniusLift hg hτ h5 hP
  rwa [localReduction_trace p hg, ht, neg_one_zsmul, Padic.natCard_residueField] at h

theorem determinant_fiveTorsionGalois_of_pow
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) (p : ℕ)
    (hσ : ∀ ζ : SeparableClosure ℚ, ζ ^ 5 = 1 → σ ζ = ζ ^ p) :
    LinearMap.det (fiveTorsionGalois rationalCurve σ) = (p : ZMod 5) := by
  apply det_eq_of_weilPairing_eq_smul (N := 5) (by norm_num)
  intro S T
  have h := rationalCurve.weilPairing_torsionGaloisAction 5 (by norm_num) σ S T
  change _ = (p : ZMod 5) • _
  rw [Nat.cast_smul_eq_nsmul]
  refine h.trans (Additive.toMul.injective (Subtype.val_injective (Units.val_injective ?_)))
  simp only [toMul_ofMul, restrictRootsOfUnity_coe_apply, toMul_nsmul]
  exact hσ _ ((mem_rootsOfUnity' 5 _).mp (weilPairing _ _ _ S T).toMul.property)

theorem localFrobenius_roots (p : ℕ) [Fact p.Prime] (hp5 : Nat.Coprime 5 p)
    (τ : Field.absoluteGaloisGroup ℚ_[p]) (hτ : IsArithFrobeniusLift ℚ_[p] τ)
    {ζ : AlgebraicClosure ℚ_[p]} (hζ : ζ ^ 5 = 1) :
    DFunLike.coe (F := AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) τ ζ = ζ ^ p := by
  have hchar : ringChar 𝓀[ℚ_[p]] = p := by
    let : CharP 𝓀[ℚ_[p]] p := charP_of_injective_ringHom (f := (localResidueEquiv p).symm.toRingHom)
      (localResidueEquiv p).symm.injective p
    exact ringChar.eq _ p
  have hc : Nat.Coprime 5 (ringChar 𝓀[ℚ_[p]]) := by rw [hchar]; exact hp5
  simpa only [Padic.natCard_residueField] using hτ.apply_of_pow_eq_one hc hζ

/-- The actual arithmetic Frobenius lift at a good prime supplies its characteristic polynomial
and determinant on the geometric five-torsion over the rational field. -/
theorem exists_galois_fiveTorsion_frobenius_data (p : ℕ) [Fact p.Prime] (hp5 : Nat.Coprime 5 p)
    (hΔ : ¬ (p : ℤ) ∣ integralCurve.Δ) (ht : (reducedCurve p).frobeniusTrace = -1) :
    ∃ σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ,
      fiveTorsionGalois rationalCurve σ ^ 2 + fiveTorsionGalois rationalCurve σ + (p : ℕ) = 0 ∧
      LinearMap.det (fiveTorsionGalois rationalCurve σ) = (p : ZMod 5) := by
  classical
  obtain ⟨τ, hτ⟩ := exists_isArithFrobeniusLift ℚ_[p]
  have he : integralCurve.baseChange ℚ_[p] = rationalCurve.baseChange ℚ_[p] :=
    (integralCurve.baseChange_baseChange ℚ_[p]).symm
  obtain ⟨σ, hσ, hroot⟩ := exists_global_fiveTorsion_data_of_local rationalCurve
    (integralCurve.baseChange ℚ_[p]) he τ p
    (localFrobenius_points p hp5 (goodReduction_local p hΔ) ht τ hτ)
    (fun _ hz ↦ localFrobenius_roots p hp5 τ hτ hz)
  exact ⟨σ, hσ, determinant_fiveTorsionGalois_of_pow σ p hroot⟩

/-- The curve 1225.b2 has no geometric complex multiplication. -/
theorem rationalCurve_not_hasGeometricCM : ¬ rationalCurve.HasGeometricCM := by
  obtain ⟨σ, hσ, -⟩ := exists_galois_fiveTorsion_frobenius_data 2 (by decide)
    (by rw [integralCurve_discriminant]; decide) frobeniusTrace_two
  obtain ⟨τ, hτ, hd⟩ := exists_galois_fiveTorsion_frobenius_data 3 (by decide)
    (by rw [integralCurve_discriminant]; decide) frobeniusTrace_three
  exact not_hasGeometricCM_of_galois_on_five_torsion rationalCurve σ τ hσ hτ hd

#print axioms rationalCurve_not_hasGeometricCM
#print axioms exists_galois_fiveTorsion_frobenius_data
#print axioms goodReduction_local
#print axioms localFrobenius_roots
#print axioms localFrobenius_points
#print axioms determinant_fiveTorsionGalois_of_pow

end

end NajmanNonCM1225b2

end
