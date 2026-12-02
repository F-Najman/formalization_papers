import IsogenyClassSporadic
import IsogenyNonCM
import XOne37SexticPoint

/-!
# Pairwise distinct j-invariants for the tower in Theorem 1.5

This file assembles the compatible cyclic subgroups, their marked quotients, and
non-repetition of the j-invariant. The application to the sextic point takes
non-CM of the rational model 1225.b2 as input.
-/

namespace GonalityIsogenyClass
noncomputable section

open TauCeti TauCeti.Isogeny WeierstrassCurve
open WeierstrassCurve.Affine

/-- The cyclic quotients in a compatible 2-power tower of a non-CM curve have
pairwise distinct j-invariants, including the j-invariant of the initial curve. -/
theorem distinct_j_of_nested_twoPower_quotients
    {F : Type*} [Field F] [CharZero F] [IsSepClosed F] [DecidableEq F]
    {W : WeierstrassCurve F} [W.IsElliptic] (hW : ¬W.HasGeometricCM)
    {T : ℕ → W.toAffine.Point} {V : ℕ → WeierstrassCurve F}
    (hV : ∀ k, (V k).IsElliptic) (φ : ∀ k, Isogeny W.toAffine (V k).toAffine)
    (hstep : ∀ k, 2 • T (k + 1) = T k)
    (hdeg : ∀ k, (φ k).degree = 2 ^ (k + 1))
    (hker : ∀ k, (φ k).toPointHom.ker = AddSubgroup.zmultiples (T k)) :
    (∀ k, W.j ≠ @WeierstrassCurve.j F _ (V k) (hV k)) ∧
      Function.Injective (fun k ↦ @WeierstrassCurve.j F _ (V k) (hV k)) := by
  have hsub : Monotone (fun k ↦ AddSubgroup.zmultiples (T k)) := by
    apply monotone_nat_of_le_succ
    intro k
    apply AddSubgroup.zmultiples_le.mpr
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨2, ?_⟩
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul]
    exact hstep k
  have hpointker (k : ℕ) :
      (Hom.ofIsogeny (φ k)).pointMapHom.ker = (φ k).toPointHom.ker := by
    let := hV k
    ext S
    change (Hom.ofIsogeny (φ k)).pointMap S = 0 ↔ (φ k).toPointHom S = 0
    rw [Hom.pointMap_ofIsogeny_eq_toPointHom]
  have hcyclic (k : ℕ) : IsAddCyclic (Hom.ofIsogeny (φ k)).pointMapHom.ker := by
    let := hV k
    rw [hpointker, hker]
    exact AddSubgroup.isAddCyclic_zmultiples _
  refine ⟨?_, ?_⟩
  · intro k hj
    let := hV k
    have := hcyclic k
    have hlarge : 1 < (φ k).degree := by
      rw [hdeg]
      exact one_lt_pow₀ (by decide) (Nat.succ_ne_zero k)
    exact hW (hasGeometricCM_of_cyclic_isogeny_of_j_eq (φ k) hlarge hj)
  intro i k hj
  by_contra hne
  have hdistinct (a b : ℕ) (hab : a < b) :
      @WeierstrassCurve.j F _ (V a) (hV a) ≠ @WeierstrassCurve.j F _ (V b) (hV b) := by
    let := hV a
    let := hV b
    have hkerab : (φ a).ker ≤ (φ b).ker := by
      rw [(φ a).ker_eq_map_ker_toPointHom, (φ b).ker_eq_map_ker_toPointHom, hker, hker]
      exact AddSubgroup.map_mono (hsub hab.le)
    have hdegab : (φ a).degree < (φ b).degree := by
      rw [hdeg, hdeg]
      exact Nat.pow_lt_pow_right (by decide) (Nat.succ_lt_succ hab)
    have := hcyclic b
    exact j_ne_of_nested_cyclic_quotients (φ a) (φ b) hkerab hdegab
      (fun h ↦ hW ((hasGeometricCM_iff_of_isogeny (φ a)).mpr h))
  rcases lt_or_gt_of_ne hne with h | h
  · exact hdistinct _ _ h hj
  · exact hdistinct _ _ h hj.symm

/-- The marked quotients in the compatible 2-power tower of a non-CM curve have
pairwise distinct j-invariants. The (k)-th quotient here has degree (2^{k+1}). -/
theorem exists_distinct_marked_twoPower_quotients
    {F : Type*} [Field F] [CharZero F] [IsSepClosed F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] (P : W.toAffine.Point)
    (hP : addOrderOf P = 37) (hW : ¬W.HasGeometricCM) :
    ∃ (T : ℕ → W.toAffine.Point) (V : ℕ → WeierstrassCurve F)
      (hV : ∀ k, (V k).IsElliptic) (φ : ∀ k, Isogeny W.toAffine (V k).toAffine)
      (R : ∀ k, (V k).toAffine.Point),
      (∀ k, 2 • T (k + 1) = T k) ∧
      (∀ k, addOrderOf (T k) = 2 ^ (k + 1)) ∧
      (∀ k, (φ k).degree = 2 ^ (k + 1)) ∧
      (∀ k, (φ k).toPointHom.ker = AddSubgroup.zmultiples (T k)) ∧
      (∀ k, addOrderOf (R k) = 37 * 2 ^ (k + 1)) ∧
      (∀ k, W.j ≠ @WeierstrassCurve.j F _ (V k) (hV k)) ∧
      Function.Injective (fun k ↦ @WeierstrassCurve.j F _ (V k) (hV k)) := by
  obtain ⟨T, hT, hstep⟩ := exists_compatible_twoPowerPoints W
  have quotients (k : ℕ) := exists_marked_cyclic_quotient W hP (hT k)
  choose V hV φ R hdeg hker horder using quotients
  exact ⟨T, V, hV, φ, R, hstep, hT, hdeg, hker, horder,
    distinct_j_of_nested_twoPower_quotients hW hV φ hstep hdeg hker⟩


open XOne37Sextic

abbrev SexticClosure := SeparableClosure Sextic

/-- The base change of 1225.b2 and van Hoeij's sextic curve are isomorphic
over the separable closure, giving an isogeny of their Weierstrass models. -/
theorem sexticCurve_geometric_isogeny_from_rational_model :
    Nonempty (Isogeny (rationalCurve1225b2.map (algebraMap ℚ SexticClosure)).toAffine
      (curve.baseChange SexticClosure).toAffine) := by
  have hj : (rationalCurve1225b2.map (algebraMap ℚ SexticClosure)).j =
      (curve.baseChange SexticClosure).j := by
    change (rationalCurve1225b2.map (algebraMap ℚ SexticClosure)).j =
      (curve.map (algebraMap Sextic SexticClosure)).j
    rw [map_j, map_j, rationalCurve1225b2_j, curve_j]
    simp only [map_neg, map_ofNat]
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq _ _ hj
  exact ⟨variableChangeIsogeny C hC⟩

/-- The explicit sextic curve remains non-CM over its separable closure
provided that the rational model 1225.b2 is non-CM. -/
theorem sexticCurve_nonCM_of_rational_model (h : ¬rationalCurve1225b2.HasGeometricCM) :
    ¬(curve.baseChange SexticClosure).HasGeometricCM := by
  let : Algebra.IsAlgebraic ℚ SexticClosure := Algebra.IsAlgebraic.trans ℚ Sextic SexticClosure
  have hR : ¬(rationalCurve1225b2.map (algebraMap ℚ SexticClosure)).HasGeometricCM :=
    not_hasGeometricCM_map_of_isAlgebraic h
  obtain ⟨χ⟩ := sexticCurve_geometric_isogeny_from_rational_model
  exact fun hS ↦ hR ((hasGeometricCM_iff_of_isogeny χ).mpr hS)

/-- The marked point of order 37 on the explicit sextic model, extended to its
separable closure. -/
noncomputable def sexticGeometricPoint [DecidableEq Sextic] [DecidableEq SexticClosure] :
    (curve.baseChange SexticClosure).toAffine.Point :=
  Point.map (Algebra.ofId Sextic SexticClosure) (Point.equivBaseChangeSelf curve.toAffine point)

theorem sexticGeometricPoint_order [DecidableEq SexticClosure] :
    addOrderOf (@sexticGeometricPoint (Classical.decEq Sextic) _) = 37 := by
  let : DecidableEq Sextic := Classical.decEq Sextic
  unfold sexticGeometricPoint
  rw [addOrderOf_injective _ (Point.map_injective (Algebra.ofId Sextic SexticClosure)),
    AddEquiv.addOrderOf_eq]
  exact point_order

local instance : DecidableEq Sextic := Classical.decEq Sextic
local instance : DecidableEq SexticClosure := Classical.decEq SexticClosure

/-- Applied to the explicit degree-six point, non-CM of 1225.b2 gives the
geometric marked tower of Theorem 1.5 with no repeated j-invariants. -/
theorem exists_distinct_marked_sextic_quotients (h : ¬rationalCurve1225b2.HasGeometricCM) :
    let W := curve.baseChange SexticClosure
    ∃ (T : ℕ → W.toAffine.Point) (V : ℕ → WeierstrassCurve SexticClosure)
      (hV : ∀ k, (V k).IsElliptic) (φ : ∀ k, Isogeny W.toAffine (V k).toAffine)
      (R : ∀ k, (V k).toAffine.Point),
      (∀ k, 2 • T (k + 1) = T k) ∧
      (∀ k, addOrderOf (T k) = 2 ^ (k + 1)) ∧
      (∀ k, (φ k).degree = 2 ^ (k + 1)) ∧
      (∀ k, (φ k).toPointHom.ker = AddSubgroup.zmultiples (T k)) ∧
      (∀ k, addOrderOf (R k) = 37 * 2 ^ (k + 1)) ∧
      (∀ k, W.j ≠ @WeierstrassCurve.j SexticClosure _ (V k) (hV k)) ∧
      Function.Injective (fun k ↦ @WeierstrassCurve.j SexticClosure _ (V k) (hV k)) :=
  exists_distinct_marked_twoPower_quotients _ sexticGeometricPoint sexticGeometricPoint_order
    (sexticCurve_nonCM_of_rational_model h)

#print axioms exists_distinct_marked_sextic_quotients
#print axioms distinct_j_of_nested_twoPower_quotients
#print axioms exists_distinct_marked_twoPower_quotients
#print axioms sexticCurve_nonCM_of_rational_model
#print axioms sexticGeometricPoint_order

end

end GonalityIsogenyClass
