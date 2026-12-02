import ModularCanonicalThreeAgreement
import DensityAbelianTranslateSpecialization
import TateLaurentSpecialization
import TateKummerLevelCover
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Surjectivity

/-! # A rational section of the arithmetic modular curve from a Laurent Tate marking -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve
open RationalYOneCompactification SporadicIsogenyDescent
open scoped PowerSeries LaurentSeries

namespace NajmanSupersingular.YOneModel

noncomputable section

private abbrev LaurentRat := ℚ⸨X⸩
private abbrev FormalRat := ℚ⟦X⟧

local instance : NormedField LaurentRat := tateLaurentNormedField ℚ

private theorem periodRoot_orderOf (n : ℕ) (hn : 0 < n) :
    let t := tateLaurentUniformizer ℚ
    orderOf (t : LaurentRatˣ ⧸ Subgroup.zpowers (t ^ n)) = n := by
  let t := tateLaurentUniformizer ℚ
  have ht : ‖(t : LaurentRat)‖ = (2 : ℝ)⁻¹ := norm_tateLaurent_X
  apply (orderOf_eq_iff hn).2
  constructor
  · rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
  · intro m hm hm₀ h
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
    obtain ⟨z, hz⟩ := h
    have hpow : t ^ ((n : ℤ) * z) = t ^ (m : ℤ) := by
      rw [zpow_mul, zpow_natCast, zpow_natCast]
      exact hz
    have hnorm : ‖(t : LaurentRat)‖ ^ ((n : ℤ) * z) = ‖(t : LaurentRat)‖ ^ (m : ℤ) := by
      simpa only [Units.val_zpow_eq_zpow_val, norm_zpow] using
        congrArg (fun x : LaurentRatˣ ↦ ‖(x : LaurentRat)‖) hpow
    have hi : ((n : ℤ) * z) = (m : ℤ) := zpow_right_injective₀
      (show 0 < ‖(t : LaurentRat)‖ by rw [ht]; norm_num)
      (show ‖(t : LaurentRat)‖ ≠ 1 by rw [ht]; norm_num) hnorm
    have hd : n ∣ m := Int.natCast_dvd_natCast.mp ⟨z, hi.symm⟩
    exact (not_le_of_gt hm) (Nat.le_of_dvd hm₀ hd)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Laurent Tate curve with period `t^N`, marked by the class of `t`,
is a point of the actual fine modular moduli scheme over `ℚ((t))`. -/
theorem exists_tateLaurent_yOne_point (N : ℕ) (hN : 4 ≤ N) :
    Nonempty (Spec (.of LaurentRat) ⟶ UniversalTate.yOne N) := by
  classical
  let t := tateLaurentUniformizer ℚ
  let q := t ^ N
  have hn : 0 < N := by omega
  let : NeZero N := ⟨hn.ne'⟩
  let hq := norm_tateLaurentUniformizer_pow_lt_one ℚ N hn.ne'
  let W := tateCurveAt q hq
  let E := W.toEllipticCurveGeom
  let u : Additive (LaurentRatˣ ⧸ Subgroup.zpowers q) := .ofMul t
  let P := tateUniformizationEquiv q hq u
  have hP : addOrderOf P = N := by
    change addOrderOf (tateUniformizationEquiv q hq u) = N
    exact (addOrderOf_injective (tateUniformizationHom q hq)
      (tateUniformizationHom_injective q hq) (x := u)).trans (periodRoot_orderOf N hn)
  let Q := W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd P)
  have hQ : orderOf Q = N := (W.toEllipticCurveGeomPointsMulEquiv.symm.orderOf_eq _).trans hP
  have hnaive := (EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq (E := E) (P := Q)).mpr hQ
  rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt] at hnaive
  simp only [EllipticCurveGeom.isEmpty_equalizer_one_iff] at hnaive
  obtain ⟨⟨f, g⟩, _⟩ := EllipticCurveGeom.existsUnique_yOne hN hnaive.1 hnaive.2
  exact ⟨f⟩

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The proper canonical generic curve has a rational point, obtained by valuative
extension of the Laurent Tate marking followed by evaluation at zero. -/
theorem exists_densityModularThreeGeneric_rational_point (n : ℕ) :
    ∃ a : Spec (.of ℚ) ⟶ densityModularThreeGeneric n,
      a ≫ densityModularThreeGenericStructure n = 𝟙 _ := by
  let N := primeThreeLevel n
  let : NeZero N := ⟨Nat.mul_ne_zero (by decide) (pow_ne_zero _ (by decide))⟩
  let c := densityModularThreeGenericStructure n
  have : IsProper c := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback _ _).flip (densityModularThreeStructure_good n).2.1
  let s := Spec.algebraMap ℚ FormalRat
  let sη := Spec.algebraMap FormalRat LaurentRat
  let s₀ := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : FormalRat →+* ℚ))
  obtain ⟨f⟩ := exists_tateLaurent_yOne_point N (four_le_primeThreeLevel n)
  let f₀ : Spec (.of LaurentRat) ⟶ rationalYOne (level n) := prod.lift (sη ≫ s) f
  have hf₀ : f₀ ≫ rationalStructureMap (level n) = sη ≫ s := prod.lift_fst _ _
  let fη := f₀ ≫ densityModularThreeGenericOpen n
  have hfη : fη ≫ c = sη ≫ s := by
    change (f₀ ≫ densityModularThreeGenericOpen n) ≫ c = _
    rw [Category.assoc, densityModularThreeGenericOpen_comp, hf₀]
  let b := pullback.lift sη fη hfη.symm
  have hb : b ≫ pullback.fst s c = sη := pullback.lift_fst _ _ _
  obtain ⟨g, ⟨_, hg⟩, _⟩ := GonalityDensity.existsUnique_section_extension_over_dvr
    (pullback.fst s c) b hb
  refine ⟨s₀ ≫ g ≫ pullback.snd s c, ?_⟩
  change s₀ ≫ g ≫ pullback.snd s c ≫ c = _
  rw [← pullback.condition, ← Category.assoc g, hg, Category.id_comp]
  change Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : FormalRat →+* ℚ)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℚ FormalRat)) = 𝟙 _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hε : (PowerSeries.constantCoeff : FormalRat →+* ℚ).comp (algebraMap ℚ FormalRat) = RingHom.id ℚ :=
    RingHom.ext PowerSeries.constantCoeff_C
  rw [hε]
  exact Spec.map_id _

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical (X_1(37\cdot2^{n+1})) family localized at three has an actual section. -/
theorem exists_densityModularThree_section (n : ℕ) :
    ∃ a : Spec (.of modularThreeDVR) ⟶ densityModularThreeModel n,
      a ≫ densityModularThreeStructure n = 𝟙 _ := by
  obtain ⟨a, ha⟩ := exists_densityModularThreeGeneric_rational_point n
  let p := densityModularThreeStructure n
  let b := a ≫ pullback.snd densityThreeGenericBase p
  have : IsProper p := (densityModularThreeStructure_good n).2.1
  have hb : b ≫ p = densityThreeGenericBase := by
    change a ≫ pullback.snd densityThreeGenericBase p ≫ p = _
    rw [← pullback.condition, ← Category.assoc, ha, Category.id_comp]
  obtain ⟨x, ⟨_, hx⟩, _⟩ := GonalityDensity.existsUnique_section_extension_over_dvr p b hb
  exact ⟨x, hx⟩

#print axioms exists_tateLaurent_yOne_point
#print axioms exists_densityModularThreeGeneric_rational_point
#print axioms exists_densityModularThree_section

end
end NajmanSupersingular.YOneModel
