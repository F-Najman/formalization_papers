import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ProjModel
import TauCeti.RingTheory.Henselian.SquareClasses
import TauCeti.RingTheory.Henselian.Strict

/-!
# Weierstrass rigidity near the characteristic-three ordinary locus
-/

open WeierstrassCurve IsLocalRing

namespace NajmanSupersingular.YOneModel

universe u

variable {R : Type u} [CommRing R]

section MatchedInvariants

variable [IsLocalRing R]
variable (E F : WeierstrassCurve R) [E.IsCharNeTwoNF] [F.IsCharNeTwoNF]

private theorem a₂_residue_of_invariants
    (h3 : residue R (3 : R) = 0) (h4 : E.c₄ = F.c₄) (h6 : E.c₆ = F.c₆)
    (hUnit : IsUnit E.c₄) :
    residue R E.a₂ = residue R F.a₂ ∧ residue R E.a₂ ≠ 0 := by
  let k := ResidueField R
  let a := residue R E.a₂
  let b := residue R F.a₂
  have h3' : (3 : k) = 0 := by simpa only [map_ofNat] using h3
  have map4 (W : WeierstrassCurve R) [W.IsCharNeTwoNF] :
      residue R W.c₄ = (residue R W.a₂) ^ 2 := by
    simp only [W.c₄_of_isCharNeTwoNF, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination (5 * (residue R W.a₂) ^ 2 - 16 * residue R W.a₄) * h3'
  have map6 (W : WeierstrassCurve R) [W.IsCharNeTwoNF] :
      residue R W.c₆ = -(residue R W.a₂) ^ 3 := by
    simp only [W.c₆_of_isCharNeTwoNF, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]
    linear_combination (-21 * (residue R W.a₂) ^ 3 + 96 * residue R W.a₂ * residue R W.a₄ -
      288 * residue R W.a₆) * h3'
  have hsq : a ^ 2 = b ^ 2 := (map4 E).symm.trans ((congrArg (residue R) h4).trans (map4 F))
  have hcu : a ^ 3 = b ^ 3 := neg_injective <|
    (map6 E).symm.trans ((congrArg (residue R) h6).trans (map6 F))
  have ha : a ≠ 0 := by
    have h := (hUnit.map (residue R)).ne_zero
    rw [map4 E] at h
    exact fun ha ↦ h (by rw [show residue R E.a₂ = 0 from ha, zero_pow (by decide)])
  have hab : a ^ 2 * a = a ^ 2 * b := calc
    a ^ 2 * a = a ^ 3 := (pow_succ _ _).symm
    _ = b ^ 3 := hcu
    _ = b ^ 2 * b := pow_succ _ _
    _ = a ^ 2 * b := by rw [hsq]
  exact ⟨mul_left_cancel₀ (pow_ne_zero _ ha) hab, ha⟩

/-- Over a local ring with residue characteristic three, two ordinary completed-square
Weierstrass equations with equal invariants c₄, c₆ and Δ differ by a translation in x.
The ring can have mixed characteristic or nilpotents. -/
theorem exists_translation_of_matched_invariants_at_three
    (h2 : IsUnit (2 : R)) (h3 : residue R (3 : R) = 0)
    (h4 : E.c₄ = F.c₄) (h6 : E.c₆ = F.c₆) (hΔ : E.Δ = F.Δ)
    (hUnit : IsUnit E.c₄) :
    ∃ r : R, (⟨1, r, 0, 0⟩ : VariableChange R) • E = F := by
  obtain ⟨ha₂, ha₂ne⟩ := a₂_residue_of_invariants E F h3 h4 h6 hUnit
  have hs : IsUnit (E.a₂ + F.a₂) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_add, ← ha₂, ← two_mul]
    exact mul_ne_zero (by simpa only [map_ofNat] using (h2.map (residue R)).ne_zero) ha₂ne
  let u := hs.unit
  let r := (↑u⁻¹ : R) * (F.a₄ - E.a₄)
  have hrs : (E.a₂ + F.a₂) * r = F.a₄ - E.a₄ := by
    change (↑u : R) * ((↑u⁻¹ : R) * (F.a₄ - E.a₄)) = _
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have h4' : F.a₂ ^ 2 - E.a₂ ^ 2 = 3 * (F.a₄ - E.a₄) := by
    apply (h2.pow 4).mul_left_cancel
    rw [E.c₄_of_isCharNeTwoNF, F.c₄_of_isCharNeTwoNF] at h4
    linear_combination -h4
  have hr : 3 * r = F.a₂ - E.a₂ := by
    apply hs.mul_left_cancel
    linear_combination 3 * hrs - h4'
  let v : VariableChange R := ⟨1, r, 0, 0⟩
  let D := v • E
  have d1 : D.a₁ = 0 := by simp [D, v, variableChange_a₁]
  have d2 : D.a₂ = F.a₂ := by simp [D, v, variableChange_a₂, hr]
  have d3 : D.a₃ = 0 := by simp [D, v, variableChange_a₃]
  have d4 : D.a₄ = F.a₄ := by
    simp only [D, v, variableChange_a₄, inv_one, Units.val_one, one_pow, one_mul,
      a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, mul_zero, add_zero, sub_zero]
    linear_combination hrs + r * hr
  have : D.IsCharNeTwoNF := ⟨d1, d3⟩
  have dΔ : D.Δ = F.Δ := by
    change (v • E).Δ = F.Δ
    rw [variableChange_Δ]
    simpa only [v, inv_one, Units.val_one, one_pow, one_mul] using hΔ
  let g : R := -4 * F.a₂ ^ 3 + 18 * F.a₂ * F.a₄ - 27 * (D.a₆ + F.a₆)
  have hg : IsUnit g := by
    apply (residue_ne_zero_iff_isUnit _).mp
    have h3' : (3 : ResidueField R) = 0 := by simpa only [map_ofNat] using h3
    have h : residue R g = -(residue R F.a₂) ^ 3 := by
      simp only [g, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]
      linear_combination (-(residue R F.a₂) ^ 3 + 6 * residue R F.a₂ * residue R F.a₄ -
        9 * (residue R D.a₆ + residue R F.a₆)) * h3'
    rw [h, ← ha₂]
    exact neg_ne_zero.mpr (pow_ne_zero _ ha₂ne)
  have hd6 : D.a₆ = F.a₆ := by
    apply sub_eq_zero.mp
    apply hg.mul_left_cancel
    apply (h2.pow 4).mul_left_cancel
    rw [D.Δ_of_isCharNeTwoNF, F.Δ_of_isCharNeTwoNF, d2, d4] at dΔ
    dsimp only [g]
    linear_combination dΔ
  refine ⟨r, ?_⟩
  exact WeierstrassCurve.ext (d1.trans F.a₁_of_isCharNeTwoNF.symm) d2
    (d3.trans F.a₃_of_isCharNeTwoNF.symm) d4 hd6

omit [IsLocalRing R] in
/-- With both 2 and 3 invertible, matching ordinary invariants of completed-square
Weierstrass models also gives a translation. -/
theorem exists_translation_of_matched_invariants_of_three_isUnit
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (h4 : E.c₄ = F.c₄) (h6 : E.c₆ = F.c₆) :
    ∃ r : R, (⟨1, r, 0, 0⟩ : VariableChange R) • E = F := by
  let u := h3.unit
  let r := (↑u⁻¹ : R) * (F.a₂ - E.a₂)
  have hr : 3 * r = F.a₂ - E.a₂ := by
    change (↑u : R) * ((↑u⁻¹ : R) * (F.a₂ - E.a₂)) = _
    rw [← mul_assoc, Units.mul_inv, one_mul]
  let v : VariableChange R := ⟨1, r, 0, 0⟩
  let D := v • E
  have d1 : D.a₁ = 0 := by simp [D, v, variableChange_a₁]
  have d2 : D.a₂ = F.a₂ := by simp [D, v, variableChange_a₂, hr]
  have d3 : D.a₃ = 0 := by simp [D, v, variableChange_a₃]
  have : D.IsCharNeTwoNF := ⟨d1, d3⟩
  have d4inv : D.c₄ = F.c₄ := by
    change (v • E).c₄ = F.c₄
    rw [variableChange_c₄]
    simpa only [v, inv_one, Units.val_one, one_pow, one_mul] using h4
  have d4 : D.a₄ = F.a₄ := by
    apply ((h2.pow 4).mul h3).mul_left_cancel
    rw [D.c₄_of_isCharNeTwoNF, F.c₄_of_isCharNeTwoNF, d2] at d4inv
    linear_combination -d4inv
  have d6inv : D.c₆ = F.c₆ := by
    change (v • E).c₆ = F.c₆
    rw [variableChange_c₆]
    simpa only [v, inv_one, Units.val_one, one_pow, one_mul] using h6
  have d6 : D.a₆ = F.a₆ := by
    apply ((h2.pow 5).mul (h3.pow 3)).mul_left_cancel
    rw [D.c₆_of_isCharNeTwoNF, F.c₆_of_isCharNeTwoNF, d2, d4] at d6inv
    linear_combination -d6inv
  exact ⟨r, WeierstrassCurve.ext (d1.trans F.a₁_of_isCharNeTwoNF.symm) d2
    (d3.trans F.a₃_of_isCharNeTwoNF.symm) d4 d6⟩

end MatchedInvariants

private theorem invariants_of_j (W : WeierstrassCurve R) [W.IsElliptic] :
    W.c₄ ^ 3 = W.j * W.Δ ∧ W.c₆ ^ 2 = (W.j - 1728) * W.Δ := by
  have h : W.c₄ ^ 3 = W.j * W.Δ := by
    rw [j, ← W.coe_Δ', mul_right_comm, Units.inv_mul, one_mul]
  exact ⟨h, by linear_combination h + W.c_relation⟩

set_option maxHeartbeats 400000 in
/-- Two elliptic Weierstrass equations with the same nonexceptional j over a strictly
henselian local ring with 2 invertible are related by a change of variables.
This holds in mixed characteristic and for rings with nilpotents. -/
theorem exists_variableChange_of_j_eq_of_two_isUnit
    [TauCeti.IsStrictlyHenselianLocalRing R] (W V : WeierstrassCurve R)
    [W.IsElliptic] [V.IsElliptic] (h2 : IsUnit (2 : R))
    (hj : W.j = V.j) (hj0 : IsUnit W.j) (hj1728 : IsUnit (W.j - 1728)) :
    ∃ C : VariableChange R, C • W = V := by
  let : Invertible (2 : R) := h2.invertible
  let P := W.toCharNeTwoNF
  let Q := V.toCharNeTwoNF
  let E := P • W
  let F := Q • V
  have ej : E.j = W.j := variableChange_j W P
  have fj : F.j = V.j := variableChange_j V Q
  have e4j := (invariants_of_j E).1
  have f4j := (invariants_of_j F).1
  have e6j := (invariants_of_j E).2
  have f6j := (invariants_of_j F).2
  rw [ej] at e4j e6j
  rw [fj, ← hj] at f4j f6j
  have he4 : IsUnit E.c₄ := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp
    (e4j ▸ (hj0.mul E.isUnit_Δ))
  have hf4 : IsUnit F.c₄ := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp
    (f4j ▸ (hj0.mul F.isUnit_Δ))
  have he6 : IsUnit E.c₆ := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
    (e6j ▸ (hj1728.mul E.isUnit_Δ))
  have hf6 : IsUnit F.c₆ := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
    (f6j ▸ (hj1728.mul F.isUnit_Δ))
  let a := he4.unit / hf4.unit
  let b := he6.unit / hf6.unit
  let d := E.Δ' / F.Δ'
  have ha : a ^ 3 = d := by
    dsimp only [a, d]
    rw [div_pow, div_eq_div_iff_mul_eq_mul]
    apply Units.ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec, coe_Δ']
    rw [e4j, f4j]
    ring
  have hb : b ^ 2 = d := by
    dsimp only [b, d]
    rw [div_pow, div_eq_div_iff_mul_eq_mul]
    apply Units.ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec, coe_Δ']
    rw [e6j, f6j]
    ring
  let w := b / a
  have hw2 : w ^ 2 = a := by
    rw [show w ^ 2 = b ^ 2 / a ^ 2 by exact div_pow b a 2]
    rw [hb, ← ha, pow_succ, mul_div_cancel_left]
  have hw3 : w ^ 3 = b := by
    rw [pow_succ, hw2]
    exact mul_div_cancel a b
  have hw6 : w ^ 6 = d := by rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, hw3, hb]
  have : IsSepClosed (ResidueField R) :=
    TauCeti.IsStrictlyHenselianLocalRing.isSepClosed_residueField (S := R)
  have : NeZero (2 : ResidueField R) :=
    ⟨by simpa only [map_ofNat] using (h2.map (residue R)).ne_zero⟩
  obtain ⟨y, hy⟩ := (TauCeti.HenselianLocalRing.isSquare_iff_residue_isSquare h2 w.isUnit).mpr
    (IsSepClosed.isSquare (residue R w))
  have hyu : IsUnit y := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp <| by
    rw [pow_two, ← hy]
    exact w.isUnit
  let u := hyu.unit
  have hu : u ^ 2 = w := by
    apply Units.ext
    simpa only [u, Units.val_pow_eq_pow_val, IsUnit.unit_spec, pow_two, Units.val_mul] using hy.symm
  have hu4 : u ^ 4 = a := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hu, hw2]
  have hu6 : u ^ 6 = b := by rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, hu, hw3]
  have hu12 : u ^ 12 = d := by rw [show (12 : ℕ) = 2 * 6 by decide, pow_mul, hu, hw6]
  let B : VariableChange R := ⟨u, 0, 0, 0⟩
  let D := B • E
  have h₄ : (u⁻¹ ^ 4) * he4.unit = hf4.unit := by rw [inv_pow, hu4]; dsimp only [a]; rw [inv_div, div_mul_cancel]
  have h₆ : (u⁻¹ ^ 6) * he6.unit = hf6.unit := by rw [inv_pow, hu6]; dsimp only [b]; rw [inv_div, div_mul_cancel]
  have hΔ : (u⁻¹ ^ 12) * E.Δ' = F.Δ' := by rw [inv_pow, hu12]; dsimp only [d]; rw [inv_div, div_mul_cancel]
  have hd4 : D.c₄ = F.c₄ := by
    change (B • E).c₄ = F.c₄
    rw [variableChange_c₄]
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec] using
      congrArg Units.val h₄
  have hd6 : D.c₆ = F.c₆ := by
    change (B • E).c₆ = F.c₆
    rw [variableChange_c₆]
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec] using
      congrArg Units.val h₆
  have hdΔ : D.Δ = F.Δ := by
    change (B • E).Δ = F.Δ
    rw [variableChange_Δ]
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, coe_Δ'] using congrArg Units.val hΔ
  have : D.IsCharNeTwoNF := by
    constructor
    · simp [D, B, variableChange_a₁]
    · simp [D, B, variableChange_a₃]
  have hD : IsUnit D.c₄ := hd4.symm ▸ hf4
  have ht : ∃ r : R, (⟨1, r, 0, 0⟩ : VariableChange R) • D = F := by
    by_cases h3 : IsUnit (3 : R)
    · exact exists_translation_of_matched_invariants_of_three_isUnit D F h2 h3 hd4 hd6
    · exact exists_translation_of_matched_invariants_at_three D F h2
        ((residue_eq_zero_iff _).2 h3) hd4 hd6 hdΔ hD
  obtain ⟨r, hr⟩ := ht
  refine ⟨Q⁻¹ * (⟨1, r, 0, 0⟩ : VariableChange R) * B * P, ?_⟩
  simp only [mul_smul]
  change Q⁻¹ • ((⟨1, r, 0, 0⟩ : VariableChange R) • D) = V
  rw [hr]
  exact inv_smul_smul Q V

/-- The same-j comparison specialized to the local arithmetic test at three. -/
theorem exists_variableChange_of_j_eq_at_three
    [TauCeti.IsStrictlyHenselianLocalRing R] (W V : WeierstrassCurve R)
    [W.IsElliptic] [V.IsElliptic] (h2 : IsUnit (2 : R)) (_h3 : residue R (3 : R) = 0)
    (hj : W.j = V.j) (hj0 : IsUnit W.j) (hj1728 : IsUnit (W.j - 1728)) :
    ∃ C : VariableChange R, C • W = V :=
  exists_variableChange_of_j_eq_of_two_isUnit W V h2 hj hj0 hj1728

open CategoryTheory in
/-- The pointed projective models of the two equations are isomorphic over the strictly
henselian local base. The isomorphism preserves the identity section. -/
theorem exists_pointedProjModelIso_of_j_eq_of_two_isUnit
    [TauCeti.IsStrictlyHenselianLocalRing R] (W V : WeierstrassCurve R)
    [W.IsElliptic] [V.IsElliptic] (h2 : IsUnit (2 : R))
    (hj : W.j = V.j) (hj0 : IsUnit W.j) (hj1728 : IsUnit (W.j - 1728)) :
    Nonempty {e : V.projModel ≅ W.projModel //
      e.hom ≫ W.projModelOver = V.projModelOver ∧ V.projModelZero ≫ e.hom = W.projModelZero} := by
  obtain ⟨C, rfl⟩ := exists_variableChange_of_j_eq_of_two_isUnit W V h2 hj hj0 hj1728
  exact ⟨⟨W.projModelVariableChangeIso C, W.projModelVariableChangeIso_hom_projModelOver C,
    W.projModelZero_projModelVariableChangeIso_hom C⟩⟩

open CategoryTheory in
/-- The pointed projective comparison specialized to the local arithmetic test at three. -/
theorem exists_pointedProjModelIso_of_j_eq_at_three
    [TauCeti.IsStrictlyHenselianLocalRing R] (W V : WeierstrassCurve R)
    [W.IsElliptic] [V.IsElliptic] (h2 : IsUnit (2 : R)) (_h3 : residue R (3 : R) = 0)
    (hj : W.j = V.j) (hj0 : IsUnit W.j) (hj1728 : IsUnit (W.j - 1728)) :
    Nonempty {e : V.projModel ≅ W.projModel //
      e.hom ≫ W.projModelOver = V.projModelOver ∧ V.projModelZero ≫ e.hom = W.projModelZero} :=
  exists_pointedProjModelIso_of_j_eq_of_two_isUnit W V h2 hj hj0 hj1728

#print axioms exists_pointedProjModelIso_of_j_eq_of_two_isUnit
#print axioms exists_pointedProjModelIso_of_j_eq_at_three
#print axioms exists_variableChange_of_j_eq_at_three
#print axioms exists_translation_of_matched_invariants_at_three

end NajmanSupersingular.YOneModel
