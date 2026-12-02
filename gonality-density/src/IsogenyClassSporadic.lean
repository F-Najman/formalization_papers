import Mathlib.FieldTheory.Galois.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Torsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Surjective
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# Cyclic isogenies and sporadic points in a fixed isogeny class

The elliptic group and isogeny arguments in Section 6 of Filip Najman's
*Lower bounds for the gonality and the minimum density degree of modular curves*.
The arithmetic identifications of the level-37 input and the density bound are separate.

Check with `lake env lean /path/to/IsogenyClassSporadic.lean` in a built Tau Ceti checkout
at commit 0f7badd622bda95ada899548faae284fd15f0cde (Lean 4.37.0-rc1).
-/

open TauCeti TauCeti.Isogeny WeierstrassCurve.Affine
open scoped WeierstrassCurve

namespace GonalityIsogenyClass

/-- A map whose kernel is killed by `n` preserves the order of a point of order
coprime to `n`. -/
theorem addOrderOf_map_of_coprime {G H : Type*} [AddGroup G] [AddGroup H]
    (f : G →+ H) {n : ℕ} (hker : ∀ x, f x = 0 → n • x = 0) {P : G}
    (hcop : (addOrderOf P).Coprime n) :
    addOrderOf (f P) = addOrderOf P := by
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  · have h := hker (addOrderOf (f P) • P) (by rw [map_nsmul, addOrderOf_nsmul_eq_zero])
    rw [smul_smul] at h
    exact hcop.dvd_of_dvd_mul_left (addOrderOf_dvd_of_nsmul_eq_zero h)

/-- A lift of a nonzero (2)-power torsion point through doubling raises its order by two. -/
theorem addOrderOf_of_two_nsmul {G : Type*} [AddGroup G] {a b : G} {k : ℕ}
    (hk : 0 < k) (h : 2 • a = b) (hb : addOrderOf b = 2 ^ k) :
    addOrderOf a = 2 ^ (k + 1) := by
  have ha : 2 ^ (k + 1) • a = 0 := by
    rw [pow_succ, ← smul_smul, h, ← hb, addOrderOf_nsmul_eq_zero]
  obtain ⟨j, hj, hej⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (addOrderOf_dvd_of_nsmul_eq_zero ha)
  have hne : 2 ^ k • a ≠ 0 := by
    intro he
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ, ← smul_smul, h] at he
    have hd := addOrderOf_dvd_of_nsmul_eq_zero he
    rw [hb] at hd
    have hle := Nat.le_of_dvd (by positivity : 0 < 2 ^ i) hd
    rw [pow_succ] at hle
    have hpos : 0 < 2 ^ i := by positivity
    omega
  have hmin : k < j := by
    by_contra! hn
    apply hne
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    rw [hej]
    exact pow_dvd_pow 2 hn
  have hj' : j = k + 1 := by omega
  rw [hej, hj']

/-- A compatible sequence of exact (2^k)-torsion points, obtained by choosing lifts
through doubling over a separably closed field of characteristic zero. -/
theorem exists_compatible_twoPowerPoints {F : Type*} [Field F] [CharZero F] [IsSepClosed F]
    [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic] :
    ∃ T : ℕ → W.toAffine.Point, (∀ k, addOrderOf (T k) = 2 ^ (k + 1)) ∧
      ∀ k, 2 • T (k + 1) = T k := by
  obtain ⟨e⟩ : Nonempty (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) ≃+
      ZMod 2 × ZMod 2) := by
    convert W.torsion_addEquiv_prod 2 (by norm_num : (2 : F) ≠ 0)
  let P := e.symm (1, 0)
  have hPt : addOrderOf (P : W.toAffine.Point) = 2 := by
    have h : addOrderOf ((1, 0) : ZMod 2 × ZMod 2) = 2 := by
      simp [Prod.addOrderOf, ZMod.addOrderOf_one]
    calc
      addOrderOf (P : W.toAffine.Point) = addOrderOf P :=
        (addOrderOf_injective (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)).subtype
          Subtype.coe_injective P)
      _ = addOrderOf ((1, 0) : ZMod 2 × ZMod 2) := e.symm.addOrderOf_eq _
      _ = 2 := h
  let lift : W.toAffine.Point → W.toAffine.Point := fun P ↦
    (W.toAffine.nsmul_surjective (n := 2) (by norm_num : (2 : F) ≠ 0) P).choose
  have hlift (Q : W.toAffine.Point) : 2 • lift Q = Q :=
    (W.toAffine.nsmul_surjective (n := 2) (by norm_num : (2 : F) ≠ 0) Q).choose_spec
  let T : ℕ → W.toAffine.Point := Nat.rec (↑P) (fun _ Q ↦ lift Q)
  have hstep (k : ℕ) : 2 • T (k + 1) = T k := hlift (T k)
  refine ⟨T, ?_, hstep⟩
  intro k
  induction k with
  | zero => exact hPt
  | succ k hk => exact addOrderOf_of_two_nsmul (by omega) (hstep k) hk

/-- An element of order a prime power in the square of a cyclic group has a coordinate
of full order. -/
private theorem fullOrder_coordinate {p k : ℕ} (hp : p.Prime)
    (T : ZMod (p ^ k) × ZMod (p ^ k)) (hT : addOrderOf T = p ^ k) :
    addOrderOf T.1 = p ^ k ∨ addOrderOf T.2 = p ^ k := by
  have h1 := addOrderOf_fst_dvd_addOrderOf (x := T)
  have h2 := addOrderOf_snd_dvd_addOrderOf (x := T)
  rw [hT] at h1 h2
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp h1
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp h2
  rw [Prod.addOrderOf] at hT
  rcases le_total i j with hij | hji
  · right
    rwa [Nat.lcm_eq_right (by rw [hi, hj]; exact pow_dvd_pow p hij)] at hT
  · left
    rwa [Nat.lcm_eq_left (by rw [hi, hj]; exact pow_dvd_pow p hji)] at hT

/-- A cyclic subgroup of full (p)-power order in rank-two torsion has a cyclic complement,
as witnessed by an element with no nonzero multiple in that subgroup. -/
theorem exists_complementary_generator {p k : ℕ} (hp : p.Prime)
    (T : ZMod (p ^ k) × ZMod (p ^ k)) (hT : addOrderOf T = p ^ k) :
    ∃ U : ZMod (p ^ k) × ZMod (p ^ k), addOrderOf U = p ^ k ∧
      ∀ m : ℕ, m • U ∈ AddSubgroup.zmultiples T → p ^ k ∣ m := by
  rcases fullOrder_coordinate hp T hT with h1 | h2
  · refine ⟨(0, 1), by simp [Prod.addOrderOf, ZMod.addOrderOf_one], ?_⟩
    intro m hm
    obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
    have ha1 : a • T.1 = 0 := by simpa using congrArg Prod.fst ha
    have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr ha1
    rw [h1, ← hT] at hd
    have haT : a • T = 0 := addOrderOf_dvd_iff_zsmul_eq_zero.mp hd
    rw [haT] at ha
    have hm' : m • (1 : ZMod (p ^ k)) = 0 := (congrArg Prod.snd ha).symm
    simpa only [ZMod.addOrderOf_one] using addOrderOf_dvd_of_nsmul_eq_zero hm'
  · refine ⟨(1, 0), by simp [Prod.addOrderOf, ZMod.addOrderOf_one], ?_⟩
    intro m hm
    obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
    have ha2 : a • T.2 = 0 := by simpa using congrArg Prod.snd ha
    have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr ha2
    rw [h2, ← hT] at hd
    have haT : a • T = 0 := addOrderOf_dvd_iff_zsmul_eq_zero.mp hd
    rw [haT] at ha
    have hm' : m • (1 : ZMod (p ^ k)) = 0 := (congrArg Prod.fst ha).symm
    simpa only [ZMod.addOrderOf_one] using addOrderOf_dvd_of_nsmul_eq_zero hm'

/-- The Vélu isogeny of a cyclic group generated by a point (T) has degree
`addOrderOf T`. -/
theorem degree_cyclic_velu {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] (T : (W⁄F).toAffine.Point)
    [Finite (AddSubgroup.zmultiples T)] :
    (veluIsogeny W (AddSubgroup.zmultiples T)).degree = addOrderOf T := by
  rw [degree_veluIsogeny]
  exact Nat.card_zmultiples T

/-- Isogenies of (2)-power degree preserve points of order 37. Adding a point of
order (2^k) on the quotient produces the required marked point of order (37cdot2^k). -/
theorem order_isogenyPoint_add {F : Type*} [Field F] [DecidableEq F]
    {W V : WeierstrassCurve.Affine F} [W.IsElliptic] [V.IsElliptic]
    (φ : Isogeny W V) {P : W.Point} {Q : V.Point} {k : ℕ}
    (hφ : φ.degree = 2 ^ k) (hP : addOrderOf P = 37) (hQ : addOrderOf Q = 2 ^ k) :
    addOrderOf ((Hom.ofIsogeny φ).pointMap P + Q) = 37 * 2 ^ k := by
  let f := (Hom.ofIsogeny φ).pointMapHom
  have hc : Nat.Coprime 37 (2 ^ k) := (by decide : Nat.Coprime 37 2).pow_right _
  have hf : addOrderOf (f P) = addOrderOf P := by
    apply addOrderOf_map_of_coprime f (n := φ.degree)
    · intro x hx
      exact φ.nsmul_eq_zero_of_mem_ker_pointMapHom hx
    · simpa [hP, hφ] using hc
  change addOrderOf (f P + Q) = _
  have hco : AddCommute (f P) Q := add_comm (f P) Q
  rw [hco.addOrderOf_add_eq_mul_addOrderOf_of_coprime, hf, hP, hQ]
  simpa [hf, hP, hQ] using hc

/-- The point kernel of a cyclic Vélu isogeny is the original cyclic subgroup in
native point coordinates. -/
theorem toPointHom_ker_cyclic_velu {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] (T : W.Point)
    [Finite (AddSubgroup.zmultiples (Point.equivBaseChangeSelf W T))] :
    (veluIsogeny W (AddSubgroup.zmultiples (Point.equivBaseChangeSelf W T))).toPointHom.ker =
      AddSubgroup.zmultiples T := by
  let φ := veluIsogeny W (AddSubgroup.zmultiples (Point.equivBaseChangeSelf W T))
  ext R
  change φ.toPointHom R = 0 ↔ R ∈ AddSubgroup.zmultiples T
  rw [← φ.mem_ker_iff_toPointHom_eq_zero, show φ.ker =
    AddSubgroup.zmultiples (Point.equivBaseChangeSelf W T) from ker_veluIsogeny _ _]
  constructor <;> intro h
  · obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨a,
      (Point.equivBaseChangeSelf W).injective (by simpa only [map_zsmul] using ha)⟩
  · obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨a,
      by simpa only [map_zsmul] using congrArg (Point.equivBaseChangeSelf W) ha⟩

/-- The dual of a cyclic prime-power isogeny has a point of full order in its kernel.
The point is the image of a complement to the original kernel in full torsion. -/
theorem exists_full_order_point_dual_kernel {F : Type*} [Field F] [CharZero F]
    [DecidableEq F] [IsSepClosed F] {W V : WeierstrassCurve F} [W.IsElliptic] [V.IsElliptic]
    (φ : Isogeny W.toAffine V.toAffine)
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W.toAffine.FunctionField]
    {p k : ℕ} (hp : p.Prime) (hφ : φ.degree = p ^ k) {T : W.toAffine.Point}
    (hT : addOrderOf T = p ^ k) (hker : φ.toPointHom.ker = AddSubgroup.zmultiples T) :
    ∃ Q : V.toAffine.Point, (Hom.ofIsogeny φ.dual).pointMap Q = 0 ∧ addOrderOf Q = p ^ k := by
  let n := p ^ k
  have hn : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
  obtain ⟨e⟩ : Nonempty (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ) ≃+
      ZMod n × ZMod n) := by
    convert W.torsion_addEquiv_prod n hn
  let T' : AddSubgroup.torsionBy W.toAffine.Point (n : ℤ) :=
    ⟨T, by
      change (n : ℤ) • T = 0
      change (p ^ k : ℤ) • T = 0
      rw [show (p ^ k : ℤ) = (↑(p ^ k : ℕ) : ℤ) by push_cast; rfl,
        natCast_zsmul, ← hT, addOrderOf_nsmul_eq_zero]⟩
  have hT' : addOrderOf (e T') = n := by
    rw [e.addOrderOf_eq]
    exact (addOrderOf_injective (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)).subtype
      Subtype.coe_injective T').symm.trans hT
  obtain ⟨U, -, hU⟩ := exists_complementary_generator hp (e T') hT'
  let R := e.symm U
  let Q := (Hom.ofIsogeny φ).pointMap (R : W.toAffine.Point)
  have hR : n • (R : W.toAffine.Point) = 0 := by
    have hz : (n : ℤ) • (R : W.toAffine.Point) = 0 := R.property
    simpa only [natCast_zsmul] using hz
  have hQ : (Hom.ofIsogeny φ.dual).pointMap Q = 0 := by
    change (Hom.ofIsogeny φ.dual).pointMap ((Hom.ofIsogeny φ).pointMap _) = 0
    rw [φ.pointMap_dual_pointMap, hφ]
    exact hR
  refine ⟨Q, hQ, Nat.dvd_antisymm ?_ ?_⟩
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    exact ((Hom.ofIsogeny φ).pointMapHom.map_nsmul _ _).symm.trans (by rw [hR, map_zero])
  · let m := addOrderOf Q
    have hmr : m • (R : W.toAffine.Point) ∈ φ.toPointHom.ker := by
      change φ.toPointHom (m • (R : W.toAffine.Point)) = 0
      rw [← Hom.pointMap_ofIsogeny_eq_toPointHom]
      change (Hom.ofIsogeny φ).pointMapHom (m • (R : W.toAffine.Point)) = 0
      rw [map_nsmul]
      exact addOrderOf_nsmul_eq_zero Q
    rw [hker] at hmr
    obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp hmr
    have ha' : a • T' = m • R := Subtype.ext ha
    apply hU
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨a, ?_⟩
    simpa [R] using congrArg e ha'

/-- On the quotient by any chosen exact (2^k)-torsion point, the preserved
37-torsion point plus a dual-kernel generator gives level (37·2^k). -/
theorem exists_marked_cyclic_quotient {F : Type*} [Field F] [CharZero F] [IsSepClosed F]
    [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    {P T : W.toAffine.Point} {k : ℕ} (hP : addOrderOf P = 37) (hT : addOrderOf T = 2 ^ k) :
    ∃ (V : WeierstrassCurve F) (_ : V.IsElliptic) (φ : Isogeny W.toAffine V.toAffine)
      (R : V.toAffine.Point), φ.degree = 2 ^ k ∧
      φ.toPointHom.ker = AddSubgroup.zmultiples T ∧ addOrderOf R = 37 * 2 ^ k := by
  let T' := Point.equivBaseChangeSelf W.toAffine T
  have hT' : addOrderOf T' = 2 ^ k := ((Point.equivBaseChangeSelf W.toAffine).addOrderOf_eq T).trans hT
  let C := AddSubgroup.zmultiples T'
  have : Finite C := Nat.finite_of_card_ne_zero (by
    change Nat.card (AddSubgroup.zmultiples T') ≠ 0
    rw [Nat.card_zmultiples, hT']
    positivity)
  let V := veluCurve W.toAffine C
  have : V.IsElliptic := by dsimp [V]; infer_instance
  let φ := veluIsogeny W.toAffine C
  have hdeg : φ.degree = 2 ^ k := (degree_cyclic_velu W.toAffine T').trans hT'
  have hker : φ.toPointHom.ker = AddSubgroup.zmultiples T := toPointHom_ker_cyclic_velu W.toAffine T
  obtain ⟨Q, -, hQ⟩ := exists_full_order_point_dual_kernel φ Nat.prime_two hdeg hT hker
  exact ⟨V, inferInstance, φ, (Hom.ofIsogeny φ).pointMap P + Q, hdeg, hker,
    order_isogenyPoint_add φ hdeg hP hQ⟩

/-- The degree estimate in Section 6 is strictly below the density-degree bound at the
auxiliary prime 3. The exponent is indexed from zero, so the modular level is
(37· 2^{k+1}). -/
theorem degree_lt_density_bound_at_three (k d : ℕ) (hd : d ≤ 6 * 3 * 4 ^ k) :
    (12 * (3 + 1)^2) * d < (3 - 1) * (684 * (3 * 4 ^ k)) := by
  have hpos : 0 < 4 ^ k := by positivity
  calc
    _ ≤ (12 * (3 + 1)^2) * (6 * 3 * 4 ^ k) := Nat.mul_le_mul_left _ hd
    _ < _ := by nlinarith

/-- Equal j-invariants across a cyclic isogeny of degree greater than one force
geometric complex multiplication at the source. -/
theorem hasGeometricCM_of_cyclic_isogeny_of_j_eq {F : Type*} [Field F] [CharZero F]
    [IsSepClosed F] [DecidableEq F] {W V : WeierstrassCurve F} [W.IsElliptic] [V.IsElliptic]
    (φ : Isogeny W.toAffine V.toAffine) (hd : 1 < φ.degree)
    [IsAddCyclic (Hom.ofIsogeny φ).pointMapHom.ker] (hj : W.j = V.j) :
    W.HasGeometricCM := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq V W hj.symm
  let χ := variableChangeIsogeny C hC
  let χinv := variableChangeIsogeny C⁻¹ (show C⁻¹ • W = V by rw [← hC, inv_smul_smul])
  have hχ : Function.Injective (Hom.ofIsogeny χ).pointMap := by
    apply Function.LeftInverse.injective (g := (Hom.ofIsogeny χinv).pointMap)
    intro P
    rw [← Hom.comp_pointMap, Hom.ofIsogeny_comp_ofIsogeny,
      show χinv.comp χ = Isogeny.id V.toAffine from variableChangeIsogeny_inv_comp C hC _,
      ← Hom.id_def, Hom.id_pointMap]
  let ψ := (Hom.ofIsogeny χ).comp (Hom.ofIsogeny φ)
  apply WeierstrassCurve.hasGeometricCM_of_notMem_range_intCast (f := ψ)
  rintro ⟨a, ha⟩
  have hdegree : ψ.degree = φ.degree := by
    simp [ψ, χ]
  have hnorm : 1 < a.natAbs := by
    have h := hd
    rw [← hdegree, ← ha, ← zsmul_one, Hom.one_def, Hom.degree_zsmul, Hom.degree_id,
      mul_one] at h
    by_contra! hna
    exact (not_lt_of_ge (pow_le_one₀ (Nat.zero_le _) hna)) h
  let D := AddSubgroup.torsionBy W.toAffine.Point (a.natAbs : ℤ)
  have hincl : D ≤ (Hom.ofIsogeny φ).pointMapHom.ker := by
    intro P hP
    have hP' : (a.natAbs : ℤ) • P = 0 := hP
    have hdiv : (a.natAbs : ℤ) ∣ a := by rw [← Int.natAbs_dvd_natAbs]; simp
    have hzero : a • P = 0 := by
      obtain ⟨b, hb⟩ := hdiv
      rw [mul_comm] at hb
      rw [hb, mul_smul, hP', smul_zero]
    apply hχ
    change (Hom.ofIsogeny χ).pointMap ((Hom.ofIsogeny φ).pointMap P) =
      (Hom.ofIsogeny χ).pointMap 0
    rw [← Hom.comp_pointMap, Hom.pointMap_zero]
    change ψ.pointMap P = 0
    rw [← ha, ← zsmul_one, Hom.zsmul_pointMap, Hom.one_def, Hom.id_pointMap]
    exact hzero
  have : IsAddCyclic D :=
    isAddCyclic_of_injective (AddSubgroup.inclusion hincl) (AddSubgroup.inclusion_injective _)
  obtain ⟨e⟩ : Nonempty (D ≃+ ZMod a.natAbs × ZMod a.natAbs) := by
    have hne : (a.natAbs : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change Nonempty (AddSubgroup.torsionBy W.toAffine.Point (a.natAbs : ℤ) ≃+ _)
    convert W.torsion_addEquiv_prod a.natAbs hne
  have hcop := (AddGroup.isAddCyclic_prod_iff.mp (e.isAddCyclic.mp ‹IsAddCyclic D›)).2.2
  rw [Nat.card_zmod, Nat.coprime_self] at hcop
  omega

/-- A later cyclic quotient factors through an earlier one, and the intervening
isogeny again has a cyclic point kernel. -/
theorem exists_cyclic_factor_of_le_ker {F : Type*} [Field F] [CharZero F] [IsSepClosed F]
    [DecidableEq F] {W V U : WeierstrassCurve.Affine F}
    [W.IsElliptic] [V.IsElliptic] [U.IsElliptic]
    (φ : Isogeny W V) (ψ : Isogeny W U) (h : φ.ker ≤ ψ.ker)
    [IsAddCyclic (Hom.ofIsogeny ψ).pointMapHom.ker] :
    ∃ χ : Isogeny V U, χ.comp φ = ψ ∧
      IsAddCyclic (Hom.ofIsogeny χ).pointMapHom.ker := by
  have hsep : Algebra.IsSeparable φ.fieldPullback.fieldRange W.FunctionField := inferInstance
  obtain ⟨χ, hχ, -⟩ := (Isogeny.existsUnique_comp_eq_iff_ker_le (φ := φ) (ψ := ψ)
    φ.card_ker_eq_degree).mpr h
  refine ⟨χ, hχ, ?_⟩
  let f := (Hom.ofIsogeny φ).pointMapHom
  let g := (Hom.ofIsogeny χ).pointMapHom
  let m := (Hom.ofIsogeny ψ).pointMapHom
  have hf : Function.Surjective f := by
    intro P
    obtain ⟨Q, hQ⟩ := φ.toPointHom_surjective P
    exact ⟨Q, (Hom.pointMap_ofIsogeny_eq_toPointHom φ Q).trans hQ⟩
  have hcomp : g.comp f = m := by
    change (Hom.ofIsogeny χ).pointMapHom.comp (Hom.ofIsogeny φ).pointMapHom = _
    rw [← Hom.comp_pointMapHom, Hom.ofIsogeny_comp_ofIsogeny, hχ]
  let q : m.ker →+ g.ker :=
    { toFun := fun x ↦ ⟨f x.val, by
        change (g.comp f) x.val = 0
        rw [hcomp]
        exact x.property⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y ↦ Subtype.ext (map_add f x.val y.val) }
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := hf y.val
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    change m x = 0
    rw [← hcomp, AddMonoidHom.comp_apply, hx]
    exact y.property
  exact isAddCyclic_of_surjective q hq

/-- The field fixed by the stabilizer of the isogeny data has degree bounded by
the two orbits in the construction: first the cyclic subgroup, then the dual generator. -/
theorem finrank_of_nested_stabilizers {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    {A : Type*} [MulAction (L ≃ₐ[K] L) A] (x : A)
    {B : Type*} [MulAction (MulAction.stabilizer (L ≃ₐ[K] L) x) B] (y : B)
    {E : IntermediateField K L}
    (hE : E ≤ IntermediateField.fixedField
      ((MulAction.stabilizer (MulAction.stabilizer (L ≃ₐ[K] L) x) y).map
        (MulAction.stabilizer (L ≃ₐ[K] L) x).subtype)) :
    Module.finrank K E ≤
      (MulAction.orbit (L ≃ₐ[K] L) x).ncard *
        (MulAction.orbit (MulAction.stabilizer (L ≃ₐ[K] L) x) y).ncard := by
  let H := MulAction.stabilizer (L ≃ₐ[K] L) x
  let J := MulAction.stabilizer H y
  have hle : J.map H.subtype ≤ H := by
    rintro _ ⟨a, -, rfl⟩
    exact a.property
  have hrel : (J.map H.subtype).relIndex H = J.index := by
    change ((J.map H.subtype).comap H.subtype).index = J.index
    rw [Subgroup.comap_map_eq_self_of_injective Subtype.val_injective]
  apply (IntermediateField.finrank_le_of_le_right hE).trans_eq
  change Module.finrank K (IntermediateField.fixedField (J.map H.subtype)) = _
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.fixingSubgroup_fixedField,
    ← Subgroup.relIndex_mul_index hle, hrel, mul_comm]
  rw [MulAction.index_stabilizer, MulAction.index_stabilizer]

/-- The two Galois orbit bounds in Section 6 give degree at most `6 * 3 * 4^k`
over the rationals. The tower exponent is indexed from zero. -/
theorem rational_degree_le_of_nested_stabilizers {K L : Type*} [Field K] [Field L]
    [Algebra ℚ K] [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
    [FiniteDimensional K L] [IsGalois K L]
    {A : Type*} [MulAction (L ≃ₐ[K] L) A] (x : A)
    {B : Type*} [MulAction (MulAction.stabilizer (L ≃ₐ[K] L) x) B] (y : B)
    {E : IntermediateField K L}
    (hE : E ≤ IntermediateField.fixedField
      ((MulAction.stabilizer (MulAction.stabilizer (L ≃ₐ[K] L) x) y).map
        (MulAction.stabilizer (L ≃ₐ[K] L) x).subtype))
    (hK : Module.finrank ℚ K = 6) (k : ℕ)
    (hx : (MulAction.orbit (L ≃ₐ[K] L) x).ncard ≤ 3 * 2 ^ k)
    (hy : (MulAction.orbit (MulAction.stabilizer (L ≃ₐ[K] L) x) y).ncard ≤ 2 ^ k) :
    Module.finrank ℚ E ≤ 6 * 3 * 4 ^ k := by
  have hKE := (finrank_of_nested_stabilizers x y hE).trans (Nat.mul_le_mul hx hy)
  calc
    Module.finrank ℚ E = Module.finrank ℚ K * Module.finrank K E :=
      (Module.finrank_mul_finrank ℚ K E).symm
    _ ≤ 6 * ((3 * 2 ^ k) * 2 ^ k) := hK ▸ Nat.mul_le_mul_left _ hKE
    _ = 6 * 3 * 4 ^ k := by
      rw [show (4 : ℕ) = 2 * 2 by decide, mul_pow]
      ac_rfl

/-- Two nested cyclic quotients of different degrees have different j-invariants
when the earlier quotient has no geometric complex multiplication. -/
theorem j_ne_of_nested_cyclic_quotients {F : Type*} [Field F] [CharZero F] [IsSepClosed F]
    [DecidableEq F] {W V U : WeierstrassCurve F}
    [W.IsElliptic] [V.IsElliptic] [U.IsElliptic]
    (φ : Isogeny W.toAffine V.toAffine) (ψ : Isogeny W.toAffine U.toAffine)
    (h : φ.ker ≤ ψ.ker) (hdeg : φ.degree < ψ.degree)
    [IsAddCyclic (Hom.ofIsogeny ψ).pointMapHom.ker] (hV : ¬ V.HasGeometricCM) :
    V.j ≠ U.j := by
  obtain ⟨χ, hχ, hcyclic⟩ := exists_cyclic_factor_of_le_ker φ ψ h
  have hχdeg : 1 < χ.degree := by
    by_contra! hc
    have hle := Nat.mul_le_mul_right φ.degree hc
    rw [← Isogeny.degree_comp, hχ, one_mul] at hle
    exact hdeg.not_ge hle
  let := hcyclic
  exact fun hj ↦ hV (hasGeometricCM_of_cyclic_isogeny_of_j_eq χ hχdeg hj)

#print axioms j_ne_of_nested_cyclic_quotients
#print axioms exists_cyclic_factor_of_le_ker
#print axioms finrank_of_nested_stabilizers
#print axioms rational_degree_le_of_nested_stabilizers
#print axioms hasGeometricCM_of_cyclic_isogeny_of_j_eq
#print axioms exists_marked_cyclic_quotient
#print axioms exists_full_order_point_dual_kernel
#print axioms exists_compatible_twoPowerPoints
#print axioms degree_cyclic_velu
#print axioms order_isogenyPoint_add

end GonalityIsogenyClass
