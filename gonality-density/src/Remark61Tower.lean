import Remark61Isogeny
import IsogenyNonCM

/-!
# The marked prime-isogeny tower of Remark 6.1

Each stage has a number field of definition inside one fixed algebraic closure.
The backward duals carry each marked point to its predecessor.
-/

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve Classical

namespace Remark61Tower

universe u

/-- An elliptic curve over a number subfield of a fixed Galois closure field,
with one marked rational point. -/
structure MarkedCurve (Ω : Type u) [Field Ω] where
  K : Type u
  [field : Field K]
  [decidableEq : DecidableEq K]
  [numberField : NumberField K]
  [embedding : Algebra K Ω]
  [normalClosure : IsGalois K Ω]
  curve : WeierstrassCurve K
  [elliptic : curve.IsElliptic]
  point : curve.toAffine.Point

attribute [instance] MarkedCurve.field MarkedCurve.decidableEq MarkedCurve.numberField MarkedCurve.embedding
  MarkedCurve.normalClosure MarkedCurve.elliptic

namespace MarkedCurve

variable {Ω : Type u} [Field Ω]

/-- Package a curve and a rational point over a chosen number field. -/
def of {K : Type u} [Field K] [DecidableEq K] [NumberField K] [Algebra K Ω] [IsGalois K Ω]
    (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point) : MarkedCurve Ω where
  K := K
  curve := W
  point := P

/-- The initial curve or any later model, extended to the common geometric field. -/
noncomputable abbrev geometricCurve (A : MarkedCurve Ω) : WeierstrassCurve Ω :=
  A.curve⁄Ω

instance (A : MarkedCurve Ω) : A.geometricCurve.IsElliptic := by
  change (A.curve.map (algebraMap A.K Ω)).IsElliptic
  infer_instance

/-- The image of the marked rational point in the geometric field. -/
noncomputable def geometricPoint (A : MarkedCurve Ω) : A.geometricCurve.toAffine.Point :=
  A.point.mapAlong (algebraMap A.K Ω) (algebraMap A.K Ω).injective

theorem geometricPoint_order (A : MarkedCurve Ω) :
    addOrderOf A.geometricPoint = addOrderOf A.point :=
  GonalityIsogenyClass.addOrderOf_mapAlong_field A.point _

end MarkedCurve

variable {Ω : Type u} [Field Ω]

/-- The field embedding and the backward geometric isogeny for one marked step. -/
private structure Step (A : MarkedCurve Ω) (p : ℕ) where
  next : MarkedCurve Ω
  fieldMap : A.K →+* next.K
  fieldMap_commutes : (algebraMap next.K Ω).comp fieldMap = algebraMap A.K Ω
  backwards : Isogeny next.geometricCurve.toAffine A.geometricCurve.toAffine
  degree_eq : backwards.degree = p
  point_eq : (Hom.ofIsogeny backwards).pointMap next.geometricPoint = A.geometricPoint
  order_eq : addOrderOf next.point = p * addOrderOf A.point
  field_bound : Module.finrank ℚ next.K ≤ Module.finrank ℚ A.K * p ^ 2
  field_odd : Odd p → Odd (Module.finrank ℚ A.K) → Odd (Module.finrank ℚ next.K)

set_option backward.isDefEq.respectTransparency false in
private theorem step_nonempty [CharZero Ω] [IsSepClosed Ω] (A : MarkedCurve Ω)
    {p : ℕ} (hp : p.Prime) (hN : addOrderOf A.point ≠ 0) (hpN : p ∣ addOrderOf A.point) :
    Nonempty (Step A p) := by
  obtain ⟨L, hLfin, V, hV, φ, Q, hdeg, hφ, hQ, hdual, hodd⟩ :=
    Remark61Isogeny.exists_prime_step (Ω := Ω) A.curve A.point hp hN hpN rfl
  have : FiniteDimensional A.K L := hLfin
  have : NumberField L := NumberField.of_module_finite A.K L
  have : V.IsElliptic := hV
  let B : MarkedCurve Ω := MarkedCurve.of V Q
  let φbar := Remark61Isogeny.geometricIsogeny φ
  have hLrank : Module.finrank ℚ L = Module.finrank ℚ A.K * Module.finrank A.K L :=
    (Module.finrank_mul_finrank ℚ A.K L).symm
  refine ⟨⟨B, algebraMap A.K L, IsScalarTower.algebraMap_eq A.K L Ω |>.symm, φbar.dual,
    φbar.degree_dual.trans ((Remark61Isogeny.geometricIsogeny_degree φ).trans hφ),
    Remark61Isogeny.geometricIsogeny_dual_pointMap φ A.point Q hdual,
    hQ, hLrank.trans_le (Nat.mul_le_mul_left _ hdeg), ?_⟩⟩
  intro hpOdd hAOdd
  change Odd (Module.finrank ℚ L)
  rw [hLrank]
  exact hAOdd.mul (hodd hpOdd)

/-- A sequence of marked rational points and their backward degree-`p` isogenies. -/
structure Tower (base : MarkedCurve Ω) (p N : ℕ) where
  stage : ℕ → MarkedCurve Ω
  stage_zero : stage 0 = base
  order_eq : ∀ k, addOrderOf (stage k).point = p ^ k * N
  field_bound : ∀ k, Module.finrank ℚ (stage k).K ≤ Module.finrank ℚ base.K * p ^ (2 * k)
  field_odd : Odd p → Odd (Module.finrank ℚ base.K) → ∀ k, Odd (Module.finrank ℚ (stage k).K)
  fieldMap : ∀ k : ℕ, (stage k).K →+* (stage (k + 1)).K
  fieldMap_commutes : ∀ k, (algebraMap (stage (k + 1)).K Ω).comp (fieldMap k) =
    algebraMap (stage k).K Ω
  backwards : ∀ k : ℕ, Isogeny (stage (k + 1)).geometricCurve.toAffine
    (stage k).geometricCurve.toAffine
  backwards_degree : ∀ k, (backwards k).degree = p
  backwards_point : ∀ k, (Hom.ofIsogeny (backwards k)).pointMap (stage (k + 1)).geometricPoint =
    (stage k).geometricPoint

section Construction

variable [CharZero Ω] [IsSepClosed Ω]
variable {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) (hpN : p ∣ N)

private def StageAt (Ω : Type u) [Field Ω] (p N k : ℕ) :=
  {A : MarkedCurve Ω // addOrderOf A.point = p ^ k * N}

private noncomputable def stepAt (k : ℕ) (A : StageAt Ω p N k) : Step A.val p :=
  Classical.choice (step_nonempty A.val hp
    (by rw [A.property]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hN)
    (by rw [A.property]; exact dvd_mul_of_dvd_right hpN _))

private noncomputable def stageAt (base : MarkedCurve Ω)
    (hPoint : addOrderOf base.point = N) : (k : ℕ) → StageAt Ω p N k
  | 0 => ⟨base, by simpa only [pow_zero, one_mul] using hPoint⟩
  | k + 1 =>
    let A := stageAt base hPoint k
    let B := stepAt hp hN hpN k A
    ⟨B.next, by rw [B.order_eq, A.property, pow_succ]; ac_rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Iterate the degree-`p` step, retaining the actual field of definition,
its degree bound, and the odd-degree property. -/
noncomputable def buildTower (base : MarkedCurve Ω)
    (hPoint : addOrderOf base.point = N) : Tower base p N := by
  let S := stageAt hp hN hpN base hPoint
  let I := fun k ↦ stepAt hp hN hpN k (S k)
  have heq (k : ℕ) : (S (k + 1)).val = (I k).next := rfl
  refine
    { stage := fun k ↦ (S k).val
      stage_zero := rfl
      order_eq := fun k ↦ (S k).property
      field_bound := ?_
      field_odd := ?_
      fieldMap := fun k ↦ (I k).fieldMap
      fieldMap_commutes := fun k ↦ (I k).fieldMap_commutes
      backwards := fun k ↦ (I k).backwards
      backwards_degree := fun k ↦ (I k).degree_eq
      backwards_point := fun k ↦ (I k).point_eq }
  · intro k
    induction k with
    | zero => simp [S, stageAt]
    | succ k ih =>
      rw [heq k]
      calc
        _ ≤ Module.finrank ℚ (S k).val.K * p ^ 2 := (I k).field_bound
        _ ≤ (Module.finrank ℚ base.K * p ^ (2 * k)) * p ^ 2 := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [Nat.mul_add, mul_one, pow_add, mul_assoc]
  · intro hpo hbo k
    induction k with
    | zero => exact hbo
    | succ k ih => exact (I k).field_odd hpo ih

end Construction

namespace Tower

variable {base : MarkedCurve Ω} {p N : ℕ} (T : Tower base p N)

/-- The composite of the backward isogenies from stage `i+n` to stage `i`. -/
noncomputable def backward (i : ℕ) : (n : ℕ) →
    Isogeny (T.stage (i + n)).geometricCurve.toAffine (T.stage i).geometricCurve.toAffine
  | 0 => Isogeny.id (T.stage i).geometricCurve.toAffine
  | n + 1 => (backward i n).comp (T.backwards (i + n))

theorem backward_degree (i n : ℕ) : (T.backward i n).degree = p ^ n := by
  induction n with
  | zero => exact Isogeny.degree_id _
  | succ n ih =>
    rw [backward, Isogeny.degree_comp, ih, T.backwards_degree, pow_succ]

theorem backward_point (i n : ℕ) :
    (Hom.ofIsogeny (T.backward i n)).pointMap (T.stage (i + n)).geometricPoint =
      (T.stage i).geometricPoint := by
  induction n with
  | zero => exact Hom.id_pointMap (T.stage i).geometricPoint
  | succ n ih =>
    change (Hom.ofIsogeny ((T.backward i n).comp (T.backwards (i + n)))).pointMap
      (T.stage (i + n + 1)).geometricPoint = _
    rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, T.backwards_point, ih]

/-- The geometric isogeny from each stage to the starting curve. -/
noncomputable def isogenyToBase (k : ℕ) :
    Isogeny (T.stage k).geometricCurve.toAffine base.geometricCurve.toAffine := by
  simpa only [Nat.zero_add, T.stage_zero] using T.backward 0 k

/-- The non-CM condition propagates through the geometric isogeny to the base. -/
theorem stage_nonCM (hbase : ¬base.geometricCurve.HasGeometricCM) (k : ℕ) :
    ¬(T.stage k).geometricCurve.HasGeometricCM :=
  fun h ↦ hbase ((GonalityIsogenyClass.hasGeometricCM_iff_of_isogeny (T.isogenyToBase k)).mp h)

variable [CharZero Ω] [IsSepClosed Ω]

set_option backward.isDefEq.respectTransparency false in
/-- The composite backward isogeny has the cyclic kernel generated by the old
marked order times the new marked point. -/
theorem backward_kernel (hp : p.Prime) (hN : N ≠ 0) (i n : ℕ) :
    (T.backward i n).toPointHom.ker =
      AddSubgroup.zmultiples ((p ^ i * N) • (T.stage (i + n)).geometricPoint) := by
  let ψ := T.backward i n
  let P := (T.stage (i + n)).geometricPoint
  let R := (T.stage i).geometricPoint
  let b := p ^ i * N
  let m := p ^ n
  have hb : 0 < b := Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pos_of_ne_zero hN)
  have hP : addOrderOf P = b * m := by
    rw [MarkedCurve.geometricPoint_order, T.order_eq, pow_add]
    dsimp only [b, m]
    ac_rfl
  have hT : addOrderOf (b • P) = m := by
    have hdiv : b ∣ addOrderOf P := hP.symm ▸ dvd_mul_right b m
    rw [addOrderOf_nsmul_of_dvd hb.ne' hdiv, hP, Nat.mul_div_cancel_left _ hb]
  have hR : b • R = 0 := by
    have h := (MarkedCurve.geometricPoint_order (T.stage i)).trans (T.order_eq i)
    exact (congrArg (· • R) h).symm.trans (addOrderOf_nsmul_eq_zero R)
  have hψ : ψ.toPointHom P = R :=
    (Hom.pointMap_ofIsogeny_eq_toPointHom ψ P).symm.trans (T.backward_point i n)
  have hmem : b • P ∈ ψ.toPointHom.ker := by
    change ψ.toPointHom (b • P) = 0
    rw [map_nsmul, hψ, hR]
  have hcard : Nat.card ψ.toPointHom.ker = m :=
    ψ.card_ker_toPointHom_eq_degree.trans (T.backward_degree i n)
  change ψ.toPointHom.ker = AddSubgroup.zmultiples (b • P)
  have hf : (ψ.toPointHom.ker : Set (T.stage (i + n)).geometricCurve.toAffine.Point).Finite := by
    apply Set.finite_of_ncard_ne_zero
    change Nat.card ψ.toPointHom.ker ≠ 0
    rw [hcard]
    exact pow_ne_zero _ hp.ne_zero
  symm
  apply SetLike.coe_injective
  refine Set.eq_of_subset_of_ncard_le (AddSubgroup.zmultiples_le.mpr hmem) ?_ hf
  change Nat.card ψ.toPointHom.ker ≤ Nat.card (AddSubgroup.zmultiples (b • P))
  rw [hcard, Nat.card_zmultiples, hT]

set_option backward.isDefEq.respectTransparency false in
/-- The fixed non-CM isogeny class contains pairwise distinct geometric
`j`-invariants at the stages of the tower. -/
theorem j_injective (hp : p.Prime) (hN : N ≠ 0)
    (hbase : ¬base.geometricCurve.HasGeometricCM) :
    Function.Injective (fun k ↦ (T.stage k).geometricCurve.j) := by
  have hne (i j : ℕ) (hij : i < j) : (T.stage i).geometricCurve.j ≠
      (T.stage j).geometricCurve.j := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij.le
    let ψ := T.backward i n
    have hn : n ≠ 0 := by omega
    have hd : 1 < ψ.degree := by
      change 1 < (T.backward i n).degree
      rw [T.backward_degree]
      exact one_lt_pow₀ hp.one_lt hn
    have hker : (Hom.ofIsogeny ψ).pointMapHom.ker = ψ.toPointHom.ker := by
      ext Q
      exact iff_of_eq (congrArg (· = 0) (Hom.pointMap_ofIsogeny_eq_toPointHom ψ Q))
    have hcyc : IsAddCyclic (Hom.ofIsogeny ψ).pointMapHom.ker := by
      rw [hker, T.backward_kernel hp hN]
      exact AddSubgroup.isAddCyclic_zmultiples _
    intro hj
    exact T.stage_nonCM hbase (i + n)
      (GonalityIsogenyClass.hasGeometricCM_of_cyclic_isogeny_of_j_eq ψ hd hj.symm)
  intro i j hj
  by_contra hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hne _ _ h hj
  · exact hne _ _ h hj.symm

end Tower

#print axioms buildTower
#print axioms Tower.backward_degree
#print axioms Tower.backward_point
#print axioms Tower.isogenyToBase
#print axioms Tower.backward_kernel
#print axioms Tower.j_injective

end Remark61Tower
