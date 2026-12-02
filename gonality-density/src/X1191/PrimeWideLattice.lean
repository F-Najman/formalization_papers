import X1191.PrimeExponentLattice
import X1191.PrimeSiegelOrders
import X1191.PrimeSymmetry
import TauCeti.NumberTheory.DirichletCharacter.GroupDeterminant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-! The prime-level wide cusp matrix is nonsingular, by the Bernoulli group determinant. -/

open TauCeti Matrix
open X1191.PrimeProduct X1191.PrimeSiegelOrders

namespace X1191.PrimeWideLattice
noncomputable section

variable {p : ℕ} [Fact p.Prime]

private def label (i : Idx p) : (ZMod p)ˣ :=
  Units.mk0 (PrimeSymmetry.residue i) (PrimeSymmetry.residue_ne_zero i)

private def signedLabel (v : Idx p × Bool) : (ZMod p)ˣ :=
  if v.2 then -label v.1 else label v.1

private theorem label_abs (i : Idx p) :
    (label i : ZMod p).valMinAbs.natAbs = i.val + 1 := by
  change (PrimeSymmetry.residue i).valMinAbs.natAbs = _
  rw [PrimeSymmetry.residue, ZMod.valMinAbs_natCast_of_le_half (by have := i.isLt; omega),
    Int.natAbs_natCast]

private theorem signedLabel_abs (v : Idx p × Bool) :
    (signedLabel v : ZMod p).valMinAbs.natAbs = v.1.val + 1 := by
  rcases v with ⟨i, _ | _⟩ <;> simp [signedLabel, ZMod.natAbs_valMinAbs_neg, label_abs]

private theorem label_ne_neg (hp : 5 ≤ p) (i : Idx p) : label i ≠ -label i := by
  intro h
  have h' := congrArg (fun x : (ZMod p)ˣ ↦ (x : ZMod p)) h
  simp only [Units.val_neg] at h'
  have hzero : (2 : ZMod p) * (label i : ZMod p) = 0 := by
    rw [two_mul]
    exact (congrArg ((label i : ZMod p) + ·) h').trans (add_neg_cancel _)
  exact (mul_ne_zero (by
    have hne : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact fun h ↦ hne ((ZMod.natCast_eq_zero_iff 2 p).mp h)) (label i).ne_zero) hzero

private def labels (hp : 5 ≤ p) : (Idx p × Bool) ≃ (ZMod p)ˣ := by
  refine Equiv.ofBijective signedLabel ⟨?_, ?_⟩
  · rintro ⟨i, b⟩ ⟨j, c⟩ h
    have habs := congrArg (fun x : (ZMod p)ˣ ↦ (x : ZMod p).valMinAbs.natAbs) h
    rw [signedLabel_abs, signedLabel_abs] at habs
    change i.val + 1 = j.val + 1 at habs
    have hij : i = j := Fin.ext (by omega)
    subst j
    cases b <;> cases c <;> simp_all [signedLabel, label_ne_neg hp, Ne.symm (label_ne_neg hp i)]
  · intro u
    have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    obtain ⟨a, ha⟩ := odd
    let x : ZMod p := u
    have hb := ZMod.natAbs_valMinAbs_le x
    have hn : 0 < x.valMinAbs.natAbs :=
      Int.natAbs_pos.mpr (fun h ↦ u.ne_zero ((ZMod.valMinAbs_eq_zero _).mp h))
    let i : Idx p := ⟨x.valMinAbs.natAbs - 1, by omega⟩
    have hi : (label i : ZMod p) = x ∨ (label i : ZMod p) = -x := by
      change (((x.valMinAbs.natAbs - 1 + 1 : ℕ) : ZMod p) = x) ∨ _
      simp only [label, PrimeSymmetry.residue, i, Units.val_mk0, Nat.sub_add_cancel hn,
        ZMod.natCast_natAbs_valMinAbs]
      split_ifs <;> simp
    rcases hi with h | h
    · exact ⟨(i, false), Units.ext h⟩
    · refine ⟨(i, true), Units.ext ?_⟩
      simpa [signedLabel] using congrArg Neg.neg h

private def bern (a : ZMod p) : ℝ := bernoulliFun 2 (Int.fract ((a.val : ℝ) / p))

private theorem bern_of_int (hp : 5 ≤ p) (m : ℤ) :
    bern (m : ZMod p) = bernoulliFun 2 (Int.fract ((m : ℝ) / p)) := by
  have h : (((m : ZMod p).val : ℤ) : ZMod p) = (m : ZMod p) := by simp
  have hm := (ZMod.intCast_eq_intCast_iff _ _ _).mp h
  simpa [bern] using bernoulli_congr (p := p) (by omega : 0 < p) 1 hm

private theorem bern_neg (hp : 5 ≤ p) (a : ZMod p) : bern (-a) = bern a := by
  have ha : (((a.val : ℤ) : ZMod p)) = a := by simp
  rw [← ha, ← Int.cast_neg, bern_of_int hp, bern_of_int hp, Int.cast_neg, neg_div,
    bernoulli_fract_neg]

private theorem bern_mul_labels (hp : 5 ≤ p) (i j : Idx p) :
    bern ((label i : ZMod p) * (label j : ZMod p)) =
      bernoulliFun 2 (Int.fract (((i.val + 1 : ℕ) : ℝ) * (j.val + 1 : ℕ) / p)) := by
  change bern (((i.val+1 : ℕ) : ZMod p) * ((j.val+1 : ℕ) : ZMod p)) = _
  have h := bern_of_int (p := p) hp (((i.val+1 : ℕ) : ℤ) * ((j.val+1 : ℕ) : ℤ))
  push_cast at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

private theorem cast_primorial_bernoulli (hp : 5 ≤ p) (a : ZMod p) :
    (primorialBernoulli p 2 a : ℝ) = (primorial 3 : ℝ) * (p : ℝ)^2 * bern a := by
  have h := congrArg (algebraMap ℚ ℝ) (intCast_primorialBernoulli p 2 a)
  have ha : Int.fract ((a.val : ℝ) / p) = (a.val : ℝ) / p := by
    apply Int.fract_eq_self.mpr
    exact ⟨by positivity, (div_lt_one (by positivity : (0 : ℝ) < p)).mpr (by exact_mod_cast a.val_lt)⟩
  rw [bern, ha, bernoulliFun]
  have ha' : algebraMap ℚ ℝ ((a.val : ℚ) / p) = (a.val : ℝ) / p := by simp only [map_div₀, map_natCast]
  rw [← ha', Polynomial.eval_map_apply]
  simpa only [map_intCast, map_mul, map_pow, map_natCast] using h

private theorem entry_neg_add (hp : 5 ≤ p) (u : (ZMod p)ˣ) :
    ((bernoulliGroupEntry p 2 u : ℤ) : ℝ) + (bernoulliGroupEntry p 2 (-u) : ℝ) =
      4 * (primorial 3 : ℝ) * (p : ℝ)^2 * bern (u : ZMod p) := by
  rw [bernoulliGroupEntry_def, bernoulliGroupEntry_def]
  push_cast
  simp only [cast_primorial_bernoulli hp, bern_neg hp, neg_eq_iff_eq_neg, neg_neg]
  split_ifs <;> ring

private def groupMatrix (p : ℕ) [NeZero p] : Matrix (ZMod p)ˣ (ZMod p)ˣ ℝ :=
  Matrix.of fun s t ↦ (bernoulliGroupEntry p 2 (t / s) : ℝ)

private theorem matrix_injective : Function.Injective (groupMatrix p).mulVec := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply IsUnit.mk0
  change (of fun s t : (ZMod p)ˣ ↦ (bernoulliGroupEntry p 2 (t / s) : ℝ)).det ≠ 0
  rw [← intCast_bernoulliGroupDet]
  exact_mod_cast bernoulliGroupDet_ne_zero p (by decide : 2 ≤ 2)

private def liftEven (hp : 5 ≤ p) (v : Idx p → ℝ) (u : (ZMod p)ˣ) : ℝ :=
  v ((labels hp).symm u).1

private theorem liftEven_label (hp : 5 ≤ p) (v : Idx p → ℝ) (i : Idx p) (b : Bool) :
    liftEven hp v (signedLabel (i,b)) = v i := by
  change liftEven hp v (labels hp (i,b)) = v i
  simp [liftEven]

private theorem row_value (hp : 5 ≤ p) (v : Idx p → ℝ) (i : Idx p) (b : Bool) :
    (groupMatrix p).mulVec (liftEven hp v) (signedLabel (i,b))⁻¹ =
      (4 * (primorial 3 : ℝ) * (p : ℝ)^2) *
        ∑ j : Idx p, bern ((label j : ZMod p) * (label i : ZMod p)) * v j := by
  change (∑ u : (ZMod p)ˣ, (bernoulliGroupEntry p 2 (u / (signedLabel (i,b))⁻¹) : ℝ) *
    liftEven hp v u) = _
  simp only [div_inv_eq_mul]
  rw [← (labels hp).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  change ((bernoulliGroupEntry p 2 (signedLabel (j,true) * signedLabel (i,b)) : ℤ) : ℝ) *
      liftEven hp v (signedLabel (j,true)) +
    (bernoulliGroupEntry p 2 (signedLabel (j,false) * signedLabel (i,b)) : ℝ) *
      liftEven hp v (signedLabel (j,false)) = _
  rw [liftEven_label, liftEven_label]
  change (bernoulliGroupEntry p 2 (-label j * signedLabel (i,b)) : ℝ) * v j +
    (bernoulliGroupEntry p 2 (label j * signedLabel (i,b)) : ℝ) * v j = _
  rw [neg_mul]
  rw [← add_mul, add_comm, entry_neg_add hp]
  cases b <;> simp [signedLabel, Units.val_mul, Units.val_neg, bern_neg hp, mul_assoc]

/-- The real Bernoulli matrix on the positive representatives modulo sign has trivial kernel. -/
theorem real_kernel_eq_zero (hp : 5 ≤ p) (v : Idx p → ℝ)
    (hv : ∀ i : Idx p, (∑ j : Idx p, bernoulliFun 2
      (Int.fract (((j.val+1 : ℕ) : ℝ) * (i.val+1 : ℕ) / p)) * v j) = 0) : v = 0 := by
  have hmat : (groupMatrix p).mulVec (liftEven hp v) = (groupMatrix p).mulVec 0 := by
    rw [Matrix.mulVec_zero]
    funext u
    obtain ⟨⟨i,b⟩, h⟩ := (labels hp).surjective u⁻¹
    change signedLabel (i,b) = u⁻¹ at h
    rw [← inv_inv u, ← h, row_value hp, Pi.zero_apply, mul_eq_zero]
    right
    simpa only [bern_mul_labels hp] using hv i
  have he := matrix_injective hmat
  funext i
  have h := congrFun he (signedLabel (i,false))
  simpa only [liftEven_label, Pi.zero_apply] using h

/-- The unscaled Bernoulli matrix of the wide cusps. -/
def wideMatrix (p : ℕ) : Matrix (Idx p) (Idx p) ℝ :=
  Matrix.of fun i j ↦ bernoulliFun 2
    (Int.fract (((j.val+1 : ℕ) : ℝ) * (i.val+1 : ℕ) / p))

/-- The wide-cusp Bernoulli matrix has full rank for every prime level at least five. -/
theorem wideMatrix_det_ne_zero (hp : 5 ≤ p) : (wideMatrix p).det ≠ 0 := by
  have hinj : Function.Injective (wideMatrix p).mulVec := by
    change Function.Injective (wideMatrix p).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro v hv
    apply real_kernel_eq_zero hp
    intro i
    exact congrFun (LinearMap.mem_ker.mp hv) i
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.mulVec_injective_iff_isUnit.1 hinj)).ne_zero

/-- If all the wide cusp orders vanish, every exponent vanishes. -/
theorem wideValue_kernel_eq_zero (hp : 5 ≤ p) {e : Idx p → ℤ}
    (he : ∀ i, wideValue p e i = 0) : e = 0 := by
  have hr : (fun i ↦ (e i : ℝ)) = 0 := real_kernel_eq_zero hp _ fun i ↦ by
    have h := he i
    unfold wideValue at h
    have h' := (mul_eq_zero.mp h).resolve_left (by positivity : (p : ℝ) ≠ 0)
    simp_rw [← mul_div_assoc] at h'
    rw [← Finset.sum_div, div_eq_zero_iff] at h'
    have hz := h'.resolve_right (by norm_num : (2 : ℝ) ≠ 0)
    simpa only [mul_comm] using hz
  funext i
  have h : (e i : ℝ) = 0 := congrFun hr i
  exact_mod_cast h


private def integerOrder (e : lattice p) (i : Idx p) : ℤ :=
  ⌊wideValue p e.val i⌋

/-- The floor of the real Bernoulli value agrees exactly with that value on the admissible lattice. -/
theorem intCast_integerOrder (hp : 5 ≤ p) (e : lattice p) (i : Idx p) :
    (integerOrder e i : ℝ) = wideValue p e.val i := by
  obtain ⟨s, hs⟩ := e.property
  obtain ⟨G, hG⟩ := PrimeProduct.exists_meromorphic (by omega : p ≠ 2) e.val s hs
  have h := order_wide hp e.val G hG i
  rw [integerOrder, ← h, Int.floor_intCast]

private theorem wideValue_add (e f : Idx p → ℤ) (i : Idx p) :
    wideValue p (e + f) i = wideValue p e i + wideValue p f i := by
  simp only [wideValue, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, mul_add]

private theorem wideValue_smul (n : ℤ) (e : Idx p → ℤ) (i : Idx p) :
    wideValue p (n • e) i = (n : ℝ) * wideValue p e i := by
  simp only [wideValue, Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- The integer wide-cusp order map on the lattice of admissible exponents. -/
def wideOrders (hp : 5 ≤ p) : lattice p →ₗ[ℤ] (Idx p → ℤ) where
  toFun := integerOrder
  map_add' e f := by
    funext i
    apply Int.cast_injective (α := ℝ)
    change (integerOrder (e+f) i : ℝ) = ((integerOrder e i + integerOrder f i : ℤ) : ℝ)
    rw [Int.cast_add, intCast_integerOrder hp, intCast_integerOrder hp, intCast_integerOrder hp]
    exact wideValue_add _ _ _
  map_smul' n e := by
    funext i
    apply Int.cast_injective (α := ℝ)
    change (integerOrder (n • e) i : ℝ) = ((n * integerOrder e i : ℤ) : ℝ)
    rw [Int.cast_mul, intCast_integerOrder hp, intCast_integerOrder hp]
    exact wideValue_smul _ _ _

/-- The order map reads the exact real Bernoulli value at every wide cusp. -/
theorem cast_wideOrders (hp : 5 ≤ p) (e : lattice p) (i : Idx p) :
    (wideOrders hp e i : ℝ) = wideValue p e.val i :=
  intCast_integerOrder hp e i

/-- The wide-cusp order map is injective. -/
theorem wideOrders_injective (hp : 5 ≤ p) : Function.Injective (wideOrders hp) := by
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm _ bot_le
  intro e he
  apply Subtype.ext
  apply wideValue_kernel_eq_zero hp
  intro i
  rw [← cast_wideOrders hp, LinearMap.mem_ker.mp he, Pi.zero_apply, Int.cast_zero]

/-- A single positive integer clears the cokernel of the wide-cusp order map. -/
theorem exists_uniform_wideOrders (hp : 5 ≤ p) :
    ∃ n : ℕ, 0 < n ∧ ∀ v : Idx p → ℤ, ∃ e : lattice p,
      wideOrders hp e = (n : ℤ) • v := by
  let N := LinearMap.range (wideOrders hp)
  have hN : Module.finrank ℤ N = (p-1)/2 :=
    (LinearEquiv.ofInjective _ (wideOrders_injective hp)).symm.finrank_eq.trans
      (lattice_rank p (by omega))
  have hV : Module.finrank ℤ (Idx p → ℤ) = (p-1)/2 := by simp [Idx]
  have hQ := N.finrank_quotient_add_finrank
  rw [hN, hV] at hQ
  have hT : Module.IsTorsion ℤ ((Idx p → ℤ) ⧸ N) :=
    Module.finrank_eq_zero_iff_isTorsion.mp (by omega)
  obtain ⟨m, hmAnn, hm⟩ := Submodule.annihilator_top_inter_nonZeroDivisors hT
  have hm' : m ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hm
  refine ⟨m.natAbs, Int.natAbs_pos.mpr hm', fun v ↦ ?_⟩
  have hmem : m • v ∈ N := by
    have h := Submodule.mem_annihilator.mp hmAnn (N.mkQ v) Submodule.mem_top
    have hmQ : N.mkQ (m • v) = 0 := (N.mkQ.map_smul m v).trans h
    simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hmQ
  change (m.natAbs : ℤ) • v ∈ N
  rcases Int.natAbs_eq m with hm | hm
  · simpa only [← hm] using hmem
  · have hmneg : (m.natAbs : ℤ) = -m := by omega
    rw [hmneg, neg_smul]
    exact N.neg_mem hmem

#print axioms wideValue_kernel_eq_zero

end
end X1191.PrimeWideLattice
