import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Fiber
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
import TauCeti.GroupTheory.FiniteAbelian.PrimePowerRank
import Mathlib.FieldTheory.Finite.Basic

/-!
# Geometric ordinary fibers of the Igusa tower

Over an algebraically closed field of characteristic `p`, the kernel on points of the
dual of the iterated relative Frobenius of an ordinary elliptic curve is cyclic of
order `p ^ e`. This is the point-fiber input in Lemma 7.1(a) of Filip Najman's gonality paper,
<https://hexagonmath.org/2611.01082v1>.

Check with `lake env lean /path/to/IgusaOrdinaryFiber.lean` in a built Tau Ceti checkout at
commit `0f7badd622bda95ada899548faae284fd15f0cde` (Lean 4.37.0-rc1).
-/

open TauCeti TauCeti.Isogeny WeierstrassCurve.Affine

namespace IgusaOrdinaryFiber

variable {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]
variable (p : ℕ) [ExpChar K p] (W : WeierstrassCurve K) [W.IsElliptic]

/-- The `e`-fold relative Frobenius, with its degree and its twists as in Tau Ceti. -/
noncomputable abbrev frobeniusPower (e : ℕ) := iterateRelativeFrobeniusIsogeny p W.toAffine e

/-- The `e`-fold Verschiebung is the dual of the `e`-fold relative Frobenius. -/
noncomputable abbrev verschiebungPower (e : ℕ) := (frobeniusPower p W e).dual

/-- The geometric kernel of the `e`-fold Verschiebung on the Frobenius twist. -/
noncomputable def kernel (e : ℕ) :=
  (Hom.ofIsogeny (verschiebungPower p W e)).pointMapHom.ker

omit [DecidableEq K] [IsAlgClosed K] in
theorem isSeparable_verschiebungPower_of_ordinary {e : ℕ} (he : e ≠ 0)
    (hp : p.Prime) (hW : W.IsOrdinary p) :
    Algebra.IsSeparable (verschiebungPower p W e).fieldPullback.fieldRange
      (W.toAffine.map (iterateFrobenius K p e)).FunctionField := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hsep : (verschiebungPower p W e).separableDegree = p ^ e := by
    have hf := (frobeniusPower p W e).dual_comp
    have heq :
        (verschiebungPower p W e).comp (frobeniusPower p W e) =
          mulByIntIsogenyOfNeZero W.toAffine (n := (p : ℤ) ^ e) (pow_ne_zero e hp0) := by
      simpa only [frobeniusPower, verschiebungPower, degree_iterateRelativeFrobeniusIsogeny,
        Nat.cast_pow] using hf
    rw [separableDegree_eq_of_comp_iterateRelativeFrobeniusIsogeny_eq heq]
    exact (W.isOrdinary_iff_separableDegree_mulByIntIsogenyOfNeZero_pow_eq p hp he).mp hW
  apply (separableDegree_eq_degree_iff_isSeparable _).mp
  rw [hsep, verschiebungPower, degree_dual, frobeniusPower, degree_iterateRelativeFrobeniusIsogeny]

theorem card_kernel_of_ordinary {e : ℕ} (he : e ≠ 0)
    (hp : p.Prime) (hW : W.IsOrdinary p) :
    Nat.card (kernel p W e) = p ^ e := by
  have := isSeparable_verschiebungPower_of_ordinary p W he hp hW
  have h : (Hom.ofIsogeny (verschiebungPower p W e)).pointMapHom =
      (verschiebungPower p W e).toPointHom := by
    ext P
    exact Hom.pointMap_ofIsogeny_eq_toPointHom _ _
  rw [kernel, h, card_ker_toPointHom_eq_degree, verschiebungPower, degree_dual, frobeniusPower,
    degree_iterateRelativeFrobeniusIsogeny]

private theorem frobeniusPower_bijective (e : ℕ) :
    Function.Bijective (Hom.ofIsogeny (frobeniusPower p W e)).pointMap := by
  have hb := bijective_iterateFrobenius K p e
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply Point.mapAlong_injective (iterateFrobenius K p e) hb.1
    simpa only [frobeniusPower, pointMap_iterateRelativeFrobeniusIsogeny] using hxy
  · intro y
    obtain ⟨x, hx⟩ := Point.mapAlong_surjective (iterateFrobenius K p e) hb.1 hb.2 y
    exact ⟨x, by simpa only [frobeniusPower, pointMap_iterateRelativeFrobeniusIsogeny] using hx⟩

/-- Frobenius identifies the kernel of the dual isogeny with the `p ^ e`-torsion of the
original curve over the algebraically closed field. -/
noncomputable def torsionEquivKernel (e : ℕ) :
    AddSubgroup.torsionBy W.toAffine.Point ((p ^ e : ℕ) : ℤ) ≃+ kernel p W e := by
  let F := Hom.ofIsogeny (frobeniusPower p W e)
  let V := Hom.ofIsogeny (verschiebungPower p W e)
  have heq (P : W.toAffine.Point) :
      F.pointMap P ∈ V.pointMapHom.ker ↔
        P ∈ AddSubgroup.torsionBy W.toAffine.Point ((p ^ e : ℕ) : ℤ) := by
    rw [AddMonoidHom.mem_ker, Hom.pointMapHom_apply]
    have h := pointMap_dual_pointMap (frobeniusPower p W e) P
    change V.pointMap (F.pointMap P) = (frobeniusPower p W e).degree • P at h
    rw [h, frobeniusPower, degree_iterateRelativeFrobeniusIsogeny]
    change _ ↔ P ∈ Submodule.torsionBy ℤ W.toAffine.Point ((p ^ e : ℕ) : ℤ)
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
  let m : AddSubgroup.torsionBy W.toAffine.Point ((p ^ e : ℕ) : ℤ) →+ kernel p W e :=
    { toFun := fun P ↦ ⟨F.pointMap P, (heq P).mpr P.property⟩
      map_zero' := Subtype.ext (Hom.pointMap_zero _)
      map_add' := fun P Q ↦ Subtype.ext (Hom.pointMap_add _ _ _) }
  refine AddEquiv.ofBijective m ⟨?_, ?_⟩
  · intro P Q h
    exact Subtype.ext ((frobeniusPower_bijective p W e).injective (congrArg Subtype.val h))
  · intro Q
    obtain ⟨P, hP⟩ := (frobeniusPower_bijective p W e).surjective Q
    exact ⟨⟨P, (heq P).mp (hP ▸ Q.property)⟩, Subtype.ext hP⟩

theorem card_torsion_of_ordinary {e : ℕ} (he : e ≠ 0)
    (hp : p.Prime) (hW : W.IsOrdinary p) :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point ((p ^ e : ℕ) : ℤ)) = p ^ e :=
  (Nat.card_congr (torsionEquivKernel p W e).toEquiv).trans
    (card_kernel_of_ordinary p W he hp hW)

/-- The ordinary geometric Igusa fiber has cyclic Verschiebung kernel of order `p ^ e`. -/
theorem nonempty_kernel_addEquiv_zmod_of_ordinary {e : ℕ} (he : e ≠ 0)
    (hp : p.Prime) (hW : W.IsOrdinary p) : Nonempty (kernel p W e ≃+ ZMod (p ^ e)) := by
  let T := AddSubgroup.torsionBy W.toAffine.Point ((p ^ e : ℕ) : ℤ)
  have hpow (x : T) : p ^ e • x = 0 := by
    apply Subtype.ext
    change T.subtype (p ^ e • x) = T.subtype 0
    rw [map_nsmul, map_zero]
    have hx := (Submodule.mem_torsionBy_iff ((p ^ e : ℕ) : ℤ) x.val).mp x.property
    simpa only [natCast_zsmul, AddSubgroup.subtype_apply] using hx
  have hcard : Nat.card T = p ^ (1 * e) := by
    rw [one_mul]
    exact card_torsion_of_ordinary p W he hp hW
  have hdvd : (p : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
    exact_mod_cast dvd_pow_self p he
  have hcardp : Nat.card (AddSubgroup.torsionBy T (p : ℤ)) = p ^ 1 := by
    rw [Nat.card_congr (TauCeti.AddSubgroup.torsionByTorsionByEquiv hdvd).toEquiv]
    simpa only [pow_one] using card_torsion_of_ordinary p W (e := 1) one_ne_zero hp hW
  obtain ⟨h⟩ := AddCommGroup.nonempty_addEquiv_pi_zmod_primePow hp hpow hcard hcardp
  let ev : (Fin 1 → ZMod (p ^ e)) ≃+ ZMod (p ^ e) :=
    { toFun := fun f ↦ f 0
      invFun := fun x _ ↦ x
      left_inv := fun f ↦ funext fun j ↦ congrArg f (Subsingleton.elim 0 j)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact ⟨(torsionEquivKernel p W e).symm.trans (h.trans ev)⟩

private theorem zmod_isUnit_iff_addOrderOf_eq {n : ℕ} [NeZero n] (a : ZMod n) :
    IsUnit a ↔ addOrderOf a = n := by
  have hn : 0 < n := NeZero.pos _
  rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime, ZMod.addOrderOf_coe _ hn.ne',
    Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro h
    simp [h]
  · intro h
    by_contra hne
    have hpos : 0 < n.gcd a.val := Nat.gcd_pos_of_pos_left _ hn
    have hlt : 1 < n.gcd a.val := by omega
    exact (Nat.div_lt_self hn hlt).ne h

/-- The points of exact order `p ^ e` in the geometric Verschiebung kernel. -/
abbrev Generators (e : ℕ) := {P : kernel p W e // addOrderOf P = p ^ e}

private theorem additiveOrder_preserved {A B : Type*} [AddGroup A] [AddGroup B]
    (E : A ≃+ B) (x : A) : addOrderOf (E x) = addOrderOf x :=
  addOrderOf_injective E.toAddMonoidHom E.injective x

omit [IsAlgClosed K] in
private theorem isUnit_of_generator {e : ℕ} [NeZero (p ^ e)]
    (E : kernel p W e ≃+ ZMod (p ^ e)) (P : Generators p W e) :
    IsUnit (E P.val) := by
  rw [zmod_isUnit_iff_addOrderOf_eq, additiveOrder_preserved, P.property]

/-- There are `φ(p ^ e)` choices of Igusa generator over a fixed ordinary geometric point. -/
theorem card_generators_of_ordinary {e : ℕ} (he : e ≠ 0)
    (hp : p.Prime) (hW : W.IsOrdinary p) : Nat.card (Generators p W e) = (p ^ e).totient := by
  let : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨E⟩ := nonempty_kernel_addEquiv_zmod_of_ordinary p W he hp hW
  let eu : (ZMod (p ^ e))ˣ ≃ {a : ZMod (p ^ e) // IsUnit a} :=
    Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv
  have hE (P : kernel p W e) : addOrderOf P = p ^ e ↔ IsUnit (E P) := by
    rw [zmod_isUnit_iff_addOrderOf_eq, additiveOrder_preserved]
  rw [Nat.card_congr ((E.toEquiv.subtypeEquiv hE).trans eu.symm)]
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- Scalar multiplication by the unit's integer representative takes one chosen ordinary
Igusa generator to another in exactly one way. -/
theorem existsUnique_unit_sends_generator_to_generator {e : ℕ} (he : e ≠ 0)
    (hp : p.Prime) (hW : W.IsOrdinary p) (P Q : Generators p W e) :
    ∃! u : (ZMod (p ^ e))ˣ, (↑u : ZMod (p ^ e)).val • P.val = Q.val := by
  let : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨E⟩ := nonempty_kernel_addEquiv_zmod_of_ordinary p W he hp hW
  obtain ⟨a, ha⟩ := isUnit_of_generator p W E P
  obtain ⟨b, hb⟩ := isUnit_of_generator p W E Q
  have hiff (u : (ZMod (p ^ e))ˣ) :
      (↑u : ZMod (p ^ e)).val • P.val = Q.val ↔ u * a = b := by
    constructor
    · intro h
      apply Units.ext
      have h' := congrArg E h
      rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, ← ha, ← hb] at h'
      exact h'
    · intro h
      apply E.injective
      rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, ← ha, ← hb]
      exact congrArg Units.val h
  refine ⟨b * a⁻¹, (hiff _).mpr (by simp [mul_assoc]), ?_⟩
  intro u hu
  calc
    u = (u * a) * a⁻¹ := by simp [mul_assoc]
    _ = b * a⁻¹ := by rw [(hiff u).mp hu]

#print axioms isSeparable_verschiebungPower_of_ordinary
#print axioms card_kernel_of_ordinary
#print axioms nonempty_kernel_addEquiv_zmod_of_ordinary
#print axioms card_generators_of_ordinary
#print axioms existsUnique_unit_sends_generator_to_generator

end IgusaOrdinaryFiber
