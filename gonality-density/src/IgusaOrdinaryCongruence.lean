import IgusaOrdinaryScheme
import Mathlib.Data.ZMod.Units

/-! # The ordinary geometric fibres in Lemma 7.1(b)

For successive positive Igusa levels the congruence subgroup of the upper
unit group acts simply transitively on the generators with a given image.
We use the existing Verschiebung kernels and their actual transition map.
-/

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry MonoidalCategory MonObj

universe u

namespace IgusaOrdinaryCongruence

open IgusaOrdinaryScheme

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) (p : ℕ) [Fact p.Prime]
variable (hS : (p : Γ(S, ⊤)) = 0) (hOrd : IsGeometricallyOrdinary E p)
variable {K : Type u} [Field K] [IsAlgClosed K] (a : Spec (.of K) ⟶ S)

include hOrd

private theorem card_kernel_points (r : ℕ) :
    Nat.card (Over.mk a ⟶ (levelKernel E p hS r).X) = p ^ r := by
  let X := (levelKernel E p hS r).X
  let f := X.hom
  have : IsFinite f := levelKernel_isFinite E p hS r
  have : Flat f := levelKernel_flat E p hS r
  have : Etale f := levelKernel_etale E p hS (step_etale_of_isGeometricallyOrdinary E p hS hOrd) r
  let equiv : (Over.mk a ⟶ X) ≃ (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (pullback.snd f a)) :=
    { toFun g := Over.homMk (pullback.lift g.left (𝟙 _) (by rw [Category.id_comp]; exact Over.w g)) (by simp)
      invFun t := Over.homMk (t.left ≫ pullback.fst f a) (by
        have ht : t.left ≫ pullback.snd f a = 𝟙 _ := Over.w t
        change (t.left ≫ pullback.fst f a) ≫ f = a
        rw [Category.assoc, pullback.condition, ← Category.assoc, ht, Category.id_comp])
      left_inv _ := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
      right_inv t := by
        apply Over.OverMorphism.ext
        apply pullback.hom_ext
        · simp
        · simpa using (Over.w t).symm }
  let x : Spec (.of K) := IsLocalRing.closedPoint K
  rw [Nat.card_congr equiv, Scheme.Hom.natCard_eq_finrank_of_etale _ x,
    Scheme.Hom.finrank_pullback_snd]
  exact levelKernel_finrank E p hS r _

/-- The order of the class obtained by forgetting one Igusa level. -/
theorem orderOf_forget_generator (n : ℕ) (P : Over.mk a ⟶ (levelKernel E p hS (n + 2)).X)
    (hP : P.left (IsLocalRing.closedPoint K) ∈ generatorOpen E p hS (n + 1)) :
    orderOf (P ≫ (forget E p hS (n + 1)).hom.hom) = p ^ (n + 1) := by
  let hEt := step_etale_of_isGeometricallyOrdinary E p hS hOrd
  apply (mem_generatorOpen_iff_orderOf E p hS hEt a n _).mp
  change P.left (IsLocalRing.closedPoint K) ∈
    (forget E p hS (n + 1)).hom.hom.left ⁻¹ᵁ generatorOpen E p hS n
  rwa [generatorOpen_preimage E p hS hEt n]

/-- The kernel of reduction of units between successive positive Igusa levels. -/
abbrev transitionKernel (p n : ℕ) :=
  (ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (n + 1)))).ker

omit hOrd in
/-- The order of the subgroup acting along a single ordinary transition fibre. -/
theorem card_transitionKernel (n : ℕ) : Nat.card (transitionKernel p n) = p := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (n + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h := Subgroup.card_ker_mul_card_of_surjective
    (ZMod.unitsMap_surjective (pow_dvd_pow p (Nat.le_succ (n + 1))))
  change Nat.card (transitionKernel p n) * Nat.card (ZMod (p ^ (n + 1)))ˣ =
    Nat.card (ZMod (p ^ (n + 2)))ˣ at h
  simp only [Nat.card_eq_fintype_card (α := (ZMod _)ˣ), ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ hp] at h
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (pow_pos hp.pos n) (Nat.sub_pos_of_lt hp.one_lt))
  calc
    _ = p ^ (n + 1) * (p - 1) := h
    _ = _ := by ring

omit hOrd in
private theorem mem_transitionKernel_iff (n : ℕ) (u : (ZMod (p ^ (n + 2)))ˣ) :
    u ∈ transitionKernel p n ↔ (u : ZMod (p ^ (n + 2))).val ≡ 1 [MOD p ^ (n + 1)] := by
  have : NeZero (p ^ (n + 2)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [MonoidHom.mem_ker, ← Units.val_inj, ZMod.unitsMap_val, Units.val_one]
  rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ (n + 2))),
    ZMod.cast_natCast (pow_dvd_pow p (Nat.le_succ (n + 1))), ZMod.val_natCast_of_lt (ZMod.val_lt _)]
  simpa only [Nat.cast_one] using ZMod.natCast_eq_natCast_iff (u : ZMod (p ^ (n + 2))).val 1 (p ^ (n + 1))

/-- Lemma 7.1(b) on ordinary geometric points. Every point in the fibre of a
chosen generator is obtained by a unique unit congruent to one downstairs. -/
theorem forget_eq_iff_existsUnique_congruenceUnit (n : ℕ)
    (P Q : Over.mk a ⟶ (levelKernel E p hS (n + 2)).X)
    (hP : P.left (IsLocalRing.closedPoint K) ∈ generatorOpen E p hS (n + 1)) :
    Q ≫ (forget E p hS (n + 1)).hom.hom = P ≫ (forget E p hS (n + 1)).hom.hom ↔
      ∃! u : transitionKernel p n, P ^ (u.val.val.val) = Q := by
  let G := Over.mk a ⟶ (levelKernel E p hS (n + 2)).X
  let upper := p ^ (n + 2)
  let lower := p ^ (n + 1)
  have hp : p.Prime := Fact.out
  have hu : 0 < upper := pow_pos hp.pos _
  have : NeZero upper := ⟨hu.ne'⟩
  have hcard : Nat.card G = upper := card_kernel_points E p hS hOrd a _
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ hu.ne')
  have horder : orderOf P = upper :=
    (mem_generatorOpen_iff_orderOf E p hS (step_etale_of_isGeometricallyOrdinary E p hS hOrd) a _ P).mp hP
  let power : ZMod upper → G := fun b ↦ P ^ b.val
  have hinj : Function.Injective power := by
    intro b c h
    have he := pow_eq_pow_iff_modEq.mp h
    rw [horder, ← ZMod.natCast_eq_natCast_iff] at he
    simpa using he
  have hsurj := (hinj.bijective_of_nat_card_le (by rw [hcard, Nat.card_eq_fintype_card, ZMod.card])).surjective
  have hfix (m : ℕ) : (P ^ m) ≫ (forget E p hS (n + 1)).hom.hom =
      P ≫ (forget E p hS (n + 1)).hom.hom ↔ m ≡ 1 [MOD lower] := by
    rw [MonObj.pow_comp]
    conv_lhs => rhs; rw [← pow_one (P ≫ _)]
    rw [pow_eq_pow_iff_modEq, orderOf_forget_generator E p hS hOrd a n P hP]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := hsurj Q
    have hmod := (hfix b.val).mp (by rwa [← hb] at h)
    have hpdiv : p ∣ lower := dvd_pow_self p (Nat.succ_ne_zero n)
    have hc : b.val.Coprime upper := by
      apply Nat.Coprime.pow_right
      exact (hp.coprime_iff_not_dvd.mpr (fun hd ↦ hp.not_dvd_one ((hmod.dvd_iff hpdiv).mp hd))).symm
    let unit := ZMod.unitOfCoprime b.val hc
    have hval : unit.val = b := by simp [unit]
    let u : transitionKernel p n := ⟨unit, (mem_transitionKernel_iff p n unit).mpr (hval ▸ hmod)⟩
    have huval : u.val.val = b := hval
    refine ⟨u, ?_, ?_⟩
    · exact (congrArg power huval).trans hb
    · intro v hv
      apply Subtype.ext
      apply Units.ext
      apply hinj
      exact hv.trans (huval ▸ hb.symm)
  · rintro ⟨u, huQ, _⟩
    rw [← huQ]
    exact (hfix _).mpr ((mem_transitionKernel_iff p n u.val).mp u.property)

/-- The kernel point underlying a point of the open scheme of Igusa generators. -/
noncomputable abbrev toKernelPoint (r : ℕ) (P : Over.mk a ⟶ Over.mk (generatorStructureMap E p hS r)) :
    Over.mk a ⟶ (levelKernel E p hS (r + 1)).X :=
  Over.homMk (P.left ≫ (generatorOpen E p hS r).ι) (by
    rw [Category.assoc]; exact Over.w P)

/-- The fibre criterion on the generator schemes themselves. -/
theorem generatorForget_eq_iff_existsUnique_congruenceUnit (n : ℕ)
    (P Q : Over.mk a ⟶ Over.mk (generatorStructureMap E p hS (n + 1))) :
    let hEt := step_etale_of_isGeometricallyOrdinary E p hS hOrd
    Q.left ≫ generatorForget E p hS hEt n = P.left ≫ generatorForget E p hS hEt n ↔
      ∃! u : transitionKernel p n,
        toKernelPoint E p hS a (n + 1) P ^ u.val.val.val = toKernelPoint E p hS a (n + 1) Q := by
  dsimp only
  let hEt := step_etale_of_isGeometricallyOrdinary E p hS hOrd
  have hP : (toKernelPoint E p hS a (n + 1) P).left (IsLocalRing.closedPoint K) ∈
      generatorOpen E p hS (n + 1) := by
    change ((generatorOpen E p hS (n + 1)).ι (P.left (IsLocalRing.closedPoint K))) ∈ _
    exact (P.left (IsLocalRing.closedPoint K)).property
  rw [← forget_eq_iff_existsUnique_congruenceUnit E p hS hOrd a n _ _ hP]
  rw [← cancel_mono (generatorOpen E p hS n).ι]
  simp only [Category.assoc, generatorForget_ι E p hS hEt n]
  exact ⟨fun h ↦ Over.OverMorphism.ext (by simpa [toKernelPoint] using h),
    fun h ↦ by simpa [toKernelPoint] using congrArg (fun t ↦ t.left) h⟩

end IgusaOrdinaryCongruence
