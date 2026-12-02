import Mathlib.Algebra.Module.Rat
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Fiber
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois
import TauCeti.FieldTheory.Galois.FiniteIndex
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure

/-!
# Cyclic subgroup and generator counts for Theorem 1.5

For a positive tower level written as `k + 1`, the cyclic subgroups of order
`2 ^ (k + 1)` in rank-two torsion number `3 * 2 ^ k`. Each has `2 ^ k`
generators. The Galois group acts through the coefficient action on affine torsion.
The stabilizer is open, and the two successive finite orbits bound the degree of an
intermediate field fixed by their nested stabilizers, including over an infinite Galois
extension. For a descended isogeny, the second action is the coefficient action on
the geometric dual kernel. The relative fixed field fixes the chosen generator and
has degree at most `6 * 3 * 4 ^ k` over the rationals.

Checked with Lean 4.37.0-rc1 against Tau Ceti commit
`0f7badd622bda95ada899548faae284fd15f0cde`. From that checkout run
`lake env lean /absolute/path/to/TwoPowerIsogenyOrbit.lean`.

-/

namespace GonalityTwoPowerOrbit

open scoped Classical

/-- Elements of exact additive order n. -/
def ElementsOfOrder (G : Type*) [AddMonoid G] (n : ℕ) :=
  {x : G // addOrderOf x = n}

/-- Cyclic additive subgroups of order n. -/
def CyclicSubgroupsOfOrder (G : Type*) [AddGroup G] (n : ℕ) :=
  {H : AddSubgroup G // IsAddCyclic H ∧ Nat.card H = n}

instance {G : Type*} [AddMonoid G] [Finite G] (n : ℕ) :
    Finite (ElementsOfOrder G n) :=
  inferInstanceAs (Finite {x : G // addOrderOf x = n})

instance {G : Type*} [AddGroup G] [Finite G] (n : ℕ) :
    Finite (CyclicSubgroupsOfOrder G n) := by
  have : Finite (AddSubgroup G) :=
    Finite.of_injective (fun H : AddSubgroup G ↦ (H : Set G)) SetLike.coe_injective
  exact inferInstanceAs (Finite {H : AddSubgroup G // IsAddCyclic H ∧ Nat.card H = n})

/-- A cyclic group of cardinality n has exactly φ(n) elements of exact order n. -/
theorem natCard_elementsOfOrder_of_isAddCyclic {G : Type*} [AddGroup G] [Finite G]
    [IsAddCyclic G] {n : ℕ} (hn : Nat.card G = n) :
    Nat.card (ElementsOfOrder G n) = n.totient := by
  let := Fintype.ofFinite G
  have hcard : Fintype.card G = n := (Nat.card_eq_fintype_card).symm.trans hn
  have he : ElementsOfOrder G n ≃ (↑(Finset.univ.filter (fun x : G ↦ addOrderOf x = n)) : Type _) :=
    Equiv.subtypeEquivRight fun x ↦ by simp
  rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact IsAddCyclic.card_addOrderOf_eq_totient (hcard ▸ (dvd_rfl : n ∣ n))

/-- Each element of full order in a cyclic subgroup generates that subgroup. -/
theorem zmultiples_eq_of_addOrderOf_eq_card {G : Type*} [AddGroup G] [Finite G]
    (H : AddSubgroup G) (x : H) (hx : addOrderOf x = Nat.card H) :
    AddSubgroup.zmultiples (x : G) = H := by
  apply SetLike.coe_injective
  apply Set.eq_of_subset_of_ncard_le (AddSubgroup.zmultiples_le.mpr x.property)
  change Nat.card H ≤ Nat.card (AddSubgroup.zmultiples (x : G))
  rw [Nat.card_zmultiples, AddSubgroup.addOrderOf_coe, hx]

/-- Partition the elements of order n by the cyclic subgroup that they generate. -/
noncomputable def elementsOfOrderEquivSigma {G : Type*} [AddGroup G] [Finite G] (n : ℕ) :
    ElementsOfOrder G n ≃
      Σ H : CyclicSubgroupsOfOrder G n, ElementsOfOrder H.val n := by
  let toElement (H : Σ H : CyclicSubgroupsOfOrder G n, ElementsOfOrder H.val n) :
      ElementsOfOrder G n :=
    ⟨H.2.val.val, (AddSubgroup.addOrderOf_coe H.2.val).trans H.2.property⟩
  refine (Equiv.ofBijective toElement ⟨?_, ?_⟩).symm
  · rintro ⟨H, x⟩ ⟨J, y⟩ h
    have hxy : x.val.val = y.val.val := congrArg Subtype.val h
    have hx := zmultiples_eq_of_addOrderOf_eq_card H.val x.val (x.property.trans H.property.2.symm)
    have hy := zmultiples_eq_of_addOrderOf_eq_card J.val y.val (y.property.trans J.property.2.symm)
    have hHJ : H = J := Subtype.ext (hx.symm.trans ((congrArg AddSubgroup.zmultiples hxy).trans hy))
    subst J
    exact congrArg (Sigma.mk H) (Subtype.ext (Subtype.ext hxy))
  · intro x
    let H : AddSubgroup G := AddSubgroup.zmultiples x.val
    let Hn : CyclicSubgroupsOfOrder G n :=
      ⟨H, inferInstanceAs (IsAddCyclic (AddSubgroup.zmultiples x.val)),
        (Nat.card_zmultiples x.val).trans x.property⟩
    let y : H := ⟨x.val, AddSubgroup.mem_zmultiples x.val⟩
    have hy : addOrderOf y = n := (AddSubgroup.addOrderOf_coe y).symm.trans x.property
    exact ⟨⟨Hn, ⟨y, hy⟩⟩, rfl⟩

/-- Counting generators by fibers of the map from elements to cyclic subgroups. -/
theorem natCard_elementsOfOrder_eq_mul {G : Type*} [AddGroup G] [Finite G] (n : ℕ) :
    Nat.card (ElementsOfOrder G n) = Nat.card (CyclicSubgroupsOfOrder G n) * n.totient := by
  let := Fintype.ofFinite (CyclicSubgroupsOfOrder G n)
  rw [Nat.card_congr (elementsOfOrderEquivSigma n), Nat.card_sigma]
  have h (H : CyclicSubgroupsOfOrder G n) : Nat.card (ElementsOfOrder H.val n) = n.totient := by
    have : IsAddCyclic H.val := H.property.1
    exact natCard_elementsOfOrder_of_isAddCyclic H.property.2
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, Nat.cast_id]

/-- In a cyclic group of order 2m, the elements killed by m form the subgroup
generated by 2. -/
private theorem natCard_killed_half_zmod (m : ℕ) (hm : 0 < m) :
    Nat.card {x : ZMod (2 * m) // m • x = 0} = m := by
  have hn : 2 * m ≠ 0 := Nat.mul_ne_zero (by decide) hm.ne'
  let : NeZero (2 * m) := ⟨hn⟩
  have hkill (x : ZMod (2 * m)) : m • x = 0 ↔ 2 ∣ x.val := by
    calc
      m • x = 0 ↔ ((m * x.val : ℕ) : ZMod (2 * m)) = 0 := by
        simp only [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
      _ ↔ (2 * m) ∣ m * x.val := ZMod.natCast_eq_zero_iff _ _
      _ ↔ 2 ∣ x.val := by
        simpa only [Nat.mul_comm m 2] using (Nat.mul_dvd_mul_iff_left hm : m * 2 ∣ m * x.val ↔ 2 ∣ x.val)
  have hmem (x : ZMod (2 * m)) :
      m • x = 0 ↔ x ∈ AddSubgroup.zmultiples (2 : ZMod (2 * m)) := by
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := (hkill x).mp hx
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(a : ℤ), ?_⟩
      rw [natCast_zsmul, nsmul_eq_mul]
      change (a : ZMod (2 * m)) * ((2 : ℕ) : ZMod (2 * m)) = x
      calc
        _ = ((2 : ℕ) : ZMod (2 * m)) * (a : ZMod (2 * m)) := mul_comm _ _
        _ = x := by rw [← Nat.cast_mul, ← ha, ZMod.natCast_zmod_val]
    · intro hx
      have hle : AddSubgroup.zmultiples (2 : ZMod (2 * m)) ≤
          AddSubgroup.torsionBy (ZMod (2 * m)) (m : ℤ) := by
        apply AddSubgroup.zmultiples_le.mpr
        change (m : ℤ) • (2 : ZMod (2 * m)) = 0
        rw [natCast_zsmul, nsmul_eq_mul]
        change (m : ZMod (2 * m)) * ((2 : ℕ) : ZMod (2 * m)) = 0
        rw [← Nat.cast_mul, Nat.mul_comm m 2, ZMod.natCast_self]
      have hx' := hle hx
      change (m : ℤ) • x = 0 at hx'
      simpa only [natCast_zsmul] using hx'
  rw [Nat.card_congr (Equiv.subtypeEquivRight hmem), Nat.card_zmultiples]
  change addOrderOf ((2 : ℕ) : ZMod (2 * m)) = m
  rw [ZMod.addOrderOf_coe 2 hn, Nat.gcd_eq_right (show 2 ∣ 2 * m from dvd_mul_right 2 m),
    Nat.mul_div_cancel_left m (by decide)]

/-- Counting pairs of maximal order by excluding the pairs killed by the preceding
power of two. -/
theorem natCard_elementsOfOrder_twoPower_prod (k : ℕ) :
    Nat.card (ElementsOfOrder (ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1))) (2 ^ (k + 1))) =
      3 * 2 ^ k * 2 ^ k := by
  let m := 2 ^ k
  have hm : 0 < m := by positivity
  have hn : 2 * m ≠ 0 := Nat.mul_ne_zero (by decide) hm.ne'
  let : NeZero (2 * m) := ⟨hn⟩
  rw [show 2 ^ (k + 1) = 2 * m by simp [pow_succ, m, mul_comm]]
  let G := ZMod (2 * m) × ZMod (2 * m)
  let P (x : G) := m • x = 0
  have hfull (x : G) : addOrderOf x = 2 * m ↔ ¬ P x := by
    have hx : (2 * m) • x = 0 := by
      change ((2 * m) • x.1, (2 * m) • x.2) = (0, 0)
      simp [nsmul_eq_mul]
    have hd : addOrderOf x ∣ 2 ^ (k + 1) := by
      rw [show 2 ^ (k + 1) = 2 * m by simp [pow_succ, m, mul_comm]]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx
    obtain ⟨j, hj, hjx⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    constructor
    · intro he hp
      have hdm : 2 * m ∣ m := he ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hp
      have := Nat.le_of_dvd hm hdm
      omega
    · intro hx
      by_cases h : j = k + 1
      · simp [hjx, h, m, pow_succ, mul_comm]
      · have hd' : addOrderOf x ∣ m :=
          hjx ▸ pow_dvd_pow 2 (show j ≤ k by omega)
        exact (hx (addOrderOf_dvd_iff_nsmul_eq_zero.mp hd')).elim
  have hsmall : Nat.card {x : G // P x} = m * m := by
    have hP (x : G) : P x ↔ x ∈
        {a : ZMod (2 * m) | m • a = 0} ×ˢ {a : ZMod (2 * m) | m • a = 0} := by
      change ((m • x.1, m • x.2) = (0, 0)) ↔ (m • x.1 = 0 ∧ m • x.2 = 0)
      simp only [Prod.mk.injEq]
    rw [Nat.card_congr (Equiv.subtypeEquivRight hP), Nat.card_congr (Equiv.Set.prod _ _),
      Nat.card_prod]
    change Nat.card {x : ZMod (2 * m) // m • x = 0} *
      Nat.card {x : ZMod (2 * m) // m • x = 0} = m * m
    rw [natCard_killed_half_zmod m hm]
  have ht : Nat.card G = (2 * m) * (2 * m) := by
    change Nat.card (ZMod (2 * m) × ZMod (2 * m)) = _
    rw [Nat.card_prod, Nat.card_zmod]
  have hcomp : Nat.card {x : G // ¬ P x} = Nat.card G - Nat.card {x : G // P x} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  change Nat.card {x : G // addOrderOf x = 2 * m} = _
  rw [Nat.card_congr (Equiv.subtypeEquivRight hfull), hcomp, hsmall, ht]
  change (2 * m) * (2 * m) - m * m = 3 * m * m
  have heq : (2 * m) * (2 * m) = 3 * m * m + m * m := by ring
  rw [heq, Nat.add_sub_cancel]

/-- Every cyclic group of order 2^(k+1) has 2^k generators. -/
theorem natCard_generators_twoPower {G : Type*} [AddGroup G] [Finite G] [IsAddCyclic G]
    (k : ℕ) (h : Nat.card G = 2 ^ (k + 1)) :
    Nat.card (ElementsOfOrder G (2 ^ (k + 1))) = 2 ^ k := by
  rw [natCard_elementsOfOrder_of_isAddCyclic h, Nat.totient_prime_pow_succ Nat.prime_two]
  simp

/-- The exact cyclic subgroup count for any model of rank-two 2^(k+1)-torsion. -/
theorem natCard_cyclicSubgroups_twoPower_of_addEquiv {G : Type*} [AddGroup G] (k : ℕ)
    (e : G ≃+ ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1))) :
    Nat.card (CyclicSubgroupsOfOrder G (2 ^ (k + 1))) = 3 * 2 ^ k := by
  have : Finite G := Finite.of_injective e e.injective
  have he : ElementsOfOrder G (2 ^ (k + 1)) ≃
      ElementsOfOrder (ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1))) (2 ^ (k + 1)) :=
    Equiv.subtypeEquiv e.toEquiv fun x ↦ by change _ ↔ addOrderOf (e x) = _; rw [e.addOrderOf_eq]
  apply Nat.mul_right_cancel (show 0 < 2 ^ k by positivity)
  calc
    _ = Nat.card (ElementsOfOrder G (2 ^ (k + 1))) := by
      simp only [natCard_elementsOfOrder_eq_mul, Nat.totient_prime_pow_succ Nat.prime_two,
        show 2 - 1 = 1 by decide, mul_one]
    _ = _ := (Nat.card_congr he).trans (natCard_elementsOfOrder_twoPower_prod k)


/-- The exact count on the geometric two-power torsion of an affine elliptic curve. -/
theorem natCard_cyclicSubgroups_affine_torsion {F : Type*} [Field F] [IsSepClosed F]
    [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic] (k : ℕ)
    (hchar : ((2 ^ (k + 1) : ℕ) : F) ≠ 0) :
    Nat.card (CyclicSubgroupsOfOrder
      (AddSubgroup.torsionBy W.toAffine.Point ((2 ^ (k + 1) : ℕ) : ℤ)) (2 ^ (k + 1))) =
      3 * 2 ^ k := by
  have hT : Nonempty (AddSubgroup.torsionBy W.toAffine.Point ((2 ^ (k + 1) : ℕ) : ℤ) ≃+
      ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1))) := by
    convert W.torsion_addEquiv_prod (2 ^ (k + 1)) hchar
  obtain ⟨e⟩ := hT
  exact natCard_cyclicSubgroups_twoPower_of_addEquiv k e


section Actions

open scoped WeierstrassCurve

/-- Transport a cyclic subgroup along an additive equivalence. -/
noncomputable def mapCyclicSubgroup {G H : Type*} [AddGroup G] [AddGroup H] {n : ℕ}
    (e : G ≃+ H) (C : CyclicSubgroupsOfOrder G n) : CyclicSubgroupsOfOrder H n := by
  let t := C.val.equivMapOfInjective e.toAddMonoidHom e.injective
  have : IsAddCyclic C.val := C.property.1
  exact ⟨C.val.map e.toAddMonoidHom, isAddCyclic_of_surjective t.toAddMonoidHom t.surjective,
    (Nat.card_congr t.toEquiv).symm.trans C.property.2⟩

/-- An action by additive automorphisms permutes cyclic subgroups of each order. -/
@[instance_reducible]
noncomputable def cyclicSubgroupMulAction {Γ G : Type*} [Group Γ] [AddGroup G]
    (ρ : Γ →* Multiplicative (AddAut G)) (n : ℕ) :
    MulAction Γ (CyclicSubgroupsOfOrder G n) where
  smul γ C := mapCyclicSubgroup (Multiplicative.toAdd (ρ γ)) C
  one_smul C := by
    apply Subtype.ext
    change C.val.map (Multiplicative.toAdd (ρ 1)).toAddMonoidHom = C.val
    rw [map_one, toAdd_one]
    exact AddSubgroup.map_id _
  mul_smul γ δ C := by
    apply Subtype.ext
    change C.val.map (Multiplicative.toAdd (ρ (γ * δ))).toAddMonoidHom =
      (C.val.map (Multiplicative.toAdd (ρ δ)).toAddMonoidHom).map
        (Multiplicative.toAdd (ρ γ)).toAddMonoidHom
    rw [map_mul, toAdd_mul, AddSubgroup.map_map]
    rfl

/-- The Galois action on the cyclic subgroups uses the actual coefficient action on
affine elliptic-curve torsion. -/
@[instance_reducible]
noncomputable def affineTorsionCyclicSubgroupAction {K L : Type*} [Field K] [Field L]
    [DecidableEq L] [Algebra K L] (W : WeierstrassCurve K) (n : ℕ) :
    MulAction (L ≃ₐ[K] L) (CyclicSubgroupsOfOrder
      (AddSubgroup.torsionBy (W⁄L).toAffine.Point (n : ℤ)) n) :=
  cyclicSubgroupMulAction (W.torsionGaloisAction (n : ℤ)) n

/-- The coefficient action on the generators of a stable subgroup is induced by the
coefficient action on the ambient group. -/
@[instance_reducible]
noncomputable def elementsOfOrderMulActionOfStable {Γ G : Type*} [Group Γ] [AddGroup G]
    (ρ : Γ →* Multiplicative (AddAut G)) (H : AddSubgroup G)
    (hH : ∀ (γ : Γ) (x : G), x ∈ H → Multiplicative.toAdd (ρ γ) x ∈ H)
    (n : ℕ) : MulAction Γ (ElementsOfOrder H n) where
  smul γ x := by
    let y : H := ⟨Multiplicative.toAdd (ρ γ) x.val.val, hH γ _ x.val.property⟩
    have horder := (Multiplicative.toAdd (ρ γ) : G ≃+ G).addOrderOf_eq x.val.val
    exact ⟨y, (AddSubgroup.addOrderOf_coe y).symm.trans
      (horder.trans ((AddSubgroup.addOrderOf_coe x.val).trans x.property))⟩
  one_smul x := by
    apply Subtype.ext
    apply Subtype.ext
    change Multiplicative.toAdd (ρ 1) x.val.val = x.val.val
    rw [map_one, toAdd_one, AddAut.zero_apply]
  mul_smul γ δ x := by
    apply Subtype.ext
    apply Subtype.ext
    change Multiplicative.toAdd (ρ (γ * δ)) x.val.val =
      Multiplicative.toAdd (ρ γ) (Multiplicative.toAdd (ρ δ) x.val.val)
    rw [map_mul, toAdd_mul, AddAut.add_apply]

end Actions

section FixedField

open IntermediateField

/-- An intermediate field fixed by successive stabilizers in two finite actions has
degree at most the product of the orbit sizes. The extension itself can be infinite. -/
theorem finrank_le_of_nested_finite_orbits {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] {A : Type*} [Finite A] [MulAction (L ≃ₐ[K] L) A] (x : A)
    {B : Type*} [Finite B] [MulAction (MulAction.stabilizer (L ≃ₐ[K] L) x) B] (y : B)
    {E : IntermediateField K L}
    (hE : E ≤ fixedField ((MulAction.stabilizer (MulAction.stabilizer (L ≃ₐ[K] L) x) y).map
      (MulAction.stabilizer (L ≃ₐ[K] L) x).subtype)) :
    Module.finrank K E ≤
      (MulAction.orbit (L ≃ₐ[K] L) x).ncard *
        (MulAction.orbit (MulAction.stabilizer (L ≃ₐ[K] L) x) y).ncard := by
  let H := MulAction.stabilizer (L ≃ₐ[K] L) x
  let J := MulAction.stabilizer H y
  let J' := J.map H.subtype
  have hle : J' ≤ H := by
    rintro _ ⟨a, -, rfl⟩
    exact a.property
  have hrel : J'.relIndex H = J.index := by
    change ((J.map H.subtype).comap H.subtype).index = J.index
    rw [Subgroup.comap_map_eq_self_of_injective Subtype.val_injective]
  have hindex : J'.index = (MulAction.orbit (L ≃ₐ[K] L) x).ncard * (MulAction.orbit H y).ncard := by
    rw [← Subgroup.relIndex_mul_index hle, hrel]
    change J.index * (MulAction.stabilizer (L ≃ₐ[K] L) x).index = _
    rw [show J.index = (MulAction.orbit H y).ncard from MulAction.index_stabilizer H y,
      MulAction.index_stabilizer, mul_comm]
  have hind : J'.index ≠ 0 := by
    rw [hindex]
    exact Nat.mul_ne_zero (Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self x))
      (Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self y))
  have hdiv : Module.finrank K (fixedField J') ∣ J'.index := by
    have htop : fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) = ⊥ := InfiniteGalois.fixedField_bot
    simpa only [htop, IntermediateField.relfinrank_bot_left, Subgroup.relIndex_top_right] using
      (relfinrank_fixedField_dvd_relIndex (le_top : J' ≤ ⊤))
  have hpos : 0 < Module.finrank K (fixedField J') :=
    Nat.pos_of_ne_zero (fun h ↦ hind (Nat.eq_zero_of_zero_dvd (h ▸ hdiv)))
  have : FiniteDimensional K (fixedField J') := Module.finite_of_finrank_pos hpos
  exact (IntermediateField.finrank_le_of_le_right hE).trans
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero hind) hdiv).trans_eq hindex)

/-- Quantitative nested-stabilizer degree bound using the two exact ambient cardinalities. -/
theorem rational_degree_le_of_twoPower_orbit_cardinalities {K L : Type*} [Field K] [Field L]
    [Algebra ℚ K] [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L] [IsGalois K L]
    {A : Type*} [MulAction (L ≃ₐ[K] L) A] (x : A)
    {B : Type*} [MulAction (MulAction.stabilizer (L ≃ₐ[K] L) x) B] (y : B)
    {E : IntermediateField K L}
    (hE : E ≤ fixedField ((MulAction.stabilizer (MulAction.stabilizer (L ≃ₐ[K] L) x) y).map
      (MulAction.stabilizer (L ≃ₐ[K] L) x).subtype))
    (hK : Module.finrank ℚ K = 6) (k : ℕ)
    (hA : Nat.card A = 3 * 2 ^ k) (hB : Nat.card B = 2 ^ k) :
    Module.finrank ℚ E ≤ 6 * 3 * 4 ^ k := by
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; positivity)
  have : Finite B := Nat.finite_of_card_ne_zero (by rw [hB]; positivity)
  have hbound := (finrank_le_of_nested_finite_orbits x y hE).trans
    (Nat.mul_le_mul (Set.ncard_le_card _) (Set.ncard_le_card _))
  calc
    Module.finrank ℚ E = Module.finrank ℚ K * Module.finrank K E :=
      (Module.finrank_mul_finrank ℚ K E).symm
    _ ≤ 6 * ((3 * 2 ^ k) * 2 ^ k) := by
      rw [hK, ← hA, ← hB]
      exact Nat.mul_le_mul_left 6 hbound
    _ = 6 * 3 * 4 ^ k := by rw [show (4 : ℕ) = 2 * 2 by decide, mul_pow]; ac_rfl

end FixedField

section EllipticOrbit

open scoped WeierstrassCurve
open IntermediateField

/-- The subgroup fixing the cyclic torsion subgroup under the coefficient action. -/
noncomputable abbrev affineTorsionCyclicStabilizer {K L : Type*} [Field K] [Field L]
    [DecidableEq L] [Algebra K L] (W : WeierstrassCurve K) (n : ℕ)
    (C : CyclicSubgroupsOfOrder (AddSubgroup.torsionBy (W⁄L).toAffine.Point (n : ℤ)) n) :
    Subgroup (L ≃ₐ[K] L) :=
  let := affineTorsionCyclicSubgroupAction (L := L) W n
  MulAction.stabilizer (L ≃ₐ[K] L) C

/-- An element of a subgroup of Galois automorphisms acts over the subgroup's fixed field. -/
noncomputable def fixedFieldAlgAut {K L : Type*} [Field K] [Field L] [Algebra K L]
    (H : Subgroup (L ≃ₐ[K] L)) : H →* (L ≃ₐ[fixedField H] L) :=
  (fixingSubgroupEquiv (fixedField H)).toMonoidHom.comp <|
    Subgroup.inclusion ((le_fixedField_iff_le_fixingSubgroup (K := fixedField H) (H := H)).mp le_rfl)

@[simp]
theorem fixedFieldAlgAut_apply {K L : Type*} [Field K] [Field L] [Algebra K L]
    (H : Subgroup (L ≃ₐ[K] L)) (σ : H) (a : L) :
    fixedFieldAlgAut H σ a = σ.val a := rfl

/-- A positive-order cyclic subgroup has open stabilizer. To fix it, it suffices to fix
the finite set of coordinates of its points. -/
theorem isOpen_affineTorsionCyclicStabilizer {K L : Type*} [Field K] [Field L]
    [DecidableEq L] [Algebra K L] [IsGalois K L] (W : WeierstrassCurve K) (n : ℕ) (hn : 0 < n)
    (C : CyclicSubgroupsOfOrder (AddSubgroup.torsionBy (W⁄L).toAffine.Point (n : ℤ)) n) :
    IsOpen (affineTorsionCyclicStabilizer W n C : Set (L ≃ₐ[K] L)) := by
  have : Finite C.val := Nat.finite_of_card_ne_zero (by rw [C.property.2]; exact hn.ne')
  let := Fintype.ofFinite C.val
  choose S hS using fun P : C.val ↦ W.exists_finset_pointGaloisAction_eq_self P.val.val
  let D := Finset.univ.biUnion S
  let F := IntermediateField.adjoin K (↑D : Set L)
  have : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin
    (S := (↑D : Set L)) fun x _ ↦ Algebra.IsIntegral.isIntegral x
  refine Subgroup.isOpen_mono (H₁ := F.fixingSubgroup) ?_ F.fixingSubgroup_isOpen
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  have hf (P : C.val) : Multiplicative.toAdd (W.torsionGaloisAction (n : ℤ) σ) P.val = P.val := by
    apply Subtype.ext
    rw [W.torsionGaloisAction_apply_coe]
    exact hS P σ fun x hx ↦ hσ x (IntermediateField.subset_adjoin K _
      (Finset.mem_biUnion.mpr ⟨P, Finset.mem_univ P, hx⟩))
  change mapCyclicSubgroup (Multiplicative.toAdd (W.torsionGaloisAction (n : ℤ) σ)) C = C
  apply Subtype.ext
  change C.val.map (Multiplicative.toAdd (W.torsionGaloisAction (n : ℤ) σ)).toAddMonoidHom = C.val
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change Multiplicative.toAdd (W.torsionGaloisAction (n : ℤ) σ) y ∈ C.val
    rw [hf ⟨y, hy⟩]
    exact hy
  · intro hx
    exact ⟨x, hx, hf ⟨x, hx⟩⟩

/-- Every automorphism over the fixed field of an open subgroup arises from the subgroup. -/
theorem surjective_fixedFieldAlgAut_of_isOpen {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (H : Subgroup (L ≃ₐ[K] L)) (hH : IsOpen (H : Set (L ≃ₐ[K] L))) :
    Function.Surjective (fixedFieldAlgAut H) := by
  intro τ
  let σ := (fixingSubgroupEquiv (fixedField H)).symm τ
  have hσ : σ.val ∈ H := by
    have hmem := σ.property
    change σ.val ∈ (fixedField H).fixingSubgroup at hmem
    simpa only [fixingSubgroup_fixedField_of_isOpen hH] using hmem
  refine ⟨⟨σ.val, hσ⟩, ?_⟩
  have heq : Subgroup.inclusion
      ((le_fixedField_iff_le_fixingSubgroup (K := fixedField H) (H := H)).mp le_rfl)
      ⟨σ.val, hσ⟩ = σ := Subtype.ext rfl
  rw [fixedFieldAlgAut, MonoidHom.comp_apply, heq]
  exact (fixingSubgroupEquiv (fixedField H)).apply_symm_apply τ

/-- Applying the nested stabilizer bound to the actual first action on elliptic
torsion and the exact-order generator action on a cyclic dual kernel. -/
theorem rational_degree_le_of_affine_torsion_stabilizers {K L : Type*} [Field K] [Field L]
    [Algebra ℚ K] [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
    [IsGalois K L] [IsSepClosed L] [DecidableEq L]
    (W : WeierstrassCurve K) [W.IsElliptic] (k : ℕ)
    (C : CyclicSubgroupsOfOrder (AddSubgroup.torsionBy (W⁄L).toAffine.Point
      ((2 ^ (k + 1) : ℕ) : ℤ)) (2 ^ (k + 1)))
    {Q : Type*} [AddGroup Q] [IsAddCyclic Q] (hQ : Nat.card Q = 2 ^ (k + 1))
    [MulAction (affineTorsionCyclicStabilizer W (2 ^ (k + 1)) C) (ElementsOfOrder Q (2 ^ (k + 1)))]
    (q : ElementsOfOrder Q (2 ^ (k + 1))) {E : IntermediateField K L}
    (hE : E ≤ fixedField
      ((MulAction.stabilizer (affineTorsionCyclicStabilizer W (2 ^ (k + 1)) C) q).map
        (affineTorsionCyclicStabilizer W (2 ^ (k + 1)) C).subtype))
    (hK : Module.finrank ℚ K = 6) :
    Module.finrank ℚ E ≤ 6 * 3 * 4 ^ k := by
  let := affineTorsionCyclicSubgroupAction (L := L) W (2 ^ (k + 1))
  have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hQ]; positivity)
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hchar : ((2 ^ (k + 1) : ℕ) : L) ≠ 0 := by
    exact_mod_cast (pow_ne_zero (k + 1) (by decide : (2 : ℕ) ≠ 0))
  exact rational_degree_le_of_twoPower_orbit_cardinalities C q hE hK k
    (natCard_cyclicSubgroups_affine_torsion (W⁄L) k hchar) (natCard_generators_twoPower k hQ)

end EllipticOrbit

section DualKernel

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve
open IntermediateField

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [DecidableEq L]
  {U V : WeierstrassCurve F} [U.IsElliptic] [V.IsElliptic]

/-- The group of points in the geometric kernel of a homomorphism defined over F. -/
noncomputable abbrev geometricPointKernel (f : Hom V.toAffine U.toAffine) : AddSubgroup (V⁄L).toAffine.Point :=
  (f.map (algebraMap F L)).pointMapHom.ker

/-- The geometric point kernel is stable under the coefficient Galois action. -/
theorem pointGaloisAction_mem_geometricPointKernel (f : Hom V.toAffine U.toAffine)
    (σ : L ≃ₐ[F] L) {P : (V⁄L).toAffine.Point} (hP : P ∈ geometricPointKernel f) :
    Multiplicative.toAdd (V.pointGaloisAction σ) P ∈ geometricPointKernel f := by
  have hP' := (Hom.mem_ker_pointMapHom_iff _ _).mp hP
  apply (Hom.mem_ker_pointMapHom_iff _ _).mpr
  rw [V.pointGaloisAction_apply, f.pointMap_map_algebraMap_map, hP']
  exact (Point.map (W' := U.toAffine) σ.toAlgHom).map_zero

/-- A group acting through the coefficient Galois group acts on the full-order
points of a geometric kernel. -/
@[instance_reducible]
noncomputable def geometricPointKernelGeneratorAction {Γ : Type*} [Group Γ]
    (r : Γ →* (L ≃ₐ[F] L)) (f : Hom V.toAffine U.toAffine) (n : ℕ) :
    MulAction Γ (ElementsOfOrder (geometricPointKernel (L := L) f) n) :=
  elementsOfOrderMulActionOfStable (V.pointGaloisAction.comp r) (geometricPointKernel f)
    (fun σ _ hP ↦ pointGaloisAction_mem_geometricPointKernel f (r σ) hP) n

@[simp]
theorem geometricPointKernelGeneratorAction_smul_coe {Γ : Type*} [Group Γ]
    (r : Γ →* (L ≃ₐ[F] L)) (f : Hom V.toAffine U.toAffine) (n : ℕ)
    (σ : Γ) (Q : ElementsOfOrder (geometricPointKernel (L := L) f) n) :
    letI := geometricPointKernelGeneratorAction r f n
    (σ • Q).val.val = Multiplicative.toAdd (V.pointGaloisAction (r σ)) Q.val.val := rfl

omit [V.IsElliptic] in
/-- A ground-field point is fixed by every coefficient automorphism. -/
theorem pointGaloisAction_mapAlong_algebraMap [DecidableEq F] (σ : L ≃ₐ[F] L)
    (P : V.toAffine.Point) :
    Multiplicative.toAdd (V.pointGaloisAction σ)
      (P.mapAlong (algebraMap F L) (algebraMap F L).injective) =
        P.mapAlong (algebraMap F L) (algebraMap F L).injective := by
  erw [V.pointGaloisAction_apply, Point.mapAlong_eq_map, Point.map_map]
  have h : σ.toAlgHom.comp (Algebra.ofId F L) = Algebra.ofId F L :=
    Subsingleton.elim _ _
  rw [h]

/-- Put a chosen point killed by the base-changed dual and of exact order n into
the generator type used by the stabilizer. -/
noncomputable def geometricDualGenerator (ψ : Isogeny U.toAffine V.toAffine)
    (Q : (V⁄L).toAffine.Point) {n : ℕ}
    (hQ : (Hom.ofIsogeny (ψ.map (algebraMap F L)).dual).pointMap Q = 0)
    (horder : addOrderOf Q = n) :
    ElementsOfOrder (geometricPointKernel (L := L) (Hom.ofIsogeny ψ.dual)) n := by
  let q : geometricPointKernel (L := L) (Hom.ofIsogeny ψ.dual) := ⟨Q, by
    apply (Hom.mem_ker_pointMapHom_iff _ _).mpr
    rw [Hom.ofIsogeny_map, Isogeny.dual_map]
    exact hQ⟩
  exact ⟨q, (AddSubgroup.addOrderOf_coe q).symm.trans horder⟩

@[simp]
theorem geometricDualGenerator_val (ψ : Isogeny U.toAffine V.toAffine)
    (Q : (V⁄L).toAffine.Point) {n : ℕ}
    (hQ : (Hom.ofIsogeny (ψ.map (algebraMap F L)).dual).pointMap Q = 0)
    (horder : addOrderOf Q = n) : (geometricDualGenerator ψ Q hQ horder).val.val = Q := rfl

end DualKernel

section MarkedPointField

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve
open IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L] [DecidableEq L]

/-- The geometric stabilizer of a chosen generator is open in the original Galois group,
because it contains the initial stabilizer intersected with the fixers of finitely many
coordinates. -/
theorem isOpen_mapped_geometricKernelGeneratorStabilizer (H : Subgroup (L ≃ₐ[K] L))
    (hH : IsOpen (H : Set (L ≃ₐ[K] L)))
    {U V : WeierstrassCurve (fixedField H)} [U.IsElliptic] [V.IsElliptic]
    (f : Hom V.toAffine U.toAffine) (n : ℕ)
    (q : ElementsOfOrder (geometricPointKernel (L := L) f) n) :
    letI := geometricPointKernelGeneratorAction (fixedFieldAlgAut H) f n
    IsOpen (((MulAction.stabilizer H q).map H.subtype : Subgroup (L ≃ₐ[K] L)) :
      Set (L ≃ₐ[K] L)) := by
  let := geometricPointKernelGeneratorAction (fixedFieldAlgAut H) f n
  change IsOpen (((MulAction.stabilizer H q).map H.subtype : Subgroup (L ≃ₐ[K] L)) :
    Set (L ≃ₐ[K] L))
  obtain ⟨D, hD⟩ := V.exists_finset_pointGaloisAction_eq_self q.val.val
  let M := IntermediateField.adjoin K (↑D : Set L)
  have : FiniteDimensional K M := IntermediateField.finiteDimensional_adjoin
    (S := (↑D : Set L)) fun x _ ↦ Algebra.IsIntegral.isIntegral x
  refine Subgroup.isOpen_mono (H₁ := H ⊓ M.fixingSubgroup) ?_ (hH.inter M.fixingSubgroup_isOpen)
  intro σ hσ
  refine ⟨⟨σ, hσ.1⟩, ?_, rfl⟩
  change (⟨σ, hσ.1⟩ : H) • q = q
  apply Subtype.ext
  apply Subtype.ext
  exact hD _ fun x hx ↦ (IntermediateField.mem_fixingSubgroup_iff M σ).mp hσ.2 x
    (IntermediateField.subset_adjoin K _ hx)

/-- The geometric kernel of the dual of a descended isogeny, computed on the base change,
has order equal to the isogeny degree in characteristic zero. -/
theorem natCard_geometricPointKernel_of_dual {F : Type*} [Field F] [Algebra F L]
    [CharZero L] [IsSepClosed L] {U V : WeierstrassCurve F} [U.IsElliptic] [V.IsElliptic]
    (ψ : Isogeny U.toAffine V.toAffine) :
    Nat.card (geometricPointKernel (L := L) (Hom.ofIsogeny ψ.dual)) = ψ.degree := by
  let φ := (ψ.map (algebraMap F L)).dual
  have hhom :
      ((Hom.ofIsogeny ψ.dual).map (algebraMap F L)).pointMapHom = φ.toPointHom := by
    rw [Hom.ofIsogeny_map, Isogeny.dual_map]
    apply AddMonoidHom.ext
    intro P
    exact Hom.pointMap_ofIsogeny_eq_toPointHom φ P
  change Nat.card (((Hom.ofIsogeny ψ.dual).map (algebraMap F L)).pointMapHom.ker) = _
  rw [hhom]
  exact φ.card_ker_toPointHom_eq_degree.trans (by dsimp only [φ]; rw [Isogeny.degree_dual, Isogeny.degree_map])

variable [Algebra ℚ K] [Algebra ℚ L] [IsScalarTower ℚ K L] [IsSepClosed L]
  (W : WeierstrassCurve K) [W.IsElliptic] (k : ℕ)
  (C : CyclicSubgroupsOfOrder (AddSubgroup.torsionBy (W⁄L).toAffine.Point
    ((2 ^ (k + 1) : ℕ) : ℤ)) (2 ^ (k + 1)))

local notation "H₀" => affineTorsionCyclicStabilizer W (2 ^ (k + 1)) C
local notation "F₀" => fixedField H₀

/-- For the descended quotient isogeny over the fixed field of the cyclic subgroup,
the actual dual-kernel generator gives a fixed field of the asserted degree. Its
fixing automorphisms fix the marked point consisting of the image of a base-field
point plus the generator. -/
theorem exists_markedPoint_fixedField_of_descended_isogeny
    [DecidableEq F₀] {V : WeierstrassCurve F₀} [V.IsElliptic]
    (ψ : Isogeny (W⁄F₀).toAffine V.toAffine) (hψ : ψ.degree = 2 ^ (k + 1))
    (P : (W⁄F₀).toAffine.Point)
    (q : ElementsOfOrder (geometricPointKernel (L := L) (Hom.ofIsogeny ψ.dual)) (2 ^ (k + 1)))
    (hK : Module.finrank ℚ K = 6) :
    let R : (V⁄L).toAffine.Point :=
      (show (V⁄L).toAffine.Point from
        ((Hom.ofIsogeny ψ).pointMap P).mapAlong (algebraMap F₀ L) (algebraMap F₀ L).injective) +
        q.val.val
    ∃ E : IntermediateField K L, F₀ ≤ E ∧ Module.finrank ℚ E ≤ 6 * 3 * 4 ^ k ∧
      ∀ σ : E.fixingSubgroup, ∃ hσ : σ.val ∈ H₀,
        Multiplicative.toAdd (V.pointGaloisAction (fixedFieldAlgAut H₀ ⟨σ.val, hσ⟩)) q.val.val =
          q.val.val ∧
        Multiplicative.toAdd (V.pointGaloisAction (fixedFieldAlgAut H₀ ⟨σ.val, hσ⟩)) R = R := by
  let f := Hom.ofIsogeny ψ.dual
  let R : (V⁄L).toAffine.Point :=
    (show (V⁄L).toAffine.Point from
      ((Hom.ofIsogeny ψ).pointMap P).mapAlong (algebraMap F₀ L) (algebraMap F₀ L).injective) +
      q.val.val
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hcard : Nat.card (geometricPointKernel (L := L) f) = 2 ^ (k + 1) :=
    (natCard_geometricPointKernel_of_dual (L := L) ψ).trans hψ
  have : Finite (geometricPointKernel (L := L) f) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have : IsAddCyclic (geometricPointKernel (L := L) f) :=
    isAddCyclic_of_addOrderOf_eq_card q.val (q.property.trans hcard.symm)
  let := geometricPointKernelGeneratorAction (fixedFieldAlgAut H₀) f (2 ^ (k + 1))
  let J := (MulAction.stabilizer H₀ q).map (Subgroup.subtype H₀)
  let E := fixedField J
  have hJ_le : J ≤ H₀ := by
    rintro _ ⟨σ, -, rfl⟩
    exact σ.property
  have hH : IsOpen (H₀ : Set (L ≃ₐ[K] L)) :=
    isOpen_affineTorsionCyclicStabilizer W _ (by positivity) C
  have hJ : IsOpen (J : Set (L ≃ₐ[K] L)) :=
    isOpen_mapped_geometricKernelGeneratorStabilizer H₀ hH f _ q
  have hdeg : Module.finrank ℚ E ≤ 6 * 3 * 4 ^ k :=
    rational_degree_le_of_affine_torsion_stabilizers W k C hcard q (E := E) le_rfl hK
  change ∃ E : IntermediateField K L, F₀ ≤ E ∧ Module.finrank ℚ E ≤ 6 * 3 * 4 ^ k ∧ _
  refine ⟨E, fixedField_le hJ_le, hdeg, fun σ ↦ ?_⟩
  have hσ : σ.val ∈ J := by
    have h := σ.property
    change σ.val ∈ (fixedField J).fixingSubgroup at h
    simpa only [fixingSubgroup_fixedField_of_isOpen hJ] using h
  rcases hσ with ⟨τ, hτ, hτσ⟩
  have hσH : σ.val ∈ H₀ := by
    change τ.val = σ.val at hτσ
    rw [← hτσ]
    exact τ.property
  have heq : (⟨σ.val, hσH⟩ : H₀) = τ := Subtype.ext hτσ.symm
  refine ⟨hσH, ?_, ?_⟩
  · rw [heq]
    exact congrArg (fun p : ElementsOfOrder (geometricPointKernel (L := L) f) _ ↦ p.val.val)
      (show τ • q = q from hτ)
  · rw [heq]
    let e := Multiplicative.toAdd (V.pointGaloisAction (fixedFieldAlgAut H₀ τ))
    let P' : (V⁄L).toAffine.Point :=
      ((Hom.ofIsogeny ψ).pointMap P).mapAlong (algebraMap F₀ L) (algebraMap F₀ L).injective
    have hp : e P' = P' :=
      pointGaloisAction_mapAlong_algebraMap (fixedFieldAlgAut H₀ τ) ((Hom.ofIsogeny ψ).pointMap P)
    have hq : e q.val.val = q.val.val :=
      congrArg (fun p : ElementsOfOrder (geometricPointKernel (L := L) f) _ ↦ p.val.val)
        (show τ • q = q from hτ)
    exact (e.map_add P' q.val.val).trans (congrArg₂ (· + ·) hp hq)


end MarkedPointField

section RelativeFixedField

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve
open IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The relative fixed field inside L has the same underlying intermediate field
as the fixed field for the mapped subgroup of the original Galois group. -/
theorem restrictScalars_fixedField_map_fixedFieldAlgAut
    (H : Subgroup (L ≃ₐ[K] L)) (J : Subgroup H) :
    (fixedField (J.map (fixedFieldAlgAut H))).restrictScalars K =
      fixedField (J.map H.subtype) := by
  ext x
  change x ∈ fixedField (J.map (fixedFieldAlgAut H)) ↔ x ∈ fixedField (J.map H.subtype)
  simp only [mem_fixedField_iff]
  constructor
  · intro hx _ hσ
    obtain ⟨σ, hσ, rfl⟩ := hσ
    exact hx (fixedFieldAlgAut H σ) ⟨σ, hσ, rfl⟩
  · intro hx _ hσ
    obtain ⟨σ, hσ, rfl⟩ := hσ
    exact hx σ.val ⟨σ, hσ, rfl⟩

/-- Viewed over the rationals, the two fixed-field representations have equal degree. -/
theorem rational_finrank_fixedField_map_fixedFieldAlgAut [Algebra ℚ K] [Algebra ℚ L]
    [IsScalarTower ℚ K L] [CharZero L] (H : Subgroup (L ≃ₐ[K] L)) (J : Subgroup H) :
    Module.finrank ℚ (fixedField (J.map (fixedFieldAlgAut H))) =
      Module.finrank ℚ (fixedField (J.map H.subtype)) := by
  let M := fixedField (J.map (fixedFieldAlgAut H))
  have h : Module.finrank ℚ M = Module.finrank ℚ (M.restrictScalars K) := by
    let I : Module ℚ M := inferInstance
    let I' : Module ℚ M := inferInstanceAs (Module ℚ (M.restrictScalars K))
    change @Module.finrank ℚ M _ _ I = @Module.finrank ℚ M _ _ I'
    exact congrArg (@Module.finrank ℚ M _ _) (Subsingleton.elim I I')
  exact h.trans (congrArg (fun E : IntermediateField K L ↦ Module.finrank ℚ E)
    (restrictScalars_fixedField_map_fixedFieldAlgAut H J))

variable [DecidableEq L]

/-- The generator stabilizer viewed as a subgroup of the Galois group over the
fixed field of the original subgroup. -/
noncomputable abbrev relativeGeometricKernelGeneratorStabilizer (H : Subgroup (L ≃ₐ[K] L))
    {U V : WeierstrassCurve (fixedField H)} [U.IsElliptic] [V.IsElliptic]
    (f : Hom V.toAffine U.toAffine) (n : ℕ)
    (q : ElementsOfOrder (geometricPointKernel (L := L) f) n) :
    Subgroup (L ≃ₐ[fixedField H] L) :=
  letI := geometricPointKernelGeneratorAction (fixedFieldAlgAut H) f n
  (MulAction.stabilizer H q).map (fixedFieldAlgAut H)

/-- The relative stabilizer fixes the chosen generator under the actual affine point map. -/
theorem relativeGeometricKernelGeneratorStabilizer_fixes (H : Subgroup (L ≃ₐ[K] L))
    {U V : WeierstrassCurve (fixedField H)} [U.IsElliptic] [V.IsElliptic]
    (f : Hom V.toAffine U.toAffine) (n : ℕ)
    (q : ElementsOfOrder (geometricPointKernel (L := L) f) n)
    (σ : L ≃ₐ[fixedField H] L)
    (hσ : σ ∈ relativeGeometricKernelGeneratorStabilizer H f n q) :
    Point.map σ.toAlgHom q.val.val = q.val.val := by
  let := geometricPointKernelGeneratorAction (fixedFieldAlgAut H) f n
  obtain ⟨τ, hτ, rfl⟩ := hσ
  rw [← V.pointGaloisAction_apply]
  exact congrArg (fun p : ElementsOfOrder (geometricPointKernel (L := L) f) n ↦ p.val.val)
    (show τ • q = q from hτ)

variable [Algebra ℚ K] [Algebra ℚ L] [IsScalarTower ℚ K L] [CharZero L]
  [IsGalois K L] [IsSepClosed L]
  (W : WeierstrassCurve K) [W.IsElliptic] (k : ℕ)
  (C : CyclicSubgroupsOfOrder (AddSubgroup.torsionBy (W⁄L).toAffine.Point
    ((2 ^ (k + 1) : ℕ) : ℤ)) (2 ^ (k + 1)))

local notation "H₀" => affineTorsionCyclicStabilizer W (2 ^ (k + 1)) C
local notation "F₀" => fixedField H₀

/-- The relative fixed field used to descend the marked point is finite over the
field of the quotient and has absolute degree at most 6·3·4^k. This uses the actual
cyclic elliptic torsion subgroup and the geometric kernel of the descended dual isogeny. -/
theorem rational_degree_le_of_descended_dual_generator
    {V : WeierstrassCurve F₀} [V.IsElliptic]
    (ψ : Isogeny (W⁄F₀).toAffine V.toAffine) (hψ : ψ.degree = 2 ^ (k + 1))
    (q : ElementsOfOrder (geometricPointKernel (L := L) (Hom.ofIsogeny ψ.dual)) (2 ^ (k + 1)))
    (hK : Module.finrank ℚ K = 6) :
    let M := fixedField (relativeGeometricKernelGeneratorStabilizer H₀
      (Hom.ofIsogeny ψ.dual) (2 ^ (k + 1)) q)
    FiniteDimensional ℚ F₀ ∧ FiniteDimensional F₀ M ∧ Module.finrank ℚ M ≤ 6 * 3 * 4 ^ k := by
  let f := Hom.ofIsogeny ψ.dual
  let := geometricPointKernelGeneratorAction (fixedFieldAlgAut H₀) f (2 ^ (k + 1))
  let J := MulAction.stabilizer H₀ q
  let M := fixedField (relativeGeometricKernelGeneratorStabilizer H₀ f (2 ^ (k + 1)) q)
  let M₀ := fixedField (J.map (Subgroup.subtype H₀))
  change FiniteDimensional ℚ F₀ ∧ FiniteDimensional F₀ M ∧ Module.finrank ℚ M ≤ 6 * 3 * 4 ^ k
  have : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by rw [hK]; decide)
  have hcard : Nat.card (geometricPointKernel (L := L) f) = 2 ^ (k + 1) :=
    (natCard_geometricPointKernel_of_dual (L := L) ψ).trans hψ
  have : Finite (geometricPointKernel (L := L) f) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have : IsAddCyclic (geometricPointKernel (L := L) f) :=
    isAddCyclic_of_addOrderOf_eq_card q.val (q.property.trans hcard.symm)
  have hH : IsOpen (H₀ : Set (L ≃ₐ[K] L)) :=
    isOpen_affineTorsionCyclicStabilizer W _ (by positivity) C
  have : FiniteDimensional K F₀ := finiteDimensional_fixedField_of_isOpen hH
  have hJindex : J.index ≠ 0 := by
    rw [show J.index = (MulAction.orbit H₀ q).ncard from MulAction.index_stabilizer H₀ q]
    exact Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self q)
  let J' := J.map (fixedFieldAlgAut H₀)
  have hJ'index : J'.index ≠ 0 :=
    ne_zero_of_dvd_ne_zero hJindex (J.index_map_dvd (surjective_fixedFieldAlgAut_of_isOpen H₀ hH))
  have hdiv : Module.finrank F₀ M ∣ J'.index := by
    have htop : fixedField (⊤ : Subgroup (L ≃ₐ[F₀] L)) = ⊥ := InfiniteGalois.fixedField_bot
    simpa only [htop, IntermediateField.relfinrank_bot_left, Subgroup.relIndex_top_right] using
      (relfinrank_fixedField_dvd_relIndex (le_top : J' ≤ ⊤))
  have hM : FiniteDimensional F₀ M := Module.finite_of_finrank_pos
    (Nat.pos_of_ne_zero (fun h ↦ hJ'index (Nat.eq_zero_of_zero_dvd (h ▸ hdiv))))
  have heq : Module.finrank ℚ M = Module.finrank ℚ M₀ :=
    rational_finrank_fixedField_map_fixedFieldAlgAut H₀ J
  refine ⟨FiniteDimensional.trans ℚ K F₀, hM, ?_⟩
  rw [heq]
  exact rational_degree_le_of_affine_torsion_stabilizers W k C hcard q (E := M₀) le_rfl hK

end RelativeFixedField

#print axioms natCard_elementsOfOrder_of_isAddCyclic
#print axioms elementsOfOrderEquivSigma
#print axioms natCard_elementsOfOrder_eq_mul
#print axioms natCard_elementsOfOrder_twoPower_prod
#print axioms natCard_generators_twoPower
#print axioms natCard_cyclicSubgroups_twoPower_of_addEquiv
#print axioms natCard_cyclicSubgroups_affine_torsion

#print axioms finrank_le_of_nested_finite_orbits
#print axioms rational_degree_le_of_twoPower_orbit_cardinalities

#print axioms affineTorsionCyclicSubgroupAction
#print axioms elementsOfOrderMulActionOfStable

#print axioms fixedFieldAlgAut_apply
#print axioms isOpen_affineTorsionCyclicStabilizer
#print axioms surjective_fixedFieldAlgAut_of_isOpen
#print axioms rational_degree_le_of_affine_torsion_stabilizers

#print axioms pointGaloisAction_mem_geometricPointKernel
#print axioms geometricPointKernelGeneratorAction_smul_coe
#print axioms pointGaloisAction_mapAlong_algebraMap
#print axioms geometricDualGenerator_val

#print axioms isOpen_mapped_geometricKernelGeneratorStabilizer
#print axioms natCard_geometricPointKernel_of_dual
#print axioms exists_markedPoint_fixedField_of_descended_isogeny

#print axioms restrictScalars_fixedField_map_fixedFieldAlgAut
#print axioms rational_finrank_fixedField_map_fixedFieldAlgAut
#print axioms relativeGeometricKernelGeneratorStabilizer_fixes
#print axioms rational_degree_le_of_descended_dual_generator

end GonalityTwoPowerOrbit
