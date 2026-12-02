import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.DivisorPullback
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Place
import TauCeti.AlgebraicGeometry.WeilDivisor.Basic

/-! # The Weil principal function over a split field -/

open TauCeti TauCeti.AlgebraicGeometry TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

namespace IgusaPrescribedPairing

noncomputable section

universe u

variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]

/-- The finite set of rational points killed by an integer invertible on the curve. -/
def splitTorsionPoints {n : ℤ} (hn : (n : F) ≠ 0) : Finset W.toAffine.Point :=
  (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W hn) 0).toFinset

@[simp]
theorem mem_splitTorsionPoints {n : ℤ} (hn : (n : F) ≠ 0) (P : W.toAffine.Point) :
    P ∈ splitTorsionPoints W hn ↔ n • P = 0 := by
  simp [splitTorsionPoints]

/-- The difference between the translated split torsion fibre and the split torsion fibre,
with the divisor indexed by rational points. -/
def splitWeilDivisorOnPoints {n : ℤ} (hn : (n : F) ≠ 0) (R₀ : W.toAffine.Point) :
    WeilDivisor W.toAffine.Point :=
  ∑ S ∈ splitTorsionPoints W hn,
    (WeilDivisor.ofPoint (R₀ + S) - WeilDivisor.ofPoint S)

/-- The split torsion divisor read as a divisor of the elliptic function field. -/
def splitWeilDivisor {n : ℤ} (hn : (n : F) ≠ 0) (R₀ : W.toAffine.Point) :
    Divisor F W.toAffine.FunctionField :=
  WeilDivisor.pushforward (fun P ↦ (pointEquivDegreeOnePlace W.toAffine P).val)
    (splitWeilDivisorOnPoints W hn R₀)

/-- A rational point killed by `n²` provides a principal split Weil divisor whenever
all geometric `n`-torsion points are rational. This construction works over the field
of definition of the split fibre. -/
theorem exists_principal_eq_splitWeilDivisor {n : ℤ} (hn : (n : F) ≠ 0)
    {R₀ Q : W.toAffine.Point} (hR : n • R₀ = Q) (hQ : n • Q = 0)
    (hcard : Nat.card {S : W.toAffine.Point // n • S = 0} = n.natAbs ^ 2) :
    ∃ z : W.toAffine.FunctionFieldˣ,
      Divisor.principal W.toAffine.isFunctionField z = splitWeilDivisor W hn R₀ := by
  classical
  let S := splitTorsionPoints W hn
  let D : (Divisor.degree (k := F) (F := W.toAffine.FunctionField)).ker :=
    ∑ T ∈ S, ⟨_, W.toAffine.ofPoint_sub_ofPoint_mem_ker_degree (R₀ + T) T⟩
  have hσ : W.toAffine.divisorSum D = 0 := by
    simp only [D, map_sum, divisorSum_ofPoint_sub_ofPoint, add_sub_cancel_right]
    rw [Finset.sum_const]
    change S.card • R₀ = 0
    have hS : S.card = n.natAbs ^ 2 := by
      change ((finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W hn) 0).toFinset).card = _
      rwa [← Nat.card_eq_card_finite_toFinset]
    rw [hS, ← natCast_zsmul, Nat.cast_pow, Int.natAbs_sq, sq, mul_smul, hR, hQ]
  obtain ⟨z, hz⟩ := W.toAffine.divisorSum_eq_zero_iff.mp hσ
  refine ⟨z, hz.trans ?_⟩
  simp [D, S, splitWeilDivisor, splitWeilDivisorOnPoints, map_sub, map_sum, WeilDivisor.pushforward_ofPoint]

section BaseChange

variable {L : Type u} [Field L] [DecidableEq L] [IsSepClosed L] (f : F →+* L)

private def splitTorsionPointMap {n : ℤ} :
    {S : W.toAffine.Point // n • S = 0} → {P : (W.map f).toAffine.Point // n • P = 0} :=
  fun S ↦ ⟨Point.mapAlong f f.injective S, by rw [← Point.mapAlong_zsmul, S.property, Point.mapAlong_zero]⟩

omit [W.IsElliptic] [IsSepClosed L] in
private theorem splitTorsionPointMap_injective {n : ℤ} :
    Function.Injective (splitTorsionPointMap W f (n := n)) := fun _ _ h ↦
  Subtype.ext (Point.mapAlong_injective f f.injective (congrArg Subtype.val h))

/-- The expected rational torsion cardinality implies that every `n`-torsion point
of the separably closed extension comes from a rational torsion point. -/
theorem splitTorsion_surjective_of_natCard {n : ℤ} (hn : (n : F) ≠ 0)
    (hc : Nat.card {S : W.toAffine.Point // n • S = 0} = n.natAbs ^ 2)
    (P : (W.map f).toAffine.Point) (hP : n • P = 0) :
    ∃ S : W.toAffine.Point, n • S = 0 ∧ Point.mapAlong f f.injective S = P := by
  have hn' : (n : L) ≠ 0 := by rwa [← map_intCast f, map_ne_zero]
  have hL : Nat.card {S : (W.map f).toAffine.Point // n • S = 0} = n.natAbs ^ 2 :=
    (W.map f).toAffine.natCard_setOf_zsmul_eq_zero hn'
  have hn₀ : n ≠ 0 := fun h ↦ hn (by simp [h])
  have hpos : n.natAbs ^ 2 ≠ 0 := pow_ne_zero _ (Int.natAbs_ne_zero.mpr hn₀)
  let : Finite {S : W.toAffine.Point // n • S = 0} := Nat.finite_of_card_ne_zero (hc.trans_ne hpos)
  let : Finite {S : (W.map f).toAffine.Point // n • S = 0} :=
    Nat.finite_of_card_ne_zero (hL.trans_ne hpos)
  classical
  let : Fintype {S : W.toAffine.Point // n • S = 0} := Fintype.ofFinite _
  let : Fintype {S : (W.map f).toAffine.Point // n • S = 0} := Fintype.ofFinite _
  have hsurj : Function.Surjective (splitTorsionPointMap W f (n := n)) := by
    by_contra h
    have hl := Fintype.card_lt_of_injective_not_surjective _ (splitTorsionPointMap_injective W f) h
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hc, hL] at hl
    exact (Nat.lt_irrefl _) hl
  obtain ⟨S, hS⟩ := hsurj ⟨P, hP⟩
  exact ⟨S, S.property, congrArg Subtype.val hS⟩

/-- A splitting field has the full geometric cardinality of the `n`-torsion fibre. -/
theorem natCard_splitTorsion_of_surjective {n : ℤ} (hn : (n : F) ≠ 0)
    (hs : ∀ P : (W.map f).toAffine.Point, n • P = 0 →
      ∃ S : W.toAffine.Point, n • S = 0 ∧ Point.mapAlong f f.injective S = P) :
    Nat.card {S : W.toAffine.Point // n • S = 0} = n.natAbs ^ 2 := by
  have hsurj : Function.Surjective (splitTorsionPointMap W f (n := n)) := by
    intro P
    obtain ⟨S, hS, hSP⟩ := hs P P.property
    exact ⟨⟨S, hS⟩, Subtype.ext hSP⟩
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨splitTorsionPointMap_injective W f, hsurj⟩)).trans <|
    (W.map f).toAffine.natCard_setOf_zsmul_eq_zero (by rwa [← map_intCast f, map_ne_zero])

/-- When the full `n`-torsion is split already over `F`, a principal function for the
split divisor becomes a principal function for the standard Weil-pairing divisor
under any separably closed extension. -/
theorem principal_map_eq_weilPairingDivisor_of_split {n : ℤ} (hn : (n : F) ≠ 0)
    {R₀ Q : W.toAffine.Point} (hR : n • R₀ = Q)
    (hs : ∀ P : (W.map f).toAffine.Point, n • P = 0 →
      ∃ S : W.toAffine.Point, n • S = 0 ∧ Point.mapAlong f f.injective S = P)
    {z : W.toAffine.FunctionFieldˣ}
    (hz : Divisor.principal W.toAffine.isFunctionField z = splitWeilDivisor W hn R₀) :
    Divisor.principal (W.map f).toAffine.isFunctionField
      (Units.map (FunctionField.map W.toAffine f).toMonoidHom z) =
      weilPairingDivisor (W.map f) (psiFunctionField_ne_zero (W.map f)
        (show (n : L) ≠ 0 by rwa [← map_intCast f, map_ne_zero])) (Point.mapAlong f f.injective Q) := by
  classical
  have hn' : (n : L) ≠ 0 := by rwa [← map_intCast f, map_ne_zero]
  have hR' : n • Point.mapAlong f f.injective R₀ = Point.mapAlong f f.injective Q := by
    rw [← Point.mapAlong_zsmul, hR]
  rw [weilPairingDivisor_eq_sum (W.map f) hn' hR']
  rw [FunctionField.principal_map_eq_pushforward W.toAffine f hz]
  simp only [splitWeilDivisorOnPoints, map_sum, map_sub, WeilDivisor.pushforward_ofPoint,
    Point.mapAlong_add]
  refine Finset.sum_nbij (fun S ↦ Point.mapAlong f f.injective S) (fun S hS ↦ ?_)
    (Point.mapAlong_injective f f.injective).injOn (fun T hT ↦ ?_) fun _ _ ↦ rfl
  · simp only [mem_splitTorsionPoints, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hS ⊢
    rw [← Point.mapAlong_zsmul, hS, Point.mapAlong_zero]
  · simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq] at hT
    obtain ⟨S, hS, hST⟩ := hs T hT
    exact ⟨S, (mem_splitTorsionPoints W hn S).mpr hS, hST⟩

end BaseChange

#print axioms exists_principal_eq_splitWeilDivisor
#print axioms natCard_splitTorsion_of_surjective
#print axioms splitTorsion_surjective_of_natCard
#print axioms principal_map_eq_weilPairingDivisor_of_split

end
end IgusaPrescribedPairing
