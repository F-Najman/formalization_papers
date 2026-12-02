import SectionSixRemark61

/-!
# An auxiliary odd prime for Remark 6.1

A pure two-power level can be enlarged at an odd prime if the starting curve
acquires a point of that odd prime order over an odd-degree extension.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
open SporadicIsogenyDescent CongruenceSubgroup TheoremTwelve Remark61Tower
open ArithmeticFunction
open scoped WeierstrassCurve Classical

namespace Remark61

noncomputable section

section FieldOfDefinition

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  [DecidableEq Ω] [CharZero Ω] [IsSepClosed Ω]

set_option backward.isDefEq.respectTransparency false in
/-- An odd extension with a point of order `q` can be replaced by a subfield
whose degree is odd and at most the number of nonzero geometric `q`-torsion points. -/
theorem exists_small_odd_mark_field (W : WeierstrassCurve K) [W.IsElliptic]
    {q : ℕ} (hq : q.Prime) (L : IntermediateField K Ω) [FiniteDimensional K L]
    (hL : Odd (Module.finrank K L)) (Q : (W⁄L).toAffine.Point) (hQ : addOrderOf Q = q) :
    ∃ (M : IntermediateField K Ω) (_ : FiniteDimensional K M) (R : (W⁄M).toAffine.Point),
      M ≤ L ∧ Module.finrank K M ≤ q ^ 2 - 1 ∧ Odd (Module.finrank K M) ∧ addOrderOf R = q := by
  let Qbar : (W⁄Ω).toAffine.Point := Point.map (W' := W) L.val Q
  have hQbar : addOrderOf Qbar = q :=
    (addOrderOf_injective (Point.map L.val) (Point.map_injective L.val) Q).trans hQ
  let ρ := W.pointGaloisAction (K := Ω)
  let : MulAction (Ω ≃ₐ[K] Ω) (W⁄Ω).toAffine.Point :=
    { smul := fun σ R ↦ Multiplicative.toAdd (ρ σ) R
      one_smul := fun R ↦ by
        change Multiplicative.toAdd (ρ 1) R = R
        rw [map_one, toAdd_one, AddAut.zero_apply]
      mul_smul := fun σ τ R ↦ by
        change Multiplicative.toAdd (ρ (σ * τ)) R =
          Multiplicative.toAdd (ρ σ) (Multiplicative.toAdd (ρ τ) R)
        rw [map_mul, toAdd_mul, AddAut.add_apply] }
  let H := MulAction.stabilizer (Ω ≃ₐ[K] Ω) Qbar
  let M := IntermediateField.fixedField H
  have hLH : L.fixingSubgroup ≤ H := by
    intro σ hσ
    change Multiplicative.toAdd (W.pointGaloisAction σ) Qbar = Qbar
    rw [W.pointGaloisAction_apply]
    change Point.map σ.toAlgHom (Point.map L.val Q) = Point.map L.val Q
    rw [Point.map_map]
    have hcomp : σ.toAlgHom.comp L.val = L.val :=
      AlgHom.ext fun x ↦ (IntermediateField.mem_fixingSubgroup_iff L σ).mp hσ x x.property
    rw [hcomp]
  have hH : IsOpen (H : Set (Ω ≃ₐ[K] Ω)) :=
    Subgroup.isOpen_mono hLH L.fixingSubgroup_isOpen
  have hML : M ≤ L :=
    (IntermediateField.fixedField_le hLH).trans_eq (InfiniteGalois.fixedField_fixingSubgroup L)
  have : FiniteDimensional K M := IntermediateField.finiteDimensional_fixedField_of_isOpen hH
  let T := AddSubgroup.torsionBy (W⁄Ω).toAffine.Point (q : ℤ)
  obtain ⟨e⟩ : Nonempty (T ≃+ ZMod q × ZMod q) :=
    by convert (W⁄Ω).torsion_addEquiv_prod q (Nat.cast_ne_zero.mpr hq.ne_zero)
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Finite T := Finite.of_injective e e.injective
  let S : Set T := {(0 : T)}ᶜ
  have hS : S.ncard = q ^ 2 - 1 := by
    rw [show S = {(0 : T)}ᶜ from rfl, Set.ncard_compl, Set.ncard_singleton,
      Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, pow_two]
  let orbit := MulAction.orbit (Ω ≃ₐ[K] Ω) Qbar
  have ho (R : orbit) : addOrderOf R.val = q := by
    obtain ⟨σ, hσ⟩ := R.property
    change Multiplicative.toAdd (ρ σ) Qbar = R.val at hσ
    rw [← hσ, AddEquiv.addOrderOf_eq, hQbar]
  let f (R : orbit) : S := ⟨⟨R.val, by
    change (q : ℤ) • R.val = 0
    rw [natCast_zsmul, ← ho R, addOrderOf_nsmul_eq_zero]⟩, by
      change ((⟨R.val, _⟩ : T) : T) ∉ ({0} : Set T)
      rw [Set.mem_singleton_iff]
      intro hzero
      have h := ho R
      rw [show R.val = 0 from congrArg Subtype.val hzero, addOrderOf_zero] at h
      exact hq.ne_one h.symm⟩
  have hinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (fun x : S ↦ x.val.val) h)
  have hdeg : Module.finrank K M ≤ q ^ 2 - 1 := by
    rw [IntermediateField.finrank_fixedField_of_isOpen hH, MulAction.index_stabilizer]
    exact (Nat.card_le_card_of_injective f hinj).trans_eq hS
  have hOdd : Odd (Module.finrank K M) :=
    hL.of_dvd_nat (IntermediateField.finrank_dvd_of_le_right hML)
  obtain ⟨R, hR⟩ := exists_point_over_fixedField W H Qbar (fun σ hσ ↦ by
    rw [← W.pointGaloisAction_apply]
    exact hσ)
  have hRorder : addOrderOf R = q := by
    rw [← addOrderOf_injective _ (Point.map_injective (IsScalarTower.toAlgHom K M Ω)) R, hR]
    exact hQbar
  exact ⟨M, inferInstance, R, hML, hdeg, hOdd, hRorder⟩

end FieldOfDefinition

/-- Among nonnegative auxiliary primes, the coefficient in the density
threshold is maximal at three. -/
theorem threshold_le_threshold_three (ℓ N : ℕ) : threshold ℓ N ≤ threshold 3 N := by
  have ht : (0 : ℚ) < 12 * ((ℓ : ℚ) + 1)^2 := by positivity
  have hcoeff : ((ℓ : ℚ) - 1) / (12 * ((ℓ : ℚ) + 1)^2) ≤ 1 / 96 := by
    apply (div_le_iff₀ ht).mpr
    nlinarith [sq_nonneg ((ℓ : ℚ) - 3)]
  have h := mul_le_mul_of_nonneg_right hcoeff
    (Nat.cast_nonneg (α := ℚ) (Theorem12.modularIndex (Gamma1 N)))
  unfold threshold
  rw [mul_div_assoc, mul_comm ((ℓ : ℚ) - 1)]
  norm_num at h ⊢
  convert h using 1 <;> ring

private theorem index_mul_new_prime {N q : ℕ} (hN : 5 ≤ N) (hq : q.Prime) (hqn : ¬q ∣ N) :
    (Theorem12.modularIndex (Gamma1 (q * N)) : ℚ) =
      ((q : ℚ)^2 - 1) * Theorem12.modularIndex (Gamma1 N) := by
  have hN0 : N ≠ 0 := by omega
  have hqN0 := Nat.mul_ne_zero hq.ne_zero hN0
  have hqN : 4 ≤ q * N :=
    (Nat.le_succ 4).trans (hN.trans (Nat.le_mul_of_pos_left N hq.pos))
  have hmem : q ∉ N.primeFactors := fun h ↦ hqn (Nat.dvd_of_mem_primeFactors h)
  rw [← gammaOneJordanIndex_eq_modularIndex _ hqN,
    ← gammaOneJordanIndex_eq_modularIndex _ ((Nat.le_succ 4).trans hN),
    gammaOneJordanIndex, gammaOneJordanIndex, jordanTotient_eq_prod 2 hqN0,
    jordanTotient_eq_prod 2 hN0, Nat.primeFactors_mul hq.ne_zero hN0, hq.primeFactors,
    Finset.singleton_union, Finset.prod_insert hmem]
  push_cast
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  field_simp

private theorem threshold_mul_new_prime {N q : ℕ} (hN : 5 ≤ N) (hq : q.Prime)
    (hqn : ¬q ∣ N) (ℓ : ℕ) :
    threshold ℓ (q * N) = ((q : ℚ)^2 - 1) * threshold ℓ N := by
  rw [threshold, index_mul_new_prime hN hq hqn, threshold]
  ring

private theorem odd_prime_not_dvd_two_pow {q : ℕ} (hq : q.Prime) (hqOdd : Odd q) (r : ℕ) :
    ¬q ∣ 2 ^ r := by
  intro h
  rcases (Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow h) with h | h
  · exact hq.ne_one h
  · exact hqOdd.not_two_dvd_nat (h ▸ dvd_rfl)

/-- Adding an odd prime to a pure two-power level preserves the strict
density inequality for extensions of the stated odd degree. -/
theorem exists_good_auxiliary_after_adding_odd_prime {r q ℓ d m : ℕ}
    (hN : 5 ≤ 2 ^ r) (hq : q.Prime) (hqOdd : Odd q)
    (hSmall : (d : ℚ) < threshold ℓ (2 ^ r)) (hm : m ≤ q ^ 2 - 1) (hmOdd : Odd m) :
    ∃ l : ℕ, l.Prime ∧ (¬l ∣ q * 2 ^ r) ∧ (d : ℚ) * m < threshold l (q * 2 ^ r) := by
  have hqN := odd_prime_not_dvd_two_pow hq hqOdd r
  have hs : (d : ℚ) < threshold 3 (2 ^ r) := hSmall.trans_le (threshold_le_threshold_three _ _)
  have hpos : (0 : ℚ) < threshold 3 (2 ^ r) := (Nat.cast_nonneg d).trans_lt hs
  by_cases h : q = 3
  · subst q
    have hm7 : m ≤ 7 := by
      norm_num at hm
      obtain ⟨a, ha⟩ := hmOdd
      omega
    refine ⟨5, by decide, ?_, ?_⟩
    · exact fun h ↦ ((by decide : Nat.Prime 5).dvd_mul.mp h).elim
        (by decide : ¬5 ∣ 3) (odd_prime_not_dvd_two_pow (by decide) (by decide) r)
    · have hscale : threshold 5 (3 * 2 ^ r) = (64 / 9 : ℚ) * threshold 3 (2 ^ r) := by
        rw [threshold_mul_new_prime hN hq hqN, threshold, threshold]
        push_cast
        ring
      rw [hscale]
      calc
        _ ≤ (d : ℚ) * 7 := mul_le_mul_of_nonneg_left (by exact_mod_cast hm7) (Nat.cast_nonneg d)
        _ < threshold 3 (2 ^ r) * 7 := mul_lt_mul_of_pos_right hs (by norm_num)
        _ ≤ _ := by nlinarith
  · refine ⟨3, by decide, ?_, ?_⟩
    · intro hd
      rcases (by decide : Nat.Prime 3).dvd_mul.mp hd with hd | hd
      · rcases (Nat.dvd_prime hq).mp hd with hh | hh
        · omega
        · exact h hh.symm
      · exact odd_prime_not_dvd_two_pow (by decide : Nat.Prime 3) (by decide) r hd
    · have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
      have hp : (0 : ℚ) < (q : ℚ)^2 - 1 := by nlinarith
      have hmQ : (m : ℚ) ≤ (q : ℚ)^2 - 1 := by
        have h1 : 1 ≤ q^2 := Nat.one_le_pow _ _ hq.pos
        have hn : ((q ^ 2 - 1 : ℕ) : ℚ) = (q : ℚ)^2 - 1 := by
          rw [Nat.cast_sub h1]; push_cast; rfl
        rw [← hn]
        exact_mod_cast hm
      rw [threshold_mul_new_prime hN hq hqN]
      calc
        _ ≤ (d : ℚ) * ((q : ℚ)^2 - 1) := mul_le_mul_of_nonneg_left hmQ (Nat.cast_nonneg d)
        _ < threshold 3 (2 ^ r) * ((q : ℚ)^2 - 1) := mul_lt_mul_of_pos_right hs hp
        _ = _ := mul_comm _ _


private theorem mixed_level_ge_five {r q : ℕ} (hN : 5 ≤ 2 ^ r) (hq : q.Prime) :
    5 ≤ q * 2 ^ r :=
  hN.trans (Nat.le_mul_of_pos_left _ hq.pos)

private theorem transportEllipticProp {Ω : Type} [Field Ω] {W V : WeierstrassCurve Ω}
    [W.IsElliptic] [V.IsElliptic] (h : W = V)
    {P : (U : WeierstrassCurve Ω) → U.IsElliptic → Prop}
    (hW : P W inferInstance) : P V inferInstance := by
  subst V
  exact hW

set_option backward.isDefEq.respectTransparency false in
/-- A pure two-power starting mark below the density threshold gives an odd-degree
sporadic tower at mixed levels if the starting curve acquires an odd prime order
point over an odd-degree extension. The levels are `q^(k+1) * 2^r`. -/
theorem sporadic_j_tower_of_pure_two_and_odd_mark
    {K Ω : Type} [Field K] [Field Ω] [NumberField K] [Algebra K Ω] [IsGalois K Ω]
    [DecidableEq K] [DecidableEq Ω] [CharZero Ω] [IsSepClosed Ω]
    (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point) {r ℓ q : ℕ}
    (hN : 5 ≤ 2 ^ r) (hP : addOrderOf P = 2 ^ r)
    (small : (Module.finrank ℚ K : ℚ) < threshold ℓ (2 ^ r))
    (hNonCM : ¬(W⁄Ω).HasGeometricCM) (hKodd : Odd (Module.finrank ℚ K))
    (hq : q.Prime) (hqOdd : Odd q)
    (L : IntermediateField K Ω) [FiniteDimensional K L] (hLodd : Odd (Module.finrank K L))
    (Q : (W⁄L).toAffine.Point) (hQ : addOrderOf Q = q) :
    ∃ d : ℕ, d ≤ Module.finrank ℚ K * (q ^ 2 - 1) ∧ Odd d ∧
      SporadicJTower (W⁄Ω) (mixed_level_ge_five hN hq) hq True d := by
  obtain ⟨M, hMfin, R, -, hMdeg, hModd, hR⟩ := exists_small_odd_mark_field W hq L hLodd Q hQ
  have : FiniteDimensional K M := hMfin
  have : NumberField M := NumberField.of_module_finite K M
  let P_M : (W⁄M).toAffine.Point := P.mapAlong (algebraMap K M) (algebraMap K M).injective
  have hPM : addOrderOf P_M = 2 ^ r :=
    (GonalityIsogenyClass.addOrderOf_mapAlong_field P _).trans hP
  have hcop : (addOrderOf P_M).Coprime (addOrderOf R) := by
    rw [hPM, hR]
    exact (hq.coprime_iff_not_dvd.mpr (odd_prime_not_dvd_two_pow hq hqOdd r)).symm
  have horder : addOrderOf (P_M + R) = q * 2 ^ r := by
    have hc : AddCommute P_M R := add_comm _ _
    rw [hc.addOrderOf_add_eq_mul_addOrderOf_of_coprime hcop, hPM, hR, mul_comm]
  obtain ⟨l, hl, hgood, hsmall⟩ :=
    exists_good_auxiliary_after_adding_odd_prime hN hq hqOdd small hMdeg hModd
  let A := MarkedCurve.of (Ω := Ω) (W⁄M) (P_M + R)
  have hMrank : Module.finrank ℚ M = Module.finrank ℚ K * Module.finrank K M :=
    (Module.finrank_mul_finrank ℚ K M).symm
  have hsmall' : (Module.finrank ℚ A.K : ℚ) < threshold l (q * 2 ^ r) := by
    change (Module.finrank ℚ M : ℚ) < _
    rw [hMrank, Nat.cast_mul]
    exact hsmall
  have hGeom : A.geometricCurve = W⁄Ω := W.baseChange_baseChange (A := M) Ω
  have hCM : ¬A.geometricCurve.HasGeometricCM :=
    transportEllipticProp hGeom.symm
      (P := fun U hu ↦ ¬@WeierstrassCurve.HasGeometricCM Ω _ U hu) hNonCM
  have hOdd : Odd (Module.finrank ℚ M) := by
    rw [hMrank]
    exact hKodd.mul hModd
  have hA := sporadic_j_tower_of_marked_curve A (mixed_level_ge_five hN hq) hq
    (dvd_mul_right q _) hl hgood hsmall' horder hCM
  have hATrue : SporadicJTower A.geometricCurve (mixed_level_ge_five hN hq) hq True
      (Module.finrank ℚ M) := by
    obtain ⟨a, ha, h0, hi, hs⟩ := hA
    refine ⟨a, ha, h0, hi, fun k ↦ ?_⟩
    obtain ⟨x, f, hx, hj, hsp, hd, ho⟩ := hs k
    exact ⟨x, f, hx, hj, hsp, hd, fun _ ↦ ho ⟨hqOdd, hOdd⟩⟩
  refine ⟨Module.finrank ℚ M, hMrank.trans_le (Nat.mul_le_mul_left _ hMdeg), hOdd, ?_⟩
  exact transportEllipticProp hGeom (P := fun U hu ↦
    @SporadicJTower Ω _ U hu q (q * 2 ^ r) (mixed_level_ge_five hN hq) hq True
      (Module.finrank ℚ M)) hATrue

open Remark61ClosedInput

private abbrev ClosedInputClosure {N : ℕ} (x : rationalYOne N) :=
  SeparableClosure (PointField x)

private abbrev compactDegree {N : ℕ} (hN : 5 ≤ N) (x : rationalYOne N) : ℕ :=
  (SectionFive.curve N ((Nat.le_succ 4).trans hN) ↘ Spec (.of ℚ)).residueDegree
    (SectionFive.inclusion N ((Nat.le_succ 4).trans hN) x)

set_option backward.isDefEq.respectTransparency false in
/-- The conditional auxiliary-prime result for a closed noncuspidal point at
pure two-power level. The odd extension is taken over its actual residue field. -/
theorem sporadic_j_tower_of_pure_two_closed_point_and_odd_mark {r ℓ q : ℕ}
    (hN : 5 ≤ 2 ^ r) (x : rationalYOne (2 ^ r))
    (hx : IsClosed ({SectionFive.inclusion (2 ^ r) ((Nat.le_succ 4).trans hN) x} :
      Set (SectionFive.curve (2 ^ r) ((Nat.le_succ 4).trans hN))))
    (small : (compactDegree hN x : ℚ) < threshold ℓ (2 ^ r))
    (hNonCM : ¬(pointCurve x).HasGeometricCM) (hOdd : Odd (compactDegree hN x))
    (hq : q.Prime) (hqOdd : Odd q)
    (L : IntermediateField (PointField x) (ClosedInputClosure x))
    [FiniteDimensional (PointField x) L] (hLodd : Odd (Module.finrank (PointField x) L))
    (Q : ((pointCurve x)⁄L).toAffine.Point) (hQ : addOrderOf Q = q) :
    ∃ d : ℕ, d ≤ compactDegree hN x * (q ^ 2 - 1) ∧ Odd d ∧
      SporadicJTower ((pointCurve x)⁄(ClosedInputClosure x)) (mixed_level_ge_five hN hq) hq True d := by
  let K := PointField x
  let Ω := ClosedInputClosure x
  have h4 : 4 ≤ 2 ^ r := (Nat.le_succ 4).trans hN
  have : NumberField K := numberField h4 (isClosed_of_compact_closed h4 hx)
  have hdeg : Module.finrank ℚ K = compactDegree hN x := finrank_eq_compact_degree h4 x
  have hqsmall : (Module.finrank ℚ K : ℚ) < threshold ℓ (2 ^ r) := by rwa [hdeg]
  have hKodd : Odd (Module.finrank ℚ K) := hdeg.symm ▸ hOdd
  have hCM : ¬((pointCurve x)⁄Ω).HasGeometricCM :=
    GonalityIsogenyClass.not_hasGeometricCM_map_of_isAlgebraic hNonCM
  have h := sporadic_j_tower_of_pure_two_and_odd_mark (pointCurve x) (markedPoint x) hN
    (markedPoint_order h4 x) hqsmall hCM hKodd hq hqOdd L hLodd Q hQ
  rw [hdeg] at h
  exact h

#print axioms exists_small_odd_mark_field
#print axioms threshold_le_threshold_three
#print axioms exists_good_auxiliary_after_adding_odd_prime
#print axioms sporadic_j_tower_of_pure_two_and_odd_mark
#print axioms sporadic_j_tower_of_pure_two_closed_point_and_odd_mark

end

end Remark61
