import TauCeti.FieldTheory.FunctionField.Different.Hilbert
import TauCeti.FieldTheory.FunctionField.Gonality.Extension
import TauCeti.FieldTheory.IntermediateField.Map
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Galois.FixedField
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Order.BigOperators.OneSubOneDivSq
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma
import TauCeti.FieldTheory.FunctionField.Gonality.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Function-field gonality bounds in the Igusa tower

Formalization of the function-field arguments of Lemma 7.3, Corollary 7.4,
Theorem 7.5 and Proposition 7.6 of Filip Najman's gonality paper.
The file also checks the principal-level cusp and finite-group computations.

Check with `lake env lean /path/to/IgusaTowerGonality.lean` in a built Tau Ceti
checkout at commit `0f7badd622bda95ada899548faae284fd15f0cde` (Lean 4.37.0-rc1).

The modular input includes identifying the actual geometric Igusa levels and their
action, the ramification and supersingular count in Lemmas 7.1–7.2, the prime-to-`p`
gonality bound for Theorem 7.5, and the genus comparison and geometric
genus–gonality bound for Proposition 7.6.
-/

section

/-!
# Ramification and degree in the Igusa tower

The function-field arguments in Lemma 7.3 and Corollary 7.4 of Filip Najman's
*Lower bounds for the gonality and the minimum density degree of modular curves*,
<https://hexagonmath.org/2611.01082v1>.

The geometric input consists of the extension and its finite set of totally ramified places,
the different exponents there, and the degrees of the tower inclusions.
-/


open TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace IgusaDegreeDescent

section DegreeBound

variable {k F L : Type*} [Field k] [Field F] [Field L]
variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

private theorem min_ord_le_ord_sub (P : Place k L) {u v : L} (h : u - v ≠ 0) :
    min (P.ord u) (P.ord v) ≤ P.ord (u - v) := by
  simpa only [P.ord_neg, ← sub_eq_add_neg] using
    P.min_ord_le_ord_add (f := u) (g := -v) (by simpa only [← sub_eq_add_neg] using h)

/-- An automorphism that moves a function and acts trivially to order `i + 1` at a finite set
of rational places forces a lower bound on the function's degree. At a pole of the function
we apply the local congruence to its inverse. -/
theorem ramification_card_mul_le_two_mul_degree (hL : IsFunctionField k L)
    (σ : L ≃ₐ[F] L) {x : L} (hx : Transcendental k x) (hσx : σ x ≠ x)
    (S : Finset (Place k L)) (i : ℕ)
    (hrat : ∀ P ∈ S, P.degree = 1)
    (hram : ∀ P ∈ S, ∃ h : σ ∈ P.integers.decompositionSubgroup F,
      (⟨σ, h⟩ : P.integers.decompositionSubgroup F) ∈ P.ramificationGroup F i) :
    S.card * (i + 1) ≤ 2 * Module.finrank k⟮x⟯ L := by
  classical
  let τ := σ.restrictScalars k
  have hτx : Transcendental k (σ x) := fun h ↦ hx
    ((isAlgebraic_algHom_iff τ.toAlgHom τ.injective).mp h)
  have hx0 := hx.ne_zero
  have hσx0 := hτx.ne_zero
  have hdiff : σ x - x ≠ 0 := sub_ne_zero.mpr hσx
  let u := Units.mk0 (σ x) hσx0
  let v := Units.mk0 x hx0
  let w := Units.mk0 (σ x - x) hdiff
  let D := Divisor.poles hL u + Divisor.poles hL v + Divisor.principal hL w
  have hcoeff (P : Place k L) : D.coeff P =
      max (-P.ord (σ x)) 0 + max (-P.ord x) 0 + P.ord (σ x - x) := by
    simp only [D, WeilDivisor.coeff_add, Divisor.coeff_poles, Divisor.coeff_principal,
      u, v, w, Units.val_mk0]
  have hnonneg (P : Place k L) : 0 ≤ D.coeff P := by
    rw [hcoeff]
    have := min_ord_le_ord_sub P hdiff
    omega
  have hlocal (P : Place k L) (hP : P ∈ S) : (i : ℤ) + 1 ≤ D.coeff P := by
    obtain ⟨hdecomp, hg⟩ := hram P hP
    let g : P.integers.decompositionSubgroup F := ⟨σ, hdecomp⟩
    have hord : P.ord (σ x) = P.ord x := P.ord_decompositionSubgroup_apply F g x
    have hcongruence (z : L) (hz : z ∈ P.integers) : σ z - z ∈ P.filtration (i + 1) :=
      (P.mem_ramificationGroup_iff F).mp hg z hz
    rw [hcoeff, hord]
    by_cases hreg : 0 ≤ P.ord x
    · have := (P.mem_filtration_iff_le_ord hdiff).mp
        (hcongruence x (P.mem_integers_iff_ord_nonneg.mpr hreg))
      omega
    · have hinv : x⁻¹ ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by
        rw [P.ord_inv]
        omega)
      have hId : (σ x)⁻¹ - x⁻¹ = -(σ x - x) / (σ x * x) := by
        field_simp
        ring
      have hInvDiff : (σ x)⁻¹ - x⁻¹ ≠ 0 := by
        rw [hId]
        exact div_ne_zero (neg_ne_zero.mpr hdiff) (mul_ne_zero hσx0 hx0)
      have hInvOrd := hcongruence x⁻¹ hinv
      rw [map_inv₀] at hInvOrd
      have hLower := (P.mem_filtration_iff_le_ord hInvDiff).mp hInvOrd
      rw [hId, P.ord_div (neg_ne_zero.mpr hdiff) (mul_ne_zero hσx0 hx0), P.ord_neg,
        P.ord_mul hσx0 hx0, hord] at hLower
      omega
  let A : Divisor k L := ((i : ℤ) + 1) • (∑ P ∈ S, WeilDivisor.ofPoint P)
  have hAD : A ≤ D := by
    rw [WeilDivisor.le_iff]
    intro P
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sum_ofPoint]
    by_cases hP : P ∈ S
    · simpa [hP] using hlocal P hP
    · simpa [hP] using hnonneg P
  have hAdeg : Divisor.degree A = (S.card : ℤ) * ((i : ℤ) + 1) := by
    rw [Divisor.degree_zsmul, map_sum]
    have hs : ∑ P ∈ S, Divisor.degree (WeilDivisor.ofPoint P) = (S.card : ℤ) := by
      calc
        _ = ∑ _P ∈ S, (1 : ℤ) := Finset.sum_congr rfl (fun P hP ↦ by simp [hrat P hP])
        _ = _ := by simp
    rw [hs, mul_comm]
  have hDdeg : Divisor.degree D = 2 * (Module.finrank k⟮x⟯ L : ℤ) := by
    simp only [D, map_add, Divisor.degree_principal, add_zero]
    rw [Divisor.degree_poles hL u hτx, Divisor.degree_poles hL v hx]
    change (Module.finrank k⟮τ x⟯ L : ℤ) + (Module.finrank k⟮x⟯ L : ℤ) = _
    rw [τ.finrank_adjoin_apply]
    ring
  have hdegree := Divisor.degree_le_of_le hAD
  rw [hAdeg, hDdeg] at hdegree
  exact_mod_cast hdegree

end DegreeBound

section GaloisStep

variable {k F L : Type*} [Field k] [Field F] [Field L]
variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
variable [FiniteDimensional F L] [IsGalois F L]

/-- Hilbert's different formula ensures that all elements of a prime-order inertia group
remain in the `i`-th lower ramification group if the different exponent is at least
`(p - 1) * (i + 1)`. -/
theorem ramificationGroup_eq_inertia_of_prime_card_and_different
    (P : Place k L) [Algebra.IsSeparable (P.restrict k F).ResidueField P.ResidueField]
    {p i : ℕ} (hp : p.Prime) (hcard : Nat.card (P.integers.inertiaSubgroup F) = p)
    (hdifferent : (p - 1) * (i + 1) ≤ P.differentExponent k F) :
    P.ramificationGroup F i = P.integers.inertiaSubgroup F := by
  classical
  have hle := P.ramificationGroup_le_inertiaSubgroup F i
  have hdvd := Subgroup.card_dvd_of_le hle
  rw [hcard] at hdvd
  rcases (Nat.dvd_prime hp).mp hdvd with hsmall | hlarge
  · have hbot := Subgroup.card_eq_one.mp hsmall
    have hsum := P.differentExponent_eq_sum_range_card_ramificationGroup_sub_one F hbot
    have hsumLe : P.differentExponent k F ≤ i * (p - 1) := by
      rw [hsum]
      calc
        _ ≤ ∑ j ∈ Finset.range i, (p - 1) := by
          apply Finset.sum_le_sum
          intro j _
          apply Nat.sub_le_sub_right
          have h := Subgroup.card_le_of_le (P.ramificationGroup_le_inertiaSubgroup F j)
          rwa [hcard] at h
        _ = _ := by simp
    rw [mul_comm i (p - 1)] at hsumLe
    rw [Nat.mul_succ] at hdifferent
    have := hp.two_le
    omega
  · exact Subgroup.eq_of_le_of_card_ge hle (hcard.trans hlarge.symm).le


private theorem isSeparable_residue_of_totallyRamified (P : Place k L)
    (hP : P.IsTotallyRamified F) :
    Algebra.IsSeparable (P.restrict k F).ResidueField P.ResidueField := by
  have hone := Place.relativeDegree_eq_one_of_isTotallyRamified k F hP
  rw [Place.relativeDegree_def] at hone
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hone).surjective x
  exact isSeparable_algebraMap c

private theorem all_aut_in_inertia_of_totallyRamified
    (P : Place k L) (hP : P.IsTotallyRamified F) (σ : L ≃ₐ[F] L) :
    ∃ h : σ ∈ P.integers.decompositionSubgroup F,
      (⟨σ, h⟩ : P.integers.decompositionSubgroup F) ∈ P.integers.inertiaSubgroup F := by
  let D := P.integers.decompositionSubgroup F
  let I := P.integers.inertiaSubgroup F
  have := isSeparable_residue_of_totallyRamified P hP
  have hI : Nat.card I = Nat.card (L ≃ₐ[F] L) := by
    rw [P.card_inertiaSubgroup F, IsGalois.card_aut_eq_finrank F L]
    exact hP
  have hID : Nat.card I ≤ Nat.card D :=
    Nat.card_le_card_of_injective _ (I.subtype_injective)
  have hDG : Nat.card D ≤ Nat.card (L ≃ₐ[F] L) :=
    Nat.card_le_card_of_injective _ (D.subtype_injective)
  have hD : D = ⊤ := Subgroup.eq_top_of_card_eq D (by omega)
  have hI' : I = ⊤ := Subgroup.eq_top_of_card_eq I
    (show Nat.card I = Nat.card D by omega)
  have hσ : σ ∈ D := hD ▸ Subgroup.mem_top σ
  refine ⟨hσ, ?_⟩
  change (⟨σ, hσ⟩ : D) ∈ I
  rw [hI']
  exact Subgroup.mem_top _

/-- Function-field form of an Igusa step in Lemma 7.3. Here `r` is the index of the lower
level, so the upper level is `r + 1`. The first step uses total ramification. Each later step
uses its degree and different exponent. -/
theorem igusa_step_degree_bound [IsAlgClosed k] (hL : IsFunctionField k L)
    {p r : ℕ} (hp : p.Prime) {x : L} (hx : Transcendental k x)
    (hnodescent : x ∉ Set.range (algebraMap F L)) (S : Finset (Place k L))
    (htot : ∀ P ∈ S, P.IsTotallyRamified F)
    (hindex : 0 < r → Module.finrank F L = p)
    (hdiff : ∀ P ∈ S, 0 < r →
      (p - 1) * p ^ (2 * r) ≤ P.differentExponent k F) :
    S.card * p ^ (2 * r) ≤ 2 * Module.finrank k⟮x⟯ L := by
  classical
  have hmove : ∃ σ : L ≃ₐ[F] L, σ x ≠ x := by
    by_contra! h
    exact hnodescent ((IsGalois.mem_range_algebraMap_iff_fixed (F := F) x).mpr h)
  obtain ⟨σ, hσ⟩ := hmove
  let n := p ^ (2 * r)
  have hn : 0 < n := pow_pos hp.pos _
  have hn' : n - 1 + 1 = n := by omega
  calc
    S.card * n = S.card * (n - 1 + 1) := by rw [hn']
    _ ≤ 2 * Module.finrank k⟮x⟯ L := by
      apply ramification_card_mul_le_two_mul_degree hL σ hx hσ S (n - 1)
        (fun P _ ↦ P.degree_eq_one_of_isAlgClosed_of_isFunctionField hL)
      intro P hP
      obtain ⟨h, hinertia⟩ := all_aut_in_inertia_of_totallyRamified P (htot P hP) σ
      refine ⟨h, ?_⟩
      by_cases hr : r = 0
      · simpa [n, hr] using hinertia
      · have hrpos := Nat.pos_of_ne_zero hr
        have := isSeparable_residue_of_totallyRamified P (htot P hP)
        have hc : Nat.card (P.integers.inertiaSubgroup F) = p := by
          rw [P.card_inertiaSubgroup F, (htot P hP), hindex hrpos]
        have hg := ramificationGroup_eq_inertia_of_prime_card_and_different P hp hc
          (i := n - 1) (by rw [hn']; exact hdiff P hP hrpos)
        rw [hg]
        exact hinertia

/-- The denominator-free inequality of Lemma 7.3 once the number of supersingular
places has been supplied. -/
theorem igusa_step_degree_bound_of_supersingular_count [IsAlgClosed k] (hL : IsFunctionField k L)
    {p r D : ℕ} (hp : p.Prime) {x : L} (hx : Transcendental k x)
    (hnodescent : x ∉ Set.range (algebraMap F L)) (S : Finset (Place k L))
    (htot : ∀ P ∈ S, P.IsTotallyRamified F)
    (hindex : 0 < r → Module.finrank F L = p)
    (hdiff : ∀ P ∈ S, 0 < r →
      (p - 1) * p ^ (2 * r) ≤ P.differentExponent k F)
    (hcount : 12 * S.card = (p - 1) * D) :
    (p - 1) * D * p ^ (2 * r) ≤ 24 * Module.finrank k⟮x⟯ L := by
  have h := igusa_step_degree_bound hL hp hx hnodescent S htot hindex hdiff
  rw [← hcount, mul_assoc, show 24 = 12 * 2 by decide, mul_assoc]
  exact Nat.mul_le_mul_left 12 h

end GaloisStep

section Tower

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- The least positive field level of a function that fails to descend yields the bound
of Corollary 7.4. The tower is expressed as intermediate fields of the top function field. -/
theorem igusa_degree_of_non_descent {p e D : ℕ} (hp : p.Prime) (he : 0 < e)
    (levels : ℕ → IntermediateField k L) (hTop : levels e = ⊤)
    (htail : ∀ r < e, Module.finrank (levels (r + 1)) L = p ^ (e - (r + 1)))
    (hstep : ∀ r < e, ∀ x : levels (r + 1), (x : L) ∉ levels r →
      (p - 1) * D * p ^ (2 * r) ≤ 24 * Module.finrank k⟮x⟯ (levels (r + 1)))
    {z : L} (hno : z ∉ levels 0) :
    (p ^ e).totient * D ≤ 24 * Module.finrank k⟮z⟯ L := by
  classical
  have hez : z ∈ levels e := by rw [hTop]; exact IntermediateField.mem_top
  have hex : ∃ n, z ∈ levels n := ⟨e, hez⟩
  have hpos : 0 < Nat.find hex := Nat.pos_iff_ne_zero.mpr fun h ↦
    hno (h ▸ Nat.find_spec hex)
  obtain ⟨r, hr⟩ : ∃ r, Nat.find hex = r + 1 :=
    ⟨Nat.find hex - 1, by omega⟩
  have hle : r + 1 ≤ e := by rw [← hr]; exact Nat.find_min' hex hez
  have hlt : r < e := by omega
  have hrz : z ∈ levels (r + 1) := hr ▸ Nat.find_spec hex
  have hnrz : z ∉ levels r := Nat.find_min hex (by omega)
  let x : levels (r + 1) := ⟨z, hrz⟩
  have htrans := hstep r hlt x hnrz
  have hdegree :
      Module.finrank k⟮z⟯ L =
        Module.finrank k⟮x⟯ (levels (r + 1)) * p ^ (e - (r + 1)) := by
    change Module.finrank k⟮algebraMap (levels (r + 1)) L x⟯ L = _
    rw [IntermediateField.finrank_adjoin_simple_algebraMap, htail r hlt]
  have hrExp : e - 1 = r + (e - (r + 1)) := by omega
  have hpow : p ^ r ≤ p ^ (2 * r) := Nat.pow_le_pow_right hp.pos (by omega)
  rw [Nat.totient_prime_pow hp he, hrExp, pow_add, hdegree]
  calc
    _ = ((p - 1) * D * p ^ r) * p ^ (e - (r + 1)) := by ring
    _ ≤ ((p - 1) * D * p ^ (2 * r)) * p ^ (e - (r + 1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    _ ≤ (24 * Module.finrank k⟮x⟯ (levels (r + 1))) * p ^ (e - (r + 1)) :=
      Nat.mul_le_mul_right _ htrans
    _ = _ := by ring

/-- A function of degree strictly below the bound in Corollary 7.4 is pulled back from the
level-zero function field. The strict rational inequality is recorded after multiplying by 24. -/
theorem igusa_descends_of_degree_lt {p e D : ℕ} (hp : p.Prime) (he : 0 < e)
    (levels : ℕ → IntermediateField k L) (hTop : levels e = ⊤)
    (htail : ∀ r < e, Module.finrank (levels (r + 1)) L = p ^ (e - (r + 1)))
    (hstep : ∀ r < e, ∀ x : levels (r + 1), (x : L) ∉ levels r →
      (p - 1) * D * p ^ (2 * r) ≤ 24 * Module.finrank k⟮x⟯ (levels (r + 1)))
    {z : L} (hsmall : 24 * Module.finrank k⟮z⟯ L < (p ^ e).totient * D) :
    z ∈ levels 0 := by
  by_contra hno
  exact (not_lt_of_ge (igusa_degree_of_non_descent hp he levels hTop htail hstep hno)) hsmall

end Tower

section TowerRamification

variable {k F L : Type*} [Field k] [Field F] [Field L]
variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

/-- The geometric input at the step from level `r` to level `r + 1`. The parameter `D`
is the degree of the prime-to-`p` modular curve over the j-line. -/
def HasIgusaStepRamification (p r D : ℕ) : Prop :=
  ∃ (_ : FiniteDimensional F L) (_ : IsGalois F L) (S : Finset (Place k L)),
    (∀ P ∈ S, P.IsTotallyRamified F) ∧
    (0 < r → Module.finrank F L = p) ∧
    (∀ P ∈ S, 0 < r → (p - 1) * p ^ (2 * r) ≤ P.differentExponent k F) ∧
    12 * S.card = (p - 1) * D

end TowerRamification

section TowerInclusions

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

private abbrev inclusionAlgebra {A B : IntermediateField k L} (h : A ≤ B) : Algebra A B :=
  (IntermediateField.inclusion h).toRingHom.toAlgebra

private theorem inclusionTower {A B : IntermediateField k L} (h : A ≤ B) :
    letI := inclusionAlgebra h
    IsScalarTower k A B := by
  let := inclusionAlgebra h
  exact IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The Igusa step data for two nested subfields, with the algebra structure from inclusion. -/
def HasIgusaTowerStepRamification {A B : IntermediateField k L} (h : A ≤ B)
    (p r D : ℕ) : Prop :=
  letI := inclusionAlgebra h
  letI := inclusionTower h
  HasIgusaStepRamification (k := k) (F := A) (L := B) p r D

/-- Every later Igusa step has relative degree `p`. -/
theorem HasIgusaTowerStepRamification.relfinrank_eq_prime {A B : IntermediateField k L}
    {h : A ≤ B} {p r D : ℕ} (hstep : HasIgusaTowerStepRamification h p r D) (hr : 0 < r) :
    A.relfinrank B = p := by
  let := inclusionAlgebra h
  let := inclusionTower h
  obtain ⟨_, _, _, _, hindex, _, _⟩ := hstep
  rw [IntermediateField.relfinrank_eq_finrank_of_le h]
  exact hindex hr

/-- Corollary 7.4 for a function-field tower supplied with the ramification and degree data
of Lemmas 7.1 and 7.2. -/
theorem igusa_descends_of_ramification_data [IsAlgClosed k] {p e D : ℕ}
    (hp : p.Prime) (he : 0 < e)
    (levels : ℕ → IntermediateField k L) (hmono : Monotone levels) (hTop : levels e = ⊤)
    (hfields : ∀ r ≤ e, IsFunctionField k (levels r))
    (htail : ∀ r < e, Module.finrank (levels (r + 1)) L = p ^ (e - (r + 1)))
    (hram : ∀ r < e, HasIgusaTowerStepRamification (hmono (Nat.le_succ r)) p r D)
    {z : L} (hsmall : 24 * Module.finrank k⟮z⟯ L < (p ^ e).totient * D) :
    z ∈ levels 0 := by
  apply igusa_descends_of_degree_lt hp he levels hTop htail _ hsmall
  intro r hr x hx
  let := inclusionAlgebra (hmono (Nat.le_succ r))
  let := inclusionTower (hmono (Nat.le_succ r))
  have hL := hfields (r + 1) (by omega)
  have htrans : Transcendental k x := by
    intro h_alg
    obtain ⟨a, ha⟩ := (hL.isAlgebraic_iff_mem_range_algebraMap hL
      isIntegrallyClosedIn_of_isAlgClosed).mp h_alg
    apply hx
    rw [← ha]
    exact (levels r).algebraMap_mem a
  have hno : x ∉ Set.range (algebraMap (levels r) (levels (r + 1))) := by
    rintro ⟨y, rfl⟩
    exact hx y.property
  obtain ⟨hfin, hgal, S, htot, hindex, hdiff, hcount⟩ := hram r hr
  exact igusa_step_degree_bound_of_supersingular_count hL hp htrans hno S
    htot hindex hdiff hcount

end TowerInclusions

#print axioms ramification_card_mul_le_two_mul_degree
#print axioms ramificationGroup_eq_inertia_of_prime_card_and_different
#print axioms igusa_step_degree_bound_of_supersingular_count
#print axioms igusa_descends_of_degree_lt
#print axioms igusa_descends_of_ramification_data

end IgusaDegreeDescent

end

section

/-!
# Gonality of Igusa towers and their quotients

The function-field proofs of Theorem 7.5 and Proposition 7.6 of Filip Najman's
*Lower bounds for the gonality and the minimum density degree of modular curves*,
<https://hexagonmath.org/2611.01082v1>.

The field extension of the full Igusa curve has degree `m = φ(p ^ e)` over the base
curve of modular degree `D`. The descent threshold is `m * D / 24`. The quotient is
the fixed field for the image of a subgroup that contains the action kernel.

Check the file with `lake env lean /path/to/IgusaTowerGonality.lean` in a built Tau Ceti
checkout at commit `0f7badd622bda95ada899548faae284fd15f0cde` (Lean 4.37.0-rc1).
-/

open TauCeti
open scoped IntermediateField

namespace IgusaGonality

section BaseChange

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- The degree of a function pulled back from an intermediate field is at least the
degree of the extension times the gonality of that field. -/
theorem extensionDegree_mul_gonality_le_degree_of_mem
    (F : IntermediateField k L) {x : L} (hx : Transcendental k x) (hxF : x ∈ F) :
    Module.finrank F L * gonality k F ≤ Module.finrank k⟮x⟯ L := by
  let y : F := ⟨x, hxF⟩
  have hy : Transcendental k y :=
    (transcendental_algebraMap_iff (algebraMap F L).injective).mp hx
  change _ ≤ Module.finrank k⟮algebraMap F L y⟯ L
  rw [IntermediateField.finrank_adjoin_simple_algebraMap, mul_comm (Module.finrank F L)]
  exact Nat.mul_le_mul_right _ (gonality_le_finrank_adjoin hy)

/-- Theorem 7.5 first bounds the gonality of the full Igusa curve. Write the bound with its
denominator cleared and the descent threshold as a strict inequality after multiplying by 24. -/
theorem full_gonality_lower_bound
    (F : IntermediateField k L) (hL : IsFunctionField k L)
    {p m D : ℕ} (hp : 2 ≤ p) (hdegree : Module.finrank F L = m)
    (hbase : (p - 1) * D ≤ 12 * (p ^ 2 + 1) * gonality k F)
    (hdescent : ∀ x : L, Transcendental k x →
      24 * Module.finrank k⟮x⟯ L < m * D → x ∈ F) :
    (p - 1) * (m * D) ≤ 12 * (p ^ 2 + 1) * gonality k L := by
  obtain ⟨x, hx, hgon⟩ := exists_finrank_adjoin_eq_gonality hL
  rw [← hgon]
  by_cases hmem : x ∈ F
  · have hdeg := extensionDegree_mul_gonality_le_degree_of_mem F hx hmem
    rw [hdegree] at hdeg
    calc
      _ = m * ((p - 1) * D) := by ring
      _ ≤ m * (12 * (p ^ 2 + 1) * gonality k F) := Nat.mul_le_mul_left _ hbase
      _ = 12 * (p ^ 2 + 1) * (m * gonality k F) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hdeg
  · have hlarge : m * D ≤ 24 * Module.finrank k⟮x⟯ L :=
      Nat.le_of_not_gt fun h ↦ hmem (hdescent x hx h)
    have hle : 2 * (p - 1) ≤ p ^ 2 + 1 := by
      have hpp := Nat.mul_le_mul_right p hp
      have hsub : p - 1 ≤ p := Nat.sub_le p 1
      rw [pow_two]
      omega
    refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 24)
    calc
      _ = (p - 1) * (m * D) * 24 := by ring
      _ ≤ (p - 1) * (24 * Module.finrank k⟮x⟯ L) * 24 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlarge)
      _ = 24 * (12 * (2 * (p - 1)) * Module.finrank k⟮x⟯ L) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle))

/-- Proposition 7.6(a), with the level-zero gonality upper bound supplied. -/
theorem full_gonality_eq_extensionDegree_mul
    (F : IntermediateField k L) (hF : IsFunctionField k F) (hL : IsFunctionField k L)
    {m D : ℕ} (hdegree : Module.finrank F L = m) (hbase : 24 * gonality k F ≤ D)
    (hdescent : ∀ x : L, Transcendental k x →
      24 * Module.finrank k⟮x⟯ L < m * D → x ∈ F) :
    gonality k L = m * gonality k F := by
  have hupper := gonality_le_finrank_mul_gonality (F' := L) hF
  rw [hdegree] at hupper
  refine le_antisymm hupper ?_
  obtain ⟨x, hx, hgon⟩ := exists_finrank_adjoin_eq_gonality hL
  rw [← hgon, ← hdegree]
  by_cases hmem : x ∈ F
  · exact extensionDegree_mul_gonality_le_degree_of_mem F hx hmem
  · have hlarge : m * D ≤ 24 * Module.finrank k⟮x⟯ L :=
      Nat.le_of_not_gt fun h ↦ hmem (hdescent x hx h)
    rw [hdegree]
    refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 24)
    calc
      _ = m * (24 * gonality k F) := by ring
      _ ≤ m * D := Nat.mul_le_mul_left _ hbase
      _ ≤ _ := hlarge

/-- The strict upper bound at level zero forces every minimizing function to descend. -/
theorem minimizer_descends_of_base_gonality_lt
    (F : IntermediateField k L) (hF : IsFunctionField k F)
    {m D : ℕ} (hm : 0 < m) (hdegree : Module.finrank F L = m)
    (hbase : 24 * gonality k F < D)
    (hdescent : ∀ x : L, Transcendental k x →
      24 * Module.finrank k⟮x⟯ L < m * D → x ∈ F)
    {x : L} (hx : Transcendental k x) (hgon : Module.finrank k⟮x⟯ L = gonality k L) :
    x ∈ F := by
  apply hdescent x hx
  rw [hgon]
  have hupper := gonality_le_finrank_mul_gonality (F' := L) hF
  rw [hdegree] at hupper
  calc
    _ ≤ 24 * (m * gonality k F) := Nat.mul_le_mul_left _ hupper
    _ = m * (24 * gonality k F) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hbase hm

end BaseChange

section Quotient

variable {k L G : Type*} [Field k] [Field L] [Algebra k L] [Group G] [Finite G]

/-- The group quotient may have a kernel. On fields the effective action of the subgroup has
degree equal to its image's cardinality, by Artin's fixed-field theorem. -/
theorem fixedField_degree_mul_index
    (ρ : G →* (L ≃ₐ[k] L)) (H : Subgroup G) (hker : ρ.ker ≤ H)
    {m D : ℕ} (hkernelCard : Nat.card ρ.ker = 2) (hgroup : Nat.card G = 2 * (m * D)) :
    Module.finrank (IntermediateField.fixedField (H.map ρ)) L * H.index = m * D := by
  let K := H.map ρ
  have : Finite K := Finite.of_surjective (ρ.subgroupMap H) (ρ.subgroupMap_surjective H)
  have := Fintype.ofFinite K
  have hArtin : Module.finrank (IntermediateField.fixedField K) L = Nat.card K := by
    rw [Nat.card_eq_fintype_card]
    exact FixedPoints.finrank_eq_card K L
  have hindex := Subgroup.relIndex_mul_index hker
  rw [Subgroup.relIndex_ker] at hindex
  have hwhole := ρ.ker.card_mul_index
  rw [hkernelCard, hgroup, ← hindex] at hwhole
  rw [hArtin]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hwhole

/-- Pulling back a minimizing function on the fixed field gives inequality (7.1). -/
theorem gonality_le_fixedField_degree_mul
    (hL : IsFunctionField k L) (ρ : G →* (L ≃ₐ[k] L)) (H : Subgroup G) :
    gonality k L ≤ Module.finrank (IntermediateField.fixedField (H.map ρ)) L *
      gonality k (IntermediateField.fixedField (H.map ρ)) := by
  have : Finite (H.map ρ) := Finite.of_surjective (ρ.subgroupMap H) (ρ.subgroupMap_surjective H)
  exact gonality_le_finrank_mul_gonality hL.of_isAlgebraic_top

private theorem fixedField_degree_pos (ρ : G →* (L ≃ₐ[k] L)) (H : Subgroup G) :
    0 < Module.finrank (IntermediateField.fixedField (H.map ρ)) L := by
  have : Finite (H.map ρ) := Finite.of_surjective (ρ.subgroupMap H) (ρ.subgroupMap_surjective H)
  exact Module.finrank_pos

/-- Theorem 7.5 for the fixed-field quotient once the function fields, group action, level-zero
gonality bound, and descent threshold are provided. -/
theorem quotient_gonality_lower_bound
    (F : IntermediateField k L) (hL : IsFunctionField k L)
    (ρ : G →* (L ≃ₐ[k] L)) (H : Subgroup G) (hker : ρ.ker ≤ H)
    {p m D : ℕ} (hp : 2 ≤ p) (hdegree : Module.finrank F L = m)
    (hkernelCard : Nat.card ρ.ker = 2) (hgroup : Nat.card G = 2 * (m * D))
    (hbase : (p - 1) * D ≤ 12 * (p ^ 2 + 1) * gonality k F)
    (hdescent : ∀ x : L, Transcendental k x →
      24 * Module.finrank k⟮x⟯ L < m * D → x ∈ F) :
    (p - 1) * H.index ≤ 12 * (p ^ 2 + 1) * gonality k (IntermediateField.fixedField (H.map ρ)) := by
  let n := Module.finrank (IntermediateField.fixedField (H.map ρ)) L
  have hpos : 0 < n := fixedField_degree_pos ρ H
  have hindex : n * H.index = m * D := fixedField_degree_mul_index ρ H hker hkernelCard hgroup
  have hfull := full_gonality_lower_bound F hL hp hdegree hbase hdescent
  have hpull := gonality_le_fixedField_degree_mul hL ρ H
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc
    _ = (p - 1) * (n * H.index) := by ring
    _ = (p - 1) * (m * D) := by rw [hindex]
    _ ≤ 12 * (p ^ 2 + 1) * gonality k L := hfull
    _ ≤ 12 * (p ^ 2 + 1) * (n * gonality k (IntermediateField.fixedField (H.map ρ))) :=
      Nat.mul_le_mul_left _ hpull
    _ = _ := by ring

/-- Proposition 7.6(b), with the comparison of normalized gonalities written by
cross-multiplication. -/
theorem quotient_gonality_ratio_lower_bound
    (F : IntermediateField k L) (hF : IsFunctionField k F) (hL : IsFunctionField k L)
    (ρ : G →* (L ≃ₐ[k] L)) (H : Subgroup G) (hker : ρ.ker ≤ H)
    {m D : ℕ} (hm : 0 < m) (hdegree : Module.finrank F L = m)
    (hkernelCard : Nat.card ρ.ker = 2) (hgroup : Nat.card G = 2 * (m * D))
    (hbase : 24 * gonality k F ≤ D)
    (hdescent : ∀ x : L, Transcendental k x →
      24 * Module.finrank k⟮x⟯ L < m * D → x ∈ F) :
    H.index * gonality k F ≤ D * gonality k (IntermediateField.fixedField (H.map ρ)) := by
  let n := Module.finrank (IntermediateField.fixedField (H.map ρ)) L
  have hindex : n * H.index = m * D := fixedField_degree_mul_index ρ H hker hkernelCard hgroup
  have hfull := full_gonality_eq_extensionDegree_mul F hF hL hdegree hbase hdescent
  have hpull := gonality_le_fixedField_degree_mul hL ρ H
  have hmul : m * (H.index * gonality k F) ≤
      m * (D * gonality k (IntermediateField.fixedField (H.map ρ))) := by
    calc
      _ = H.index * gonality k L := by rw [hfull]; ring
      _ ≤ H.index * (n * gonality k (IntermediateField.fixedField (H.map ρ))) :=
        Nat.mul_le_mul_left _ hpull
      _ = (n * H.index) * gonality k (IntermediateField.fixedField (H.map ρ)) := by ring
      _ = _ := by rw [hindex]; ring
  exact Nat.le_of_mul_le_mul_left hmul hm

end Quotient

#print axioms full_gonality_lower_bound
#print axioms full_gonality_eq_extensionDegree_mul
#print axioms minimizer_descends_of_base_gonality_lt
#print axioms fixedField_degree_mul_index
#print axioms quotient_gonality_lower_bound
#print axioms quotient_gonality_ratio_lower_bound

end IgusaGonality

end

section

/-!
# Principal-level indices and cusp estimates for Proposition 7.6

The cusp formula and the order of the level group both follow from the order of
`SL(2, ℤ/Nℤ)`. For the cusp estimate one can use the elementary lower bound
`1/2 ≤ ∏ (1 − q⁻²)`, which is already sufficient for all `N ≥ 6`.
-/

open TauCeti
open TauCeti.RiemannSurface Subgroup CongruenceSubgroup
open scoped MatrixGroups

namespace IgusaGonality

/-- The principal congruence subgroup index in the effective modular group. -/
noncomputable abbrev principalIndex (N : ℕ) : ℕ := (CongruenceSubgroup.Gamma N).withCenter.index

/-- The number of cusps of the compactified analytic curve of principal level `N`. -/
noncomputable abbrev principalCuspCount (N : ℕ) : ℕ :=
  Nat.card ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CuspOrbit

theorem principalIndex_eq_level_mul_cuspCount (N : ℕ) :
    principalIndex N = N * principalCuspCount N :=
  (mul_card_cuspOrbit_Gamma N).symm

theorem two_mul_principalIndex_eq_card_SL {N : ℕ} (hN : 3 ≤ N) :
    2 * principalIndex N = Nat.card SL(2, ZMod N) := by
  rw [principalIndex_eq_level_mul_cuspCount, ← mul_assoc]
  exact two_mul_mul_card_cuspOrbit_Gamma hN

theorem card_igusa_level_group {p e N : ℕ} (hp : p.Prime) (hN : 3 ≤ N) :
    Nat.card ((ZMod (p ^ e))ˣ × SL(2, ZMod N)) =
      2 * ((p ^ e).totient * principalIndex N) := by
  let : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcard : Nat.card (ZMod (p ^ e))ˣ = (p ^ e).totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rw [Nat.card_prod, hcard, ← two_mul_principalIndex_eq_card_SL hN]
  ring

/-- An elementary estimate on the number of cusps of principal level `N ≥ 3`. -/
theorem level_sq_le_four_mul_principalCuspCount {N : ℕ} (hN : 3 ≤ N) :
    N ^ 2 ≤ 4 * principalCuspCount N := by
  let S := N.primeFactors
  let u := principalCuspCount N
  have hq (q : ℕ) (hq : q ∈ S) : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
  have hsub (q : ℕ) (hq' : q ∈ S) : 1 ≤ q ^ 2 := by
    have := hq q hq'
    rw [pow_two]
    nlinarith
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hDen : (∏ q ∈ S, (q : ℚ) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq' ↦
      pow_ne_zero _ (by exact_mod_cast (by have := hq q hq'; omega : q ≠ 0))
  have hcastSub : ((∏ q ∈ S, (q ^ 2 - 1) : ℕ) : ℚ) =
      ∏ q ∈ S, ((q : ℚ) ^ 2 - 1) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun q hq' ↦ by rw [Nat.cast_sub (hsub q hq'), Nat.cast_pow, Nat.cast_one]
  have hprod : (∏ q ∈ S, (1 - 1 / (q : ℚ) ^ 2)) =
      (∏ q ∈ S, ((q : ℚ) ^ 2 - 1)) / (∏ q ∈ S, (q : ℚ) ^ 2) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro q hq'
    rw [sub_div, div_self (pow_ne_zero 2 (by exact_mod_cast (by
      have := hq q hq'
      omega : q ≠ 0)))]
  have hnat : (2 * N * u) * ∏ q ∈ S, q ^ 2 = N ^ 3 * ∏ q ∈ S, (q ^ 2 - 1) := by
    rw [show 2 * N * u = Nat.card SL(2, ZMod N) from two_mul_mul_card_cuspOrbit_Gamma hN]
    exact natCard_SL_fin_two_zmod_mul_prod_primeFactors N
  have hrat : 2 * (N : ℚ) * (u : ℚ) * ∏ q ∈ S, (q : ℚ) ^ 2 =
      (N : ℚ) ^ 3 * ∏ q ∈ S, ((q : ℚ) ^ 2 - 1) := by
    calc
      _ = (((2 * N * u) * ∏ q ∈ S, q ^ 2 : ℕ) : ℚ) := by push_cast; rfl
      _ = ((N ^ 3 * ∏ q ∈ S, (q ^ 2 - 1) : ℕ) : ℚ) := congrArg (fun n : ℕ ↦ (n : ℚ)) hnat
      _ = _ := by rw [Nat.cast_mul, Nat.cast_pow, hcastSub]
  have hform : 2 * (u : ℚ) = (N : ℚ) ^ 2 * ∏ q ∈ S, (1 - 1 / (q : ℚ) ^ 2) := by
    rw [hprod, ← mul_div_assoc]
    apply (eq_div_iff hDen).mpr
    apply mul_left_cancel₀ hN0
    linear_combination hrat
  have hhalf : (1 : ℚ) / 2 ≤ ∏ q ∈ S, (1 - 1 / (q : ℚ) ^ 2) :=
    half_le_prod_one_sub_one_div_sq (f := id) (fun _ _ _ _ h ↦ h) hq
  have hresult : (N : ℚ) ^ 2 ≤ 4 * (u : ℚ) := by
    linarith [mul_le_mul_of_nonneg_left hhalf (sq_nonneg (N : ℚ)), hform]
  exact_mod_cast hresult

theorem principalCuspCount_four : principalCuspCount 4 = 6 := by
  have h := two_mul_mul_card_cuspOrbit_Gamma (N := 4) (by decide)
  rw [show (4 : ℕ) = 2 ^ 2 by decide, Matrix.natCard_SL_zmod_pow (by decide),
    natCard_SL_fin_two_zmod, Fintype.card_fin] at h
  change 2 * 4 * principalCuspCount 4 = 48 at h
  omega

theorem principalCuspCount_five : principalCuspCount 5 = 12 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := two_mul_mul_card_cuspOrbit_Gamma (N := 5) (by decide)
  rw [natCard_SL_fin_two_zmod] at h
  change 2 * 5 * principalCuspCount 5 = 120 at h
  omega

theorem principalIndex_four : principalIndex 4 = 24 := by
  rw [principalIndex_eq_level_mul_cuspCount 4, principalCuspCount_four]

theorem eight_lt_principalCuspCount {N : ℕ} (hN : 5 ≤ N) : 8 < principalCuspCount N := by
  by_cases h : N = 5
  · rw [h, principalCuspCount_five]
    decide
  have h6 : 6 ≤ N := by omega
  have h36 : 36 ≤ N ^ 2 := Nat.pow_le_pow_left h6 2
  have := level_sq_le_four_mul_principalCuspCount (by omega : 3 ≤ N)
  omega

/-- The numerical deduction at the start of Proposition 7.6. The genus comparison with
the complex modular curve and the geometric gonality bound are the two inputs. -/
theorem principal_base_gonality_bound_of_genus {k F : Type*} [Field k] [Field F] [Algebra k F]
    {N : ℕ} (hN : 4 ≤ N)
    (hgenus : 12 * genus k F + 6 * principalCuspCount N = 12 + principalIndex N)
    (hgonality : 2 * gonality k F ≤ genus k F + 3) :
    24 * gonality k F ≤ principalIndex N ∧
      (5 ≤ N → 24 * gonality k F < principalIndex N) := by
  constructor
  · by_cases h : N = 4
    · rw [h, principalCuspCount_four, principalIndex_four] at hgenus
      rw [h, principalIndex_four]
      omega
    · have := eight_lt_principalCuspCount (by omega : 5 ≤ N)
      omega
  · intro h
    have := eight_lt_principalCuspCount h
    omega

#print axioms card_igusa_level_group
#print axioms principalCuspCount_four
#print axioms eight_lt_principalCuspCount
#print axioms principal_base_gonality_bound_of_genus

end IgusaGonality

end

section

/-!
# Theorem 7.5 and Proposition 7.6 from the geometric input of the Igusa tower
-/

open TauCeti
open IgusaDegreeDescent
open scoped IntermediateField MatrixGroups

namespace IgusaGonality

/-- The group that changes the Igusa generator and the prime-to-`p` level basis. -/
abbrev LevelGroup (p e N : ℕ) := (ZMod (p ^ e))ˣ × SL(2, ZMod N)

abbrev diagonalSign (p e N : ℕ) : LevelGroup p e N := (-1, -1)

theorem diagonalSign_ne_one {p e N : ℕ} (hN : 3 ≤ N) :
    diagonalSign p e N ≠ 1 := by
  intro h
  have hentry := congrArg (fun x : LevelGroup p e N ↦ x.2.val 0 0) h
  have hneg : (-1 : ZMod N) = 1 := by simpa using hentry
  rcases ZMod.neg_one_eq_one_iff.mp hneg with h | h <;> omega

theorem card_kernel_of_eq_diagonalSigns {k L : Type*} [Field k] [Field L] [Algebra k L]
    {p e N : ℕ} (hN : 3 ≤ N) (ρ : LevelGroup p e N →* (L ≃ₐ[k] L))
    (hker : (ρ.ker : Set (LevelGroup p e N)) = {diagonalSign p e N, 1}) :
    Nat.card ρ.ker = 2 := by
  change (ρ.ker : Set (LevelGroup p e N)).ncard = 2
  rw [hker, Set.ncard_pair (diagonalSign_ne_one (p := p) (e := e) hN)]

theorem kernel_le_of_diag_mem {k L : Type*} [Field k] [Field L] [Algebra k L]
    {p e N : ℕ} (ρ : LevelGroup p e N →* (L ≃ₐ[k] L)) (H : Subgroup (LevelGroup p e N))
    (hker : (ρ.ker : Set (LevelGroup p e N)) = {diagonalSign p e N, 1})
    (hH : diagonalSign p e N ∈ H) :
    ρ.ker ≤ H := by
  intro a ha
  change a ∈ (ρ.ker : Set (LevelGroup p e N)) at ha
  rw [hker] at ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl
  · exact hH
  · exact H.one_mem

/-- The function-field and ramification data of the successive geometric Igusa levels.
The positive later-step degrees are part of their ramification data. -/
structure TowerData (k L : Type*) [Field k] [Field L] [Algebra k L] (p e N : ℕ) where
  prime : p.Prime
  levels : ℕ → IntermediateField k L
  monotone : Monotone levels
  top_eq : levels e = ⊤
  functionField : ∀ r ≤ e, IsFunctionField k (levels r)
  firstDegree : 0 < e → (levels 0).relfinrank (levels 1) = p - 1
  ramification : ∀ r < e,
    HasIgusaTowerStepRamification (monotone (Nat.le_succ r)) p r (principalIndex N)

namespace TowerData

variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable {p e N : ℕ} (T : TowerData k L p e N)

/-- The tower degree from any positive level is the product of the later degree-`p` steps. -/
theorem positiveLevel_degree {r : ℕ} (hr : 0 < r) (hre : r ≤ e) :
    Module.finrank (T.levels r) L = p ^ (e - r) := by
  have hrec (s : ℕ) :
      ∀ r, 0 < r → r ≤ e → e - r = s → Module.finrank (T.levels r) L = p ^ (e - r) := by
    induction s with
    | zero =>
      intro r _ hre hs
      have h : r = e := by omega
      rw [h, T.top_eq, IntermediateField.finrank_top, Nat.sub_self, pow_zero]
    | succ s ih =>
      intro r hr _ hs
      have hlt : r < e := by omega
      have hstep := (T.ramification r hlt).relfinrank_eq_prime hr
      have htail := ih (r + 1) (by omega) (by omega) (by omega)
      rw [← IntermediateField.relfinrank_mul_finrank_top (T.monotone (Nat.le_succ r)),
        hstep, htail, hs, show e - (r + 1) = s by omega, pow_succ, mul_comm]
  exact hrec (e - r) r hr hre rfl

/-- The degree from level zero is the Euler totient of the Igusa prime power. -/
theorem levelZero_degree :
    Module.finrank (T.levels 0) L = (p ^ e).totient := by
  rcases Nat.eq_zero_or_pos e with he | he
  · have htop : T.levels 0 = ⊤ := by simpa only [he] using T.top_eq
    rw [htop, IntermediateField.finrank_top, he, pow_zero, Nat.totient_one]
  · rw [← IntermediateField.relfinrank_mul_finrank_top (T.monotone (by decide : 0 ≤ 1)),
      T.firstDegree he, T.positiveLevel_degree (by decide : 0 < 1) he,
      Nat.totient_prime_pow T.prime he, mul_comm]

include T in
theorem totient_pos : 0 < (p ^ e).totient :=
  Nat.totient_pos.mpr (pow_pos T.prime.pos e)

include T in
theorem top_functionField : IsFunctionField k L := by
  have : FiniteDimensional (T.levels 0) L :=
    Module.finite_of_finrank_pos (T.levelZero_degree ▸ T.totient_pos)
  exact (T.functionField 0 (Nat.zero_le e)).finite_extension

/-- The descent threshold is valid at every level. At level zero all functions descend. -/
theorem descends [IsAlgClosed k] {x : L}
    (hx : 24 * Module.finrank k⟮x⟯ L < (p ^ e).totient * principalIndex N) :
    x ∈ T.levels 0 := by
  rcases Nat.eq_zero_or_pos e with he | he
  · have htop : T.levels 0 = ⊤ := by simpa only [he] using T.top_eq
    rw [htop]
    exact IntermediateField.mem_top
  · exact igusa_descends_of_ramification_data T.prime he T.levels T.monotone T.top_eq
      T.functionField (fun r hr ↦ T.positiveLevel_degree (Nat.succ_pos r) (by omega))
      T.ramification hx

/-- Function-field Theorem 7.5 for `N ≥ 3`. The input `baseBound` is the bound of Theorem 1.2
on the prime-to-`p` level. The fixed field encodes the quotient by `H`. -/
theorem theorem_7_5 [IsAlgClosed k] (hN : 3 ≤ N)
    (ρ : LevelGroup p e N →* (L ≃ₐ[k] L)) (H : Subgroup (LevelGroup p e N))
    (hker : (ρ.ker : Set (LevelGroup p e N)) = {diagonalSign p e N, 1})
    (hH : diagonalSign p e N ∈ H)
    (baseBound : (p - 1) * principalIndex N ≤
      12 * (p ^ 2 + 1) * gonality k (T.levels 0)) :
    (p - 1) * H.index ≤ 12 * (p ^ 2 + 1) * gonality k (IntermediateField.fixedField (H.map ρ)) := by
  have : NeZero N := ⟨by omega⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ T.prime.ne_zero⟩
  exact quotient_gonality_lower_bound (T.levels 0) T.top_functionField ρ H
    (kernel_le_of_diag_mem ρ H hker hH) T.prime.two_le T.levelZero_degree
    (card_kernel_of_eq_diagonalSigns hN ρ hker) (card_igusa_level_group T.prime hN)
    baseBound (fun _ _ h ↦ T.descends h)

/-- Function-field Proposition 7.6(a). The two inputs compare the base genus to the modular
cusp formula and bound geometric gonality by half the genus plus three. -/
theorem proposition_7_6_a [IsAlgClosed k] (hN : 4 ≤ N)
    (hgenus : 12 * genus k (T.levels 0) + 6 * principalCuspCount N = 12 + principalIndex N)
    (hgonality : 2 * gonality k (T.levels 0) ≤ genus k (T.levels 0) + 3) :
    gonality k L = (p ^ e).totient * gonality k (T.levels 0) ∧
    (5 ≤ N → ∀ x : L, Transcendental k x →
      Module.finrank k⟮x⟯ L = gonality k L → x ∈ T.levels 0) := by
  obtain ⟨hbase, hstrict⟩ := principal_base_gonality_bound_of_genus hN hgenus hgonality
  have hF := T.functionField 0 (Nat.zero_le e)
  refine ⟨full_gonality_eq_extensionDegree_mul _ hF T.top_functionField T.levelZero_degree hbase
    (fun _ _ h ↦ T.descends h), ?_⟩
  intro hN' x hx hd
  exact minimizer_descends_of_base_gonality_lt _ hF T.totient_pos T.levelZero_degree
    (hstrict hN') (fun _ _ h ↦ T.descends h) hx hd

/-- Function-field Proposition 7.6(b), with the ratio inequality cross-multiplied. -/
theorem proposition_7_6_b [IsAlgClosed k] (hN : 4 ≤ N)
    (ρ : LevelGroup p e N →* (L ≃ₐ[k] L)) (H : Subgroup (LevelGroup p e N))
    (hker : (ρ.ker : Set (LevelGroup p e N)) = {diagonalSign p e N, 1})
    (hH : diagonalSign p e N ∈ H)
    (hgenus : 12 * genus k (T.levels 0) + 6 * principalCuspCount N = 12 + principalIndex N)
    (hgonality : 2 * gonality k (T.levels 0) ≤ genus k (T.levels 0) + 3) :
    H.index * gonality k (T.levels 0) ≤
      principalIndex N * gonality k (IntermediateField.fixedField (H.map ρ)) := by
  have hN' : 3 ≤ N := by omega
  have : NeZero N := ⟨by omega⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ T.prime.ne_zero⟩
  exact quotient_gonality_ratio_lower_bound (T.levels 0) (T.functionField 0 (Nat.zero_le e))
    T.top_functionField ρ H (kernel_le_of_diag_mem ρ H hker hH) T.totient_pos T.levelZero_degree
    (card_kernel_of_eq_diagonalSigns hN' ρ hker) (card_igusa_level_group T.prime hN')
    (principal_base_gonality_bound_of_genus hN hgenus hgonality).1
    (fun _ _ h ↦ T.descends h)

end TowerData

section TameLevel

/-- Reduction of the full level group along a divisor of the tame level. -/
def tameReduction (p e : ℕ) {N M : ℕ} (h : N ∣ M) :
    LevelGroup p e M →* LevelGroup p e N :=
  (MonoidHom.id _).prodMap (Matrix.SpecialLinearGroup.map (ZMod.castHom h (ZMod N)))

theorem tameReduction_surjective (p e : ℕ) {N M : ℕ} (h : N ∣ M) :
    Function.Surjective (tameReduction p e h) := by
  intro ⟨a, A⟩
  obtain ⟨B, hB⟩ := (Matrix.SpecialLinearGroup.map_intCast_zmod_surjective
    (n := Fin 2) (d := N)) A
  refine ⟨(a, Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M)) B), Prod.ext rfl ?_⟩
  change Matrix.SpecialLinearGroup.map (ZMod.castHom h (ZMod N))
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M)) B) = A
  have hmap : (ZMod.castHom h (ZMod N)).comp (Int.castRingHom (ZMod M)) =
      Int.castRingHom (ZMod N) := by
    ext z
    simp
  rw [← MonoidHom.comp_apply, Matrix.SpecialLinearGroup.map_comp_map, hmap]
  exact hB

theorem tameReduction_diagonalSign (p e : ℕ) {N M : ℕ} (h : N ∣ M) :
    tameReduction p e h (diagonalSign p e M) = diagonalSign p e N := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  ext i j
  by_cases hij : i = j
  · subst j
    have hneg : (ZMod.castHom h (ZMod N)) (-1) = -1 := by rw [map_neg, map_one]
    simpa [tameReduction, diagonalSign, ZMod.castHom_apply] using hneg
  · simp [tameReduction, diagonalSign, hij]

theorem exists_tame_multiple_ge_three {p N : ℕ} (hp : p.Prime) (hN : 0 < N)
    (hpN : ¬ p ∣ N) : ∃ M, 3 ≤ M ∧ N ∣ M ∧ ¬ p ∣ M := by
  refine ⟨N * (p + 1), ?_, dvd_mul_right _ _, ?_⟩
  · calc
      3 ≤ p + 1 := by have := hp.two_le; omega
      _ = 1 * (p + 1) := (one_mul _).symm
      _ ≤ N * (p + 1) := Nat.mul_le_mul_right _ hN
  · intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact hpN h
    · exact hp.not_dvd_one (by simpa using Nat.dvd_sub h (dvd_refl p))

variable {k L L' G G' : Type*} [Field k] [Field L] [Field L']
variable [Algebra k L] [Algebra k L'] [Group G] [Group G']

/-- Fixed fields for `H` and its inverse image agree under a compatible field inclusion
whose image is the fixed field of the level-reduction kernel. -/
theorem map_fixedField_eq_fixedField_comap
    (ψ : G' →* G) (hψ : Function.Surjective ψ) (i : L →ₐ[k] L')
    (ρ : G →* (L ≃ₐ[k] L)) (ρ' : G' →* (L' ≃ₐ[k] L')) (H : Subgroup G)
    (hcompat : ∀ g x, i (ρ (ψ g) x) = ρ' g (i x))
    (himage : i.fieldRange = IntermediateField.fixedField (ψ.ker.map ρ')) :
    (IntermediateField.fixedField (H.map ρ)).map i =
      IntermediateField.fixedField ((H.comap ψ).map ρ') := by
  ext z
  constructor
  · intro hz
    rw [IntermediateField.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
    rw [IntermediateField.mem_fixedField_iff] at hx
    rw [← hcompat, hx (ρ (ψ γ)) (Subgroup.mem_map.mpr ⟨ψ γ, hγ, rfl⟩)]
  · intro hz
    have hz' := hz
    rw [IntermediateField.mem_fixedField_iff] at hz'
    have hrange : z ∈ i.fieldRange := by
      rw [himage, IntermediateField.mem_fixedField_iff]
      intro g hg
      obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
      have hγ' : ψ γ ∈ H := by rw [MonoidHom.mem_ker.mp hγ]; exact H.one_mem
      exact hz' _ (Subgroup.mem_map.mpr ⟨γ, hγ', rfl⟩)
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.mp hrange
    rw [IntermediateField.mem_map]
    refine ⟨x, ?_, rfl⟩
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
    obtain ⟨γ', rfl⟩ := hψ γ
    apply i.injective
    change i (ρ (ψ γ') x) = i x
    rw [hcompat]
    exact hz' _ (Subgroup.mem_map.mpr ⟨γ', hγ, rfl⟩)

end TameLevel

/-- Theorem 7.5 at a smaller prime-to-`p` level, given the compatible inclusion of its
geometric function field into one at a multiple of level at least three. -/
theorem theorem_7_5_of_tamePadding {k L L' : Type*} [Field k] [Field L] [Field L']
    [Algebra k L] [Algebra k L'] [IsAlgClosed k]
    {p e N M : ℕ} (T : TowerData k L' p e M) (hM : 3 ≤ M) (hNM : N ∣ M)
    (ρ : LevelGroup p e N →* (L ≃ₐ[k] L)) (ρ' : LevelGroup p e M →* (L' ≃ₐ[k] L'))
    (H : Subgroup (LevelGroup p e N)) (i : L →ₐ[k] L')
    (hcompat : ∀ g x, i (ρ (tameReduction p e hNM g) x) = ρ' g (i x))
    (himage : i.fieldRange =
      IntermediateField.fixedField ((tameReduction p e hNM).ker.map ρ'))
    (hker : (ρ'.ker : Set (LevelGroup p e M)) = {diagonalSign p e M, 1})
    (hH : diagonalSign p e N ∈ H)
    (baseBound : (p - 1) * principalIndex M ≤
      12 * (p ^ 2 + 1) * gonality k (T.levels 0)) :
    (p - 1) * H.index ≤ 12 * (p ^ 2 + 1) * gonality k (IntermediateField.fixedField (H.map ρ)) := by
  let ψ := tameReduction p e hNM
  let H' := H.comap ψ
  have hH' : diagonalSign p e M ∈ H' := by
    change ψ (diagonalSign p e M) ∈ H
    rw [tameReduction_diagonalSign]
    exact hH
  have hbound := T.theorem_7_5 hM ρ' H' hker hH' baseBound
  have hψ := tameReduction_surjective p e hNM
  have hi := H.index_comap_of_surjective hψ
  have hF := map_fixedField_eq_fixedField_comap ψ hψ i ρ ρ' H hcompat himage
  let f := ((IntermediateField.fixedField (H.map ρ)).equivMap i).trans
    (IntermediateField.equivOfEq hF)
  change (p - 1) * H'.index ≤
    12 * (p ^ 2 + 1) * gonality k (IntermediateField.fixedField (H'.map ρ')) at hbound
  rw [hi, ← f.gonality_eq] at hbound
  exact hbound

#print axioms TowerData.levelZero_degree
#print axioms TowerData.theorem_7_5
#print axioms theorem_7_5_of_tamePadding
#print axioms TowerData.proposition_7_6_a
#print axioms TowerData.proposition_7_6_b

end IgusaGonality

end
