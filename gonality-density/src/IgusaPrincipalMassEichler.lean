import IgusaPrincipalMassCount
import IgusaPrincipalMassAut
import IgusaPrincipalMassLegendreFibres
import IgusaLegendreHasse
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular

/-!
# Eichler's mass and the principal-level supersingular count in Lemma 7.2

In characteristic greater than three every geometric supersingular class of
automorphism order `a` contributes `12 / a` Legendre parameters. The set
of all these parameters is the set of geometric roots of the Deuring
polynomial, which has cardinality `(p - 1) / 2`.
-/

open TauCeti WeierstrassCurve Polynomial NajmanSupersingular
open scoped BigOperators

namespace IgusaPrincipalMass

noncomputable section

variable {K : Type*} [Field K]

private abbrev DeuringRoots (K : Type*) [Field K] (m : ℕ) :=
  {l : K // (deuringPolynomial K m).eval l = 0}

variable {p m : ℕ} [CharP K p] [Fact p.Prime]
variable (hp : p = 2 * m + 1) (h₂ : (2 : K) ≠ 0)

include hp h₂ in
/-- The Hasse criterion applied to an elliptic Legendre equation. -/
theorem legendre_supersingular_iff_deuring_root (l : K) [(legendre l).IsElliptic] :
    (legendre l).IsSupersingular p ↔ (deuringPolynomial K m).eval l = 0 := by
  rw [isSupersingular_iff_coeff_invariantDifferential_formalGroup_eq_zero,
    IgusaLegendreHasse.hasse_eq_binomial l hp h₂, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
  simp only [deuringPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
include h₂ in
private theorem legendreOfFibre_isElliptic {j : K} (l : LegendreFibre j) :
    (legendre l.val).IsElliptic :=
  (isElliptic_legendre_iff_ne_zero l.val h₂).mpr (legendreFibre_ne_zero_one h₂ l)

omit [IsAlgClosed K] in
private theorem j_legendreOfFibre {j : K} (l : LegendreFibre j) :
    @WeierstrassCurve.j K _ (legendre l.val) (legendreOfFibre_isElliptic h₂ l) = j := by
  have := legendreOfFibre_isElliptic h₂ l
  exact (legendre_j_eq_iff_eval_zero l.val j h₂).mpr l.property

omit [CharP K p] [Fact p.Prime] in
include h₂ in
private theorem supersingular_legendreOfFibre (j : SupersingularJ K p) (l : LegendreFibre j.val) :
    (legendre l.val).IsSupersingular p := by
  have := legendreOfFibre_isElliptic h₂ l
  have hj : (representative j).equation.j = (legendre l.val).j :=
    (representative_j j).trans (j_legendreOfFibre h₂ l).symm
  obtain ⟨C, hC⟩ := (representative j).equation.exists_variableChange_of_j_eq (legendre l.val) hj
  rw [← hC, isSupersingular_variableChange_iff]
  exact (representative j).supersingular

include hp h₂ in
private def legendreRootMap (z : Σ j : SupersingularJ K p, LegendreFibre j.val) :
    DeuringRoots K m := by
  have := legendreOfFibre_isElliptic h₂ z.2
  exact ⟨z.2.val, (legendre_supersingular_iff_deuring_root hp h₂ z.2.val).mp
    (supersingular_legendreOfFibre h₂ z.1 z.2)⟩

include hp h₂ in
/-- All the parameters lying over geometric supersingular classes are exactly the roots of
the Deuring polynomial. -/
def supersingularLegendreFibresEquivRoots :
    (Σ j : SupersingularJ K p, LegendreFibre j.val) ≃ DeuringRoots K m :=
  Equiv.ofBijective (legendreRootMap hp h₂) ⟨by
    rintro ⟨j, l⟩ ⟨k, l'⟩ h
    have hl : l.val = l'.val := congrArg Subtype.val h
    have := legendreOfFibre_isElliptic h₂ l
    have := legendreOfFibre_isElliptic h₂ l'
    have hJ : (legendre l.val).j = (legendre l'.val).j := by
      rw [legendre_j, legendre_j, hl]
    have hjk : j = k := Subtype.ext ((j_legendreOfFibre h₂ l).symm.trans
      (hJ.trans (j_legendreOfFibre h₂ l')))
    subst k
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hl)), by
    intro l
    have hl₀ : l.val ≠ 0 := by
      intro h
      have hh := l.property
      rw [h, deuringPolynomial_eval_zero] at hh
      exact one_ne_zero hh
    have hl₁ : l.val ≠ 1 := by
      intro h
      have hh := l.property
      rw [h] at hh
      exact deuringPolynomial_eval_one_ne_zero (Fact.out : p.Prime) (by omega : 2 * m < p) hh
    have he : (legendre l.val).IsElliptic := (isElliptic_legendre_iff_ne_zero l.val h₂).mpr ⟨hl₀, hl₁⟩
    let s : SupersingularModel K p := ⟨legendre l.val, he,
      (legendre_supersingular_iff_deuring_root hp h₂ l.val).mpr l.property⟩
    let j : SupersingularJ K p := ⟨s.equation.j, ⟨s, rfl⟩⟩
    have hj : (legendre l.val).j = j.val := rfl
    let a : LegendreFibre j.val := ⟨l.val, (legendre_j_eq_iff_eval_zero l.val j.val h₂).mp hj⟩
    exact ⟨⟨j, a⟩, Subtype.ext rfl⟩⟩

variable (h₃ : (3 : K) ≠ 0)

include h₂ h₃ in
private theorem legendreFibre_card_pos (j : K) : 0 < Nat.card (LegendreFibre j) := by
  by_cases hj₀ : j = 0
  · rw [hj₀, card_legendreFibre_zero h₂ h₃]
    decide
  by_cases hj₁ : j = 1728
  · rw [hj₁, card_legendreFibre_1728 h₂ h₃]
    decide
  rw [card_legendreFibre_other h₂ hj₀ hj₁]
  decide

include hp h₂ h₃ in
/-- The geometric supersingular j-invariants form a finite type. -/
theorem finite_supersingularJ_of_deuring :
    Finite (SupersingularJ K p) := by
  let f := deuringPolynomial K m
  have hf : f.Separable := separable_deuringPolynomial (Fact.out : p.Prime) (by omega : 2 * m < p)
  classical
  let e : DeuringRoots K m ≃ f.roots.toFinset :=
    Equiv.subtypeEquivRight fun l ↦ by
      change f.eval l = 0 ↔ l ∈ f.roots.toFinset
      simp only [Multiset.mem_toFinset, mem_roots hf.ne_zero, IsRoot.def]
  have := Finite.of_equiv _ e.symm
  have := Finite.of_equiv _ (supersingularLegendreFibresEquivRoots hp h₂).symm
  apply Finite.of_surjective (fun z : Σ j : SupersingularJ K p, LegendreFibre j.val ↦ z.1)
  intro j
  have hcard := legendreFibre_card_pos h₂ h₃ j.val
  obtain ⟨l⟩ := Nat.card_pos_iff.mp hcard |>.1
  exact ⟨⟨j, l⟩, rfl⟩

omit [CharP K p] [Fact p.Prime] in
include h₂ h₃ in
private theorem legendreFibre_card_mul_autGroup (j : SupersingularJ K p) :
    Nat.card (LegendreFibre j.val) * Nat.card (representative j).equation.autGroup = 12 := by
  by_cases h₀ : j.val = 0
  · rw [show Nat.card (LegendreFibre j.val) = 2 by rw [h₀, card_legendreFibre_zero h₂ h₃],
      card_autGroup_of_j_zero h₂ h₃ _ ((representative_j j).trans h₀)]
  by_cases h₁ : j.val = 1728
  · rw [show Nat.card (LegendreFibre j.val) = 3 by rw [h₁, card_legendreFibre_1728 h₂ h₃],
      card_autGroup_of_j_1728 h₂ h₃ _ ((representative_j j).trans h₁)]
  rw [card_legendreFibre_other h₂ h₀ h₁, card_autGroup_of_j_other _
    ((representative_j j).trans_ne h₀) ((representative_j j).trans_ne h₁)]

include hp h₂ h₃ in
/-- **Eichler's mass formula** for the geometric supersingular elliptic curves in
characteristic greater than three. -/
theorem eichlerMass_of_deuring [Fintype (SupersingularJ K p)] :
    eichlerMass K p = ((p : ℚ) - 1) / 24 := by
  classical
  let (j : SupersingularJ K p) : Finite (LegendreFibre j.val) :=
    Nat.finite_of_card_ne_zero (legendreFibre_card_pos h₂ h₃ j.val).ne'
  let (j : SupersingularJ K p) : Fintype (LegendreFibre j.val) := Fintype.ofFinite _
  have hcard : (∑ j : SupersingularJ K p, Nat.card (LegendreFibre j.val)) = m := by
    rw [← Nat.card_sigma]
    exact (Nat.card_congr (supersingularLegendreFibresEquivRoots hp h₂)).trans
      (card_deuringRoots (K := K) (Fact.out : p.Prime) (by omega : 2 * m < p))
  have hmass : (m : ℚ) = 12 * eichlerMass K p := calc
    (m : ℚ) = ∑ j : SupersingularJ K p, (Nat.card (LegendreFibre j.val) : ℚ) := by
      exact_mod_cast hcard.symm
    _ = ∑ j : SupersingularJ K p, 12 * (1 / (Nat.card (representative j).equation.autGroup : ℚ)) := by
      apply Finset.sum_congr rfl
      intro j _
      have hn : (Nat.card (representative j).equation.autGroup : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.card_pos (α := (representative j).equation.autGroup)).ne'
      rw [← mul_div_assoc, mul_one, eq_div_iff hn]
      exact_mod_cast legendreFibre_card_mul_autGroup h₂ h₃ j
    _ = 12 * eichlerMass K p := by rw [eichlerMass, automorphismMass, Finset.mul_sum]
  have hpq : (p : ℚ) = 2 * m + 1 := by exact_mod_cast hp
  rw [hpq]
  linarith

end

section Cardinality

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
variable {p N : ℕ} [CharP K p] [NeZero N]
variable (hp : p.Prime) (hlevel : 3 ≤ N) (hN : (N : K) ≠ 0)
variable (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N)

include hp hlevel hζ in
/-- **Lemma 7.2.** The number of geometric supersingular points in the fixed Weil-pairing
fibre of the actual full-level modular scheme is `(p - 1) * DΓ(N) / 12`. -/
theorem card_supersingularPoints :
    (Nat.card (SupersingularPoints K p N hN ζ) : ℚ) =
      ((p : ℚ) - 1) * IgusaGonality.principalIndex N / 12 := by
  by_cases hp₂ : p = 2
  · subst p
    exact (card_supersingularPoints_two N hN hlevel ζ hζ).trans (by
      push_cast
      ring)
  by_cases hp₃ : p = 3
  · subst p
    exact (card_supersingularPoints_three N hN hlevel ζ hζ).trans (by
      push_cast
      ring)
  have hp3 : 3 < p := by
    have := hp.two_le
    omega
  have h₂ : (2 : K) ≠ 0 := by
    exact (not_congr (CharP.cast_eq_zero_iff K p 2)).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h₃ : (3 : K) ≠ 0 := by
    exact (not_congr (CharP.cast_eq_zero_iff K p 3)).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) hp3)
  let m := (p - 1) / 2
  have ho : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr hp₂
  have hp' : p = 2 * m + 1 := by dsimp [m]; omega
  have : Fact p.Prime := ⟨hp⟩
  have := finite_supersingularJ_of_deuring hp' h₂ h₃
  let : Fintype (SupersingularJ K p) := Fintype.ofFinite _
  exact card_supersingularPoints_of_eichler K p N hN ζ hlevel hζ
    (eichlerMass_of_deuring hp' h₂ h₃)

include hp hlevel hζ in
/-- The same count in natural-number arithmetic. The exact rational formula proves that
the numerator is divisible by twelve. -/
theorem card_supersingularPoints_nat :
    Nat.card (SupersingularPoints K p N hN ζ) =
      (p - 1) * IgusaGonality.principalIndex N / 12 := by
  let c := Nat.card (SupersingularPoints K p N hN ζ)
  have he : (c : ℚ) = ((p : ℚ) - 1) * IgusaGonality.principalIndex N / 12 :=
    card_supersingularPoints hp hlevel hN ζ hζ
  have hh := (eq_div_iff (by decide : (12 : ℚ) ≠ 0)).mp he
  have hp₁ : 1 ≤ p := hp.two_le.trans' (by decide)
  rw [← Nat.cast_one, ← Nat.cast_sub hp₁] at hh
  have hc : c * 12 = (p - 1) * IgusaGonality.principalIndex N := by exact_mod_cast hh
  exact (Nat.mul_div_cancel c (by decide : 0 < 12)).symm.trans (congrArg (· / 12) hc)

#print axioms eichlerMass_of_deuring
#print axioms card_supersingularPoints_nat

end Cardinality

section PrimeField

variable {p N : ℕ} [Fact p.Prime] [NeZero N]
variable (hlevel : 3 ≤ N) (hN : ¬ p ∣ N)

local notation "K" => AlgebraicClosure (ZMod p)
noncomputable local instance : DecidableEq K := Classical.decEq _

include hlevel in
/-- Lemma 7.2 over the algebraic closure of the prime field, for every choice of primitive
Weil-pairing value. -/
theorem card_supersingularPoints_algClosure
    (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    Nat.card (SupersingularPoints K p N ((not_congr (CharP.cast_eq_zero_iff K p N)).mpr hN) ζ) =
      (p - 1) * IgusaGonality.principalIndex N / 12 :=
  card_supersingularPoints_nat (Fact.out : p.Prime) hlevel _ ζ hζ

include hN in
/-- A primitive Weil-pairing value exists for every permissible level over the algebraic
closure of the prime field. -/
theorem exists_primitiveWeilRoot_algClosure :
    ∃ ζ : Additive (rootsOfUnity N K), IsPrimitiveRoot (ζ.toMul : Kˣ) N := by
  have := NeZero.mk ((not_congr (CharP.cast_eq_zero_iff K p N)).mpr hN)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  refine ⟨Additive.ofMul hζ.toRootsOfUnity, IsPrimitiveRoot.coe_units_iff.mp ?_⟩
  change IsPrimitiveRoot (((hζ.toRootsOfUnity : rootsOfUnity N K) : Kˣ) : K) N
  rwa [hζ.val_toRootsOfUnity_coe]

#print axioms card_supersingularPoints_algClosure

end PrimeField

end IgusaPrincipalMass
