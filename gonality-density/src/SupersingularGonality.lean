import TauCeti.FieldTheory.FunctionField.Gonality.Basic
import TauCeti.FieldTheory.IntermediateField.Map
import TauCeti.FieldTheory.RatFunc.PowerTower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.FieldPoints
import TauCeti.AlgebraicGeometry.Scheme.Place.Hom
import TauCeti.AlgebraicGeometry.Scheme.Place.Injective
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.Data.ZMod.Torsion
import TauCeti.NumberTheory.ArithmeticFunction.JordanTotient
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TateNormalForm
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.AlgebraicGeometry.Frobenius.FiniteField
import TauCeti.AlgebraicGeometry.Frobenius.Perfect
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Basic
import TauCeti.FieldTheory.FunctionField.Frobenius
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import TauCeti.FieldTheory.FunctionField.Gonality.Extension
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
import TauCeti.AlgebraicGeometry.EllipticCurve.DeuringNormalForm
import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.TateNormalForm
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Supersingular points and gonality in Section 3

Check with `lake env lean /path/to/SupersingularGonality.lean` in a built Tau Ceti checkout
at commit `0f7badd622bda95ada899548faae284fd15f0cde` (Lean 4.37.0-rc1).

This file proves the finite orbit counts, the exact-order vector count, the geometric
supersingular Frobenius–diamond agreement on the actual fine moduli scheme, the degree of geometric
Frobenius on the integral affine fine moduli model, and the descent of the gonality bound along a cover.
It proves the supersingular classification, automorphism orders, and corresponding fine moduli
point counts in characteristics two and three, and derives both cases of Corollary 3.3 on
the integral fine model. The general characteristic mass identity,
geometric integrality of modular models, and construction of the agreement points and covers
for general full-level and congruence quotient curves are hypotheses in the
model-dependent results.
-/

section

/-!
# Frobenius agreement and geometric gonality

Formalization of Lemma 3.1 of Filip Najman, *Lower bounds for the gonality and the minimum
density degree of modular curves*, <https://hexagonmath.org/2611.01082v1>.

The proof counts the agreement places using the effective divisor `div(u - v) + (u)∞ + (v)∞`.
Its coefficient also accounts for agreement at infinity.
-/

open TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace GonalityFrobenius

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The two pullbacks have the same image place at `P`. A place is uniquely determined by its
valuation ring, so equality of the inverse images of the valuation ring expresses agreement. -/
def AgreesAt (P : Place k K) (f g : K →ₐ[k] K) : Prop :=
  P.integers.comap f.toRingHom = P.integers.comap g.toRingHom

private theorem valuation_le_one_iff_of_agreesAt {P : Place k K} {f g : K →ₐ[k] K}
    (h : AgreesAt P f g) (x : K) :
    P.valuation (f x) ≤ 1 ↔ P.valuation (g x) ≤ 1 := by
  change x ∈ P.integers.comap f.toRingHom ↔ x ∈ P.integers.comap g.toRingHom
  rw [h]

private theorem valuation_lt_one_iff_of_agreesAt {P : Place k K} {f g : K →ₐ[k] K}
    (h : AgreesAt P f g) (x : K) :
    P.valuation (f x) < 1 ↔ P.valuation (g x) < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hneF : f x ≠ 0 := (map_ne_zero f).mpr hx
  have hneG : g x ≠ 0 := (map_ne_zero g).mpr hx
  have hf : 0 < P.valuation (f x) := bot_lt_iff_ne_bot.mpr ((map_ne_zero P.valuation).mpr hneF)
  have hg : 0 < P.valuation (g x) := bot_lt_iff_ne_bot.mpr ((map_ne_zero P.valuation).mpr hneG)
  have hi := not_congr (valuation_le_one_iff_of_agreesAt h x⁻¹)
  simpa only [map_inv₀, not_le, one_lt_inv₀ hf, one_lt_inv₀ hg] using hi

/-- The degree of a function after pullback by a field embedding is its original degree times the
index of the image of the embedding. -/
private theorem degree_pullback (f : K →ₐ[k] K) (x : K) :
    Module.finrank k⟮f x⟯ K =
      Module.finrank k⟮x⟯ K * Module.finrank f.fieldRange K := by
  have h := IntermediateField.finrank_adjoin_simple_algebraMap
    (F := k) (L := K) (f.equivFieldRange x)
  rw [f.equivFieldRange.finrank_adjoin_apply] at h
  change Module.finrank k⟮(↑(f.equivFieldRange x) : K)⟯ K = _ at h
  exact h

/-- An embedding that sends a transcendental parameter to its fourth power has index four.
For the base change of fourth-power Frobenius, the parameter can be taken over the field of
definition. -/
theorem index_eq_four_of_fourth_power (hK : IsFunctionField k K) (F : K →ₐ[k] K)
    {t : K} (ht : Transcendental k t) (hpow : F t = t ^ 4) :
    Module.finrank F.fieldRange K = 4 := by
  have hle : k⟮t ^ 4⟯ ≤ k⟮t⟯ := IntermediateField.adjoin_simple_le_iff.mpr
    (pow_mem (IntermediateField.mem_adjoin_simple_self k t) 4)
  have hdeg := degree_pullback F t
  rw [hpow, ← IntermediateField.relfinrank_mul_finrank_top hle,
    ht.relfinrank_adjoin_pow_adjoin 4, mul_comm 4] at hdeg
  let := hK.finiteDimensional_adjoin ht
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hdeg.symm

private theorem min_ord_le_ord_sub (P : Place k K) {u v : K} (hne : u - v ≠ 0) :
    min (P.ord u) (P.ord v) ≤ P.ord (u - v) := by
  simpa only [P.ord_neg, ← sub_eq_add_neg] using
    P.min_ord_le_ord_add (f := u) (g := -v) (by simpa only [← sub_eq_add_neg] using hne)

private theorem ord_sub_pos_of_agreesAt {P : Place k K} (hP : P.degree = 1)
    {f g : K →ₐ[k] K} (h : AgreesAt P f g) (x : K)
    (hx : 0 ≤ P.ord (f x)) (hne : f x - g x ≠ 0) :
    0 < P.ord (f x - g x) := by
  obtain ⟨c, hc⟩ := (P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hP)
    (f x) (P.mem_integers_iff_ord_nonneg.mpr hx)
  have he := valuation_lt_one_iff_of_agreesAt h (x - algebraMap k K c)
  simp only [map_sub, f.commutes, g.commutes] at he
  have hd := P.valuation.map_sub_lt hc (he.mp hc)
  rw [sub_sub_sub_cancel_right] at hd
  exact (P.valuation_lt_one_iff_ord_pos hne).mp hd

/-- Function-field form of Najman, Lemma 3.1. For an embedding of index `q > 1` and an
automorphism, the set of rational places where their image places agree has size at
most `(q + 1) * gonality`. Over an algebraically closed field all places are rational. -/
theorem encard_agreement_le_gonality (hK : IsFunctionField k K)
    (f : K →ₐ[k] K) (σ : K ≃ₐ[k] K) (q : ℕ) (hq : 1 < q)
    (hf : Module.finrank f.fieldRange K = q) :
    {P : Place k K | P.degree = 1 ∧ AgreesAt P f σ.toAlgHom}.encard ≤
      ↑((q + 1) * gonality k K) := by
  classical
  obtain ⟨x, hx, hdegree⟩ := exists_finrank_adjoin_eq_gonality hK
  have hu : Transcendental k (f x) := fun h ↦ hx ((isAlgebraic_algHom_iff f f.injective).mp h)
  have hv : Transcendental k (σ x) := fun h ↦ hx ((isAlgebraic_algHom_iff σ.toAlgHom σ.injective).mp h)
  have hdegU := degree_pullback f x
  rw [hf, hdegree] at hdegU
  have hdegV := σ.finrank_adjoin_apply x
  rw [hdegree] at hdegV
  have huv : f x - σ x ≠ 0 := by
    intro h
    have heq := sub_eq_zero.mp h
    rw [heq, hdegV] at hdegU
    have hd := gonality_pos hK
    nlinarith
  let u := Units.mk0 (f x) hu.ne_zero
  let v := Units.mk0 (σ x) hv.ne_zero
  let w := Units.mk0 (f x - σ x) huv
  let D := Divisor.poles hK u + Divisor.poles hK v + Divisor.principal hK w
  have hcoeff (P : Place k K) : D.coeff P =
      max (-P.ord (f x)) 0 + max (-P.ord (σ x)) 0 + P.ord (f x - σ x) := by
    simp only [D, WeilDivisor.coeff_add, Divisor.coeff_poles, Divisor.coeff_principal,
      u, v, w, Units.val_mk0]
  have hD : 0 ≤ D := by
    rw [WeilDivisor.le_iff]
    intro P
    rw [WeilDivisor.coeff_zero, hcoeff]
    have h := min_ord_le_ord_sub P huv
    omega
  have hsupport : {P : Place k K | P.degree = 1 ∧ AgreesAt P f σ.toAlgHom} ⊆
      (D.support : Set (Place k K)) := by
    rintro P ⟨hrat, hagree⟩
    change P ∈ D.support
    apply WeilDivisor.mem_support_iff.mpr
    rw [hcoeff]
    by_cases hreg : 0 ≤ P.ord (f x)
    · have h := ord_sub_pos_of_agreesAt hrat hagree x hreg huv
      change 0 < P.ord (f x - σ x) at h
      omega
    · have hreg' : ¬ 0 ≤ P.ord (σ x) := by
        intro hv
        apply hreg
        exact P.mem_integers_iff_ord_nonneg.mp
          ((valuation_le_one_iff_of_agreesAt hagree x).mpr
            (P.mem_integers_iff_ord_nonneg.mpr hv))
      have h := min_ord_le_ord_sub P huv
      omega
  have hdeg : Divisor.degree D = ((q + 1) * gonality k K : ℕ) := by
    simp only [D, map_add, Divisor.degree_principal, add_zero]
    rw [Divisor.degree_poles hK u hu, Divisor.degree_poles hK v hv]
    change (Module.finrank k⟮f x⟯ K : ℤ) + (Module.finrank k⟮σ x⟯ K : ℤ) = _
    rw [hdegU, hdegV]
    push_cast
    ring
  have hc := Divisor.card_support_le_degree hK hD
  rw [hdeg] at hc
  have hcNat : D.support.card ≤ (q + 1) * gonality k K := by exact_mod_cast hc
  refine (Set.encard_mono hsupport).trans ?_
  simpa only [Set.encard_coe_eq_coe_finsetCard, ENat.natCast_le_natCast] using hcNat

/-- Finite subsets of the agreement set also satisfy the gonality bound. -/
theorem card_agreement_le_gonality (hK : IsFunctionField k K)
    (f : K →ₐ[k] K) (σ : K ≃ₐ[k] K) (q : ℕ) (hq : 1 < q)
    (hf : Module.finrank f.fieldRange K = q)
    (s : Finset (Place k K))
    (hs : ∀ P ∈ s, P.degree = 1 ∧ AgreesAt P f σ.toAlgHom) :
    s.card ≤ (q + 1) * gonality k K := by
  have hsub : (s : Set (Place k K)) ⊆ {P | P.degree = 1 ∧ AgreesAt P f σ.toAlgHom} := hs
  have h := (Set.encard_mono hsub).trans (encard_agreement_le_gonality hK f σ q hq hf)
  simpa only [Set.encard_coe_eq_coe_finsetCard, ENat.natCast_le_natCast] using h

/-- The numerical consequence for characteristic two, where fourth-power Frobenius has degree
four. The required geometric input is a set of at least 57 distinct agreement places. -/
theorem gonality_ge_twelve_of_fourth_power_agreement [IsAlgClosed k]
    (hK : IsFunctionField k K) (f : K →ₐ[k] K) (σ : K ≃ₐ[k] K)
    (hf : Module.finrank f.fieldRange K = 4) (s : Finset (Place k K))
    (hcard : 57 ≤ s.card) (hs : ∀ P ∈ s, AgreesAt P f σ.toAlgHom) :
    12 ≤ gonality k K := by
  have h := card_agreement_le_gonality hK f σ 4 (by decide) hf s
    (fun P hP ↦ ⟨P.degree_eq_one_of_isAlgClosed_of_isFunctionField hK, hs P hP⟩)
  omega

#print axioms encard_agreement_le_gonality
#print axioms gonality_ge_twelve_of_fourth_power_agreement

end GonalityFrobenius

section SchemePlaces

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

/-- A dominant morphism pulls the place at a DVR point back to the place at its image when the
image also has a DVR stalk. -/
theorem place_comap_eq_of_dominant {k : Type u} [Field k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    (f : X ⟶ Y) [IsDominant f] (x : X) (y : Y) (hxy : f x = y)
    [IsDiscreteValuationRing (X.presheaf.stalk x)]
    [IsDiscreteValuationRing (Y.presheaf.stalk y)] :
    (X.toPlace (k := k) x).integers.comap f.functionFieldMap.hom =
      (Y.toPlace (k := k) y).integers := by
  subst y
  ext z
  change f.functionFieldMap.hom z ∈ (X.toPlace (k := k) x).integers ↔
    z ∈ (Y.toPlace (k := k) (f x)).integers
  constructor
  · intro hz
    by_contra hout
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hout (zero_mem _)
    have hinv := ((Y.toPlace (k := k) (f x)).integers.mem_or_inv_mem z).resolve_left hout
    obtain ⟨a, ha⟩ := (Y.mem_toPlace_integers_iff_exists_stalk (k := k) (f x) _).mp hinv
    obtain ⟨b, hb⟩ := (X.mem_toPlace_integers_iff_exists_stalk (k := k) x _).mp hz
    have hprod : f.stalkMap x a * b = 1 := by
      apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
      rw [map_mul, map_one, ← f.functionFieldMap_algebraMap_stalk x a, ha, hb,
        ← map_mul, inv_mul_cancel₀ hz0, map_one]
    have haUnit : IsUnit a :=
      isUnit_of_map_unit (f.stalkMap x).hom a (isUnit_iff_exists_inv.mpr ⟨b, hprod⟩)
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp haUnit
    have hc' : z⁻¹ * algebraMap (Y.presheaf.stalk (f x)) Y.functionField c = 1 := by
      rw [← ha, ← map_mul, hc, map_one]
    apply hout
    refine (Y.mem_toPlace_integers_iff_exists_stalk (k := k) (f x) _).mpr ⟨c, ?_⟩
    calc
      _ = z * (z⁻¹ * algebraMap (Y.presheaf.stalk (f x)) Y.functionField c) := by
        rw [← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
      _ = z := by rw [hc', mul_one]
  · intro hz
    obtain ⟨a, rfl⟩ := (Y.mem_toPlace_integers_iff_exists_stalk (k := k) (f x) _).mp hz
    exact f.functionFieldMap_algebraMap_mem_toPlace_integers x a

end SchemePlaces

end

section

section

/-!
# The supersingular orbit counts in Lemmas 3.2, 3.4 and 7.2

This file proves the orbit-counting part of the lemmas in Filip Najman's
*Lower bounds for the gonality and the minimum density degree of modular curves*.
The counting theorems use the Eichler mass identity as a hypothesis. The file verifies the
automorphism actions on actual `Γ₁(N)` and `Γ(N)` structures and identifies the orbits over a
fixed elliptic curve with the corresponding points of a fine moduli scheme. Over a separably
closed field it identifies the number of `Γ₁(N)` structures with the number of vectors of
exact order `N` in `(ℤ/Nℤ)²`.

Check with `lake env lean /path/to/SupersingularOrbitCount.lean` in Tau Ceti at
`0f7badd622bda95ada899548faae284fd15f0cde` (Lean 4.37.0-rc1).
-/

open scoped BigOperators
open MulAction

namespace NajmanSupersingular

variable (G X : Type*) [Group G] [MulAction G X] [Finite G] [Finite X]

/-- The quotient of the level structures on a fixed elliptic curve by its automorphisms. -/
abbrev Orbits := Quotient (orbitRel G X)

omit [Finite G] [Finite X] in
private theorem card_fixedBy_of_fixes_all (g : G) (h : ∀ x : X, g • x = x) :
    Nat.card (fixedBy X g) = Nat.card X := by
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun x ↦ h x)

omit [Finite G] [Finite X] in
private theorem card_fixedBy_of_no_fixed (g : G) (h : ∀ x : X, g • x ≠ x) :
    Nat.card (fixedBy X g) = 0 := by
  let : IsEmpty (fixedBy X g) := ⟨fun x ↦ h x x.property⟩
  exact Nat.card_of_isEmpty

/-- For a free action each orbit has the order of the group. -/
theorem card_mul_card_orbits_of_free (h : ∀ (g : G) (x : X), g • x = x → g = 1) :
    Nat.card (Orbits G X) * Nat.card G = Nat.card X := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite X
  let := Fintype.ofFinite (Orbits G X)
  let (g : G) : Fintype (fixedBy X g) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card (α := Orbits G X), Nat.card_eq_fintype_card (α := G),
    ← sum_card_fixedBy_eq_card_orbits_mul_card_group]
  calc
    ∑ g : G, Fintype.card (fixedBy X g) = Fintype.card (fixedBy X (1 : G)) := by
      apply Finset.sum_eq_single (1 : G)
      · intro g _ hg
        rw [← Nat.card_eq_fintype_card]
        exact card_fixedBy_of_no_fixed G X g fun x hx ↦ hg (h g x hx)
      · simp
    _ = Nat.card X := by
      rw [← Nat.card_eq_fintype_card]
      exact card_fixedBy_of_fixes_all G X 1 (one_smul G)

/-- If a nontrivial automorphism acts trivially on the level structures, the number of orbits
is at least the number of level structures divided by half the group order. -/
theorem two_mul_card_le_card_mul_card_orbits_of_trivial
    (g : G) (hg : g ≠ 1) (h : ∀ x : X, g • x = x) :
    2 * Nat.card X ≤ Nat.card (Orbits G X) * Nat.card G := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite X
  let := Fintype.ofFinite (Orbits G X)
  let (g : G) : Fintype (fixedBy X g) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card (α := Orbits G X), Nat.card_eq_fintype_card (α := G),
    ← sum_card_fixedBy_eq_card_orbits_mul_card_group]
  calc
    2 * Nat.card X = ∑ a ∈ ({g, 1} : Finset G), Fintype.card (fixedBy X a) := by
      rw [Finset.sum_insert (by simpa using hg), Finset.sum_singleton]
      simp only [← Nat.card_eq_fintype_card (α := fixedBy X g),
        ← Nat.card_eq_fintype_card (α := fixedBy X (1 : G))]
      rw [card_fixedBy_of_fixes_all G X g h, card_fixedBy_of_fixes_all G X 1 (one_smul G), two_mul]
    _ ≤ ∑ a : G, Fintype.card (fixedBy X a) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)

section Family

variable {I : Type*} [Fintype I] (A L : I → Type*) [∀ i, Group (A i)]
  [∀ i, MulAction (A i) (L i)] [∀ i, Finite (A i)] [∀ i, Finite (L i)]

/-- The geometric supersingular points, partitioned by the isomorphism class of the underlying
elliptic curve. -/
abbrev SupersingularOrbits := Σ i : I, Orbits (A i) (L i)

/-- The mass of the underlying elliptic-curve classes, weighted by inverse automorphism orders. -/
noncomputable def automorphismMass : ℚ := ∑ i : I, 1 / (Nat.card (A i) : ℚ)

omit [∀ i, Finite (A i)] in
private theorem card_sigma_orbits :
    Nat.card (SupersingularOrbits A L) = ∑ i : I, Nat.card (Orbits (A i) (L i)) := by
  classical
  let (i : I) : Fintype (Orbits (A i) (L i)) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]

omit [∀ i, Finite (A i)] in
private theorem rat_card_sigma_orbits :
    (Nat.card (SupersingularOrbits A L) : ℚ) = ∑ i : I, (Nat.card (Orbits (A i) (L i)) : ℚ) := by
  rw [card_sigma_orbits]
  exact Nat.cast_sum _ _

/-- **Lemmas 3.2 and 7.2, counting step.** A free action on each of the `2 * D` level structures
and the mass identity yield exactly `(p - 1) * D / 12` geometric points. -/
theorem card_of_free_of_mass (p D : ℕ) (hmass : automorphismMass A = ((p : ℚ) - 1) / 24)
    (hcard : ∀ i, Nat.card (L i) = 2 * D)
    (hfree : ∀ i (g : A i) (x : L i), g • x = x → g = 1) :
    (Nat.card (SupersingularOrbits A L) : ℚ) = ((p : ℚ) - 1) * D / 12 := by
  rw [rat_card_sigma_orbits]
  calc
    (∑ i : I, (Nat.card (Orbits (A i) (L i)) : ℚ)) =
        ∑ i : I, (2 * D) * (1 / (Nat.card (A i) : ℚ)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hn : (Nat.card (A i) : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := A i)).ne'
      have h := card_mul_card_orbits_of_free (A i) (L i) (hfree i)
      rw [hcard i] at h
      field_simp
      exact_mod_cast h
    _ = ((p : ℚ) - 1) * D / 12 := by
      rw [← Finset.mul_sum, ← automorphismMass, hmass]
      ring

/-- **Lemma 3.4, counting step.** The action of `-1` is trivial on the level-structure quotient
because the level subgroup contains the scalar `-I`. The contribution of that automorphism
and the identity gives the lower bound. -/
theorem card_le_of_trivial_of_mass (p D : ℕ) (hmass : automorphismMass A = ((p : ℚ) - 1) / 24)
    (hcard : ∀ i, Nat.card (L i) = D)
    (g : ∀ i, A i) (hne : ∀ i, g i ≠ 1) (htrivial : ∀ i (x : L i), g i • x = x) :
    ((p : ℚ) - 1) * D / 12 ≤ (Nat.card (SupersingularOrbits A L) : ℚ) := by
  rw [rat_card_sigma_orbits]
  calc
    ((p : ℚ) - 1) * D / 12 = ∑ i : I, (2 * D) * (1 / (Nat.card (A i) : ℚ)) := by
      rw [← Finset.mul_sum, ← automorphismMass, hmass]
      ring
    _ ≤ ∑ i : I, (Nat.card (Orbits (A i) (L i)) : ℚ) := by
      apply Finset.sum_le_sum
      intro i _
      have h := two_mul_card_le_card_mul_card_orbits_of_trivial (A i) (L i)
        (g i) (hne i) (htrivial i)
      rw [hcard i] at h
      have hpos : 0 < (Nat.card (A i) : ℚ) := by exact_mod_cast Nat.card_pos
      rw [← mul_div_assoc, mul_one, div_le_iff₀ hpos]
      exact_mod_cast h

#print axioms card_of_free_of_mass
#print axioms card_le_of_trivial_of_mass

end Family
end NajmanSupersingular

end

section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace NajmanSupersingular

universe u
variable {B : Scheme.{u}}

/-- The automorphisms of an elliptic curve which act as the identity on its base. -/
abbrev VerticalAut (X : EllObj B) :=
  (((EllObj.forget B ⋙ Over.forget B).mapAut X : Aut X →* Aut X.base).ker)

variable (P : ModuliProblem B) (X : EllObj B)

/-- The automorphism action on level structures uses pullback along the inverse,
so it is a left action. -/
instance : MulAction (VerticalAut X) (P.obj (op X)) where
  smul g x := P.map g.val.asIso.inv.op x
  one_smul x := by
    change P.map (𝟙 X).op x = x
    simp
  mul_smul g h x := by
    change P.map (g.val.asIso.inv ≫ h.val.asIso.inv).op x =
      P.map g.val.asIso.inv.op (P.map h.val.asIso.inv.op x)
    simp

/-- A rigid moduli problem supplies a free action on the actual type of level structures. -/
theorem eq_one_of_smul_eq_self_of_isRigid (h : P.IsRigid)
    (g : VerticalAut X) (x : P.obj (op X)) (hx : g • x = x) : g = 1 := by
  have hg := (g⁻¹ : VerticalAut X).property
  have hb : g.val.asIso.inv.base = 𝟙 X.base :=
    congrArg (fun a : Aut X.base ↦ a.asIso.hom) hg
  have hid : g.val.asIso.inv = 𝟙 X := h _ hb _ hx
  apply inv_eq_one.mp
  apply Subtype.ext
  apply Aut.ext
  apply Iso.ext
  exact hid

variable (N : ℕ) [NeZero N]

/-- The free action on actual `Γ₁(N)` structures used in Lemma 3.2. -/
theorem eq_one_of_smul_eq_self_gammaOne (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (hlevel : 4 ≤ N) (g : VerticalAut X) (x : (ModuliProblem.gammaOne B N).obj (op X))
    (hx : g • x = x) : g = 1 :=
  eq_one_of_smul_eq_self_of_isRigid _ X (ModuliProblem.isRigid_gammaOne B N hN hlevel) g x hx

/-- The free action on full Drinfeld bases. It remains free after restricting to any
automorphism-invariant subset, including bases with prescribed Weil pairing. -/
theorem eq_one_of_smul_eq_self_gamma (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (hlevel : 3 ≤ N) (g : VerticalAut X) (x : (ModuliProblem.gamma B N).obj (op X))
    (hx : g • x = x) : g = 1 :=
  eq_one_of_smul_eq_self_of_isRigid _ X (ModuliProblem.isRigid_gamma B N hN hlevel) g x hx

#print axioms eq_one_of_smul_eq_self_gammaOne
#print axioms eq_one_of_smul_eq_self_gamma

end NajmanSupersingular

open MulAction

namespace NajmanSupersingular

universe u
variable {B : Scheme.{u}} {P : ModuliProblem B} {Y : EllObj B}
variable (X : EllObj B) (rep : P.RepresentableBy Y)

private theorem same_base_iff_in_orbit (x y : P.obj (op X)) :
    (rep.homEquiv.symm x).base = (rep.homEquiv.symm y).base ↔
    (orbitRel (VerticalAut X) (P.obj (op X))) x y := by
  rw [orbitRel_apply, mem_orbit_iff]
  constructor
  · intro h
    let f : X ⟶ Y := rep.homEquiv.symm x
    let g : X ⟶ Y := rep.homEquiv.symm y
    let e : X ⟶ X := EllObj.Hom.lift g f (𝟙 X.base) (by simpa using h.symm)
    have heb : e.base = 𝟙 X.base := rfl
    have he : IsIso e := (EllObj.isIso_iff_isIso_base _ e).mpr (heb ▸ inferInstanceAs (IsIso (𝟙 X.base)))
    let a : VerticalAut X := ⟨.of (asIso e), by
      apply Aut.ext
      apply Iso.ext
      exact heb⟩
    refine ⟨a⁻¹, ?_⟩
    change P.map e.op y = x
    rw [← rep.homEquiv.apply_symm_apply y, ← rep.homEquiv_comp, EllObj.Hom.lift_comp]
    exact rep.homEquiv.apply_symm_apply x
  · rintro ⟨a, rfl⟩
    change (rep.homEquiv.symm (P.map a.val.asIso.inv.op y)).base = _
    rw [← rep.comp_homEquiv_symm]
    have hb : a.val.asIso.inv.base = 𝟙 X.base :=
      congrArg (fun a : Aut X.base ↦ a.asIso.hom) (a⁻¹ : VerticalAut X).property
    change a.val.asIso.inv.base ≫ (rep.homEquiv.symm y).base = _
    rw [hb, Category.id_comp]

/-- The points of a fine moduli scheme coming from a fixed elliptic curve are precisely
the orbits of its level structures under automorphisms over the base. -/
noncomputable def orbitsEquivClassifiedPoints :
    Quotient (orbitRel (VerticalAut X) (P.obj (op X))) ≃
      Set.range (fun x : P.obj (op X) ↦ (rep.homEquiv.symm x).base) :=
  Equiv.ofBijective
    (Quotient.lift (fun x ↦ ⟨(rep.homEquiv.symm x).base, ⟨x, rfl⟩⟩)
      fun x y h ↦ Subtype.ext ((same_base_iff_in_orbit X rep x y).mpr h))
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y h ↦
      Quotient.sound ((same_base_iff_in_orbit X rep x y).mp (congrArg Subtype.val h)),
    fun ⟨_, x, rfl⟩ ↦ ⟨Quotient.mk _ x, rfl⟩⟩

#print axioms orbitsEquivClassifiedPoints

end NajmanSupersingular

open WeierstrassCurve MonObj

namespace NajmanSupersingular

universe u
variable {K : Type u} [Field K]
variable (W : WeierstrassCurve K) [W.IsElliptic]

/-- The Weierstrass model as an elliptic curve over its field. -/
noncomputable def weierstrassEllObj : EllObj (Spec (.of K)) :=
  ⟨Spec (.of K), 𝟙 _, W.toEllipticCurveGeom⟩

variable (N : ℕ) [NeZero N]

/-- The type of `Γ₁(N)` structures on a fixed elliptic curve over a field is the set of
points of exact order `N`. -/
noncomputable def gammaOneEquivExactOrder [DecidableEq K] (hN : (N : K) ≠ 0) :
    (ModuliProblem.gammaOne (Spec (.of K)) N).obj (op (weierstrassEllObj W)) ≃
      {P : W.toAffine.Point // addOrderOf P = N} :=
  (ModuliProblem.gammaOneEquiv (weierstrassEllObj W)).trans
    ((W.toEllipticCurveGeomPointsMulEquiv.toEquiv.trans Multiplicative.toAdd).subtypeEquiv fun P ↦ by
      change W.toEllipticCurveGeom.IsOfExactOrder P N ↔
        addOrderOf (W.toEllipticCurveGeomPointsMulEquiv P).toAdd = N
      rw [EllipticCurveGeom.isOfExactOrder_iff_isOfNaiveExactOrder
        (fun x ↦ (Spec.natCast_residueField_ne_zero_iff x).mpr hN),
        EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq]
      rw [← W.toEllipticCurveGeomPointsMulEquiv.orderOf_eq P]
      rfl)

omit [NeZero N] in
/-- The exact-order points on the elliptic curve and on `(ℤ/Nℤ)²` are equinumerous when the
field is separably closed and `N` is invertible. -/
theorem card_gammaOne_of_isSepClosed [IsSepClosed K] (hN : (N : K) ≠ 0) :
    Nat.card ((ModuliProblem.gammaOne (Spec (.of K)) N).obj (op (weierstrassEllObj W))) =
      Nat.card {P : ZMod N × ZMod N // addOrderOf P = N} := by
  classical
  rw [Nat.card_congr (gammaOneEquivExactOrder W N hN)]
  obtain ⟨e⟩ := W.torsion_addEquiv_prod N hN
  let e₁ : {P : W.toAffine.Point // addOrderOf P = N} ≃
      {P : AddSubgroup.torsionBy W.toAffine.Point (N : ℤ) // addOrderOf P = N} :=
    { toFun := fun P ↦
        ⟨⟨P.val, by
            have h := addOrderOf_nsmul_eq_zero P.val
            rw [P.property] at h
            exact_mod_cast h⟩,
          (AddSubgroup.addOrderOf_mk P.val _).trans P.property⟩
      invFun := fun P ↦
        ⟨P.val.val, (AddSubgroup.addOrderOf_coe P.val).trans P.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Nat.card_congr (e₁.trans (e.toEquiv.subtypeEquiv fun P ↦ by
    change addOrderOf P = N ↔ addOrderOf (e P) = N
    rw [e.addOrderOf_eq]))

#print axioms card_gammaOne_of_isSepClosed

end NajmanSupersingular

end

end

section

/-!
# Exact-order vectors for the modular index in Section 3

The points of exact order `N` in the prime-to-characteristic torsion are counted by the
second Jordan totient. Its Euler product yields the formula for twice the degree of the
forgetful map from `X₁(N)` used in Section 3.
-/

open scoped BigOperators
open TauCeti

namespace NajmanSupersingular

private abbrev V (n : ℕ) := ZMod n × ZMod n

private abbrev Exact (n d : ℕ) := {x : V n // addOrderOf x = d}

private noncomputable def exactOrderEquivOfDvd {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    Exact d d ≃ Exact n d := by
  apply Classical.choice
  obtain ⟨m, rfl⟩ := hd
  refine ⟨?_⟩
  have hd : NeZero d := ⟨fun h ↦ hn (by simp [h])⟩
  have hm : NeZero m := ⟨fun h ↦ hn (by simp [h])⟩
  let e := zmodTorsionByEquiv d m
  let f : V d →+ V (d * m) :=
    { toFun := fun x ↦ ((e x.1).val, (e x.2).val)
      map_zero' := by simp
      map_add' x y := by simp }
  have hf : Function.Injective f := fun x y h ↦
    Prod.ext (e.injective (Subtype.ext (congrArg Prod.fst h)))
      (e.injective (Subtype.ext (congrArg Prod.snd h)))
  refine Equiv.ofBijective (fun x ↦ ⟨f x.val, (addOrderOf_injective f hf x.val).trans x.property⟩)
    ⟨fun x y h ↦ Subtype.ext (hf (congrArg Subtype.val h)), ?_⟩
  intro y
  have hy := addOrderOf_nsmul_eq_zero y.val
  rw [y.property] at hy
  have h₁ : d • y.val.1 = 0 := congrArg Prod.fst hy
  have h₂ : d • y.val.2 = 0 := congrArg Prod.snd hy
  let x : V d :=
    (e.symm ⟨y.val.1, AddSubgroup.torsionBy.nsmul_iff.mpr h₁⟩,
      e.symm ⟨y.val.2, AddSubgroup.torsionBy.nsmul_iff.mpr h₂⟩)
  have hxy : f x = y.val := by simp [f, x]
  refine ⟨⟨x, ?_⟩, Subtype.ext hxy⟩
  rw [← addOrderOf_injective f hf x, hxy, y.property]

private theorem addOrderOf_dvd_level {n : ℕ} (x : V n) : addOrderOf x ∣ n := by
  apply addOrderOf_dvd_of_nsmul_eq_zero
  ext <;> simp [nsmul_eq_mul]

private noncomputable def exactOrderSigmaEquiv {n : ℕ} (hn : n ≠ 0) :
    (Σ d : n.divisors, Exact n d) ≃ V n where
  toFun z := z.2.val
  invFun x :=
    ⟨⟨addOrderOf x, Nat.mem_divisors.mpr ⟨addOrderOf_dvd_level x, hn⟩⟩, ⟨x, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨d, hd⟩, ⟨x, hx⟩⟩
    change addOrderOf x = d at hx
    subst d
    rfl
  right_inv _ := rfl

private theorem sum_card_exactOrder {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, Nat.card (Exact d d)) = n ^ 2 := by
  classical
  let : NeZero n := ⟨hn⟩
  let (d : n.divisors) : Fintype (Exact n d) := Fintype.ofFinite _
  calc
    (∑ d ∈ n.divisors, Nat.card (Exact d d)) =
        ∑ d : n.divisors, Nat.card (Exact n d) := by
      rw [← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun d _ ↦ Nat.card_congr
        (exactOrderEquivOfDvd hn (Nat.mem_divisors.mp d.property).1)
    _ = Nat.card (Σ d : n.divisors, Exact n d) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ = Nat.card (V n) := Nat.card_congr (exactOrderSigmaEquiv hn)
    _ = n ^ 2 := by rw [Nat.card_prod, Nat.card_zmod, pow_two]

/-- The number of vectors of exact order `N` in `(ℤ/Nℤ)²` is the second Jordan totient. -/
theorem card_exactOrder_eq_jordanTotient {n : ℕ} (hn : n ≠ 0) :
    (Nat.card {x : ZMod n × ZMod n // addOrderOf x = n} : ℤ) =
      ArithmeticFunction.jordanTotient 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hvec : (∑ d ∈ n.divisors, (Nat.card (Exact d d) : ℤ)) = (n : ℤ) ^ 2 := by
      exact_mod_cast sum_card_exactOrder hn
    have htot := ArithmeticFunction.sum_divisors_jordanTotient 2 hn
    rw [← Nat.insert_self_properDivisors hn, Finset.sum_insert Nat.self_notMem_properDivisors] at hvec htot
    have hsum : (∑ d ∈ n.properDivisors, (Nat.card (Exact d d) : ℤ)) =
        ∑ d ∈ n.properDivisors, ArithmeticFunction.jordanTotient 2 d := by
      refine Finset.sum_congr rfl fun d hd ↦ ih d (Nat.mem_properDivisors.mp hd).2 ?_
      intro h
      have hdvd := (Nat.mem_properDivisors.mp hd).1
      rw [h, zero_dvd_iff] at hdvd
      exact hn hdvd
    rw [hsum] at hvec
    exact add_right_cancel (hvec.trans htot.symm)

/-- The exact-order vector count written as the rational Euler product in the paper. -/
theorem card_exactOrder_eq_eulerProduct {n : ℕ} (hn : n ≠ 0) :
    (Nat.card {x : ZMod n × ZMod n // addOrderOf x = n} : ℚ) =
      (n : ℚ) ^ 2 * ∏ p ∈ n.primeFactors, (1 - ((p : ℚ) ^ 2)⁻¹) := by
  have h := congrArg (Int.cast : ℤ → ℚ) (card_exactOrder_eq_jordanTotient hn)
  simpa only [Int.cast_natCast, ArithmeticFunction.jordanTotient_eq_prod 2 hn] using h

#print axioms card_exactOrder_eq_jordanTotient
#print axioms card_exactOrder_eq_eulerProduct

end NajmanSupersingular

end

section

/-!
# The geometric supersingular Frobenius relation in Lemmas 3.2 and 3.4

On a supersingular elliptic curve, multiplication by the characteristic has inseparable
degree `p²`. Factorization through the second relative Frobenius gives a degree-one
isogeny from the Frobenius twist to the original curve. On geometric points this
identification turns the second Frobenius into multiplication by `p`.
-/

open WeierstrassCurve.Affine
open TauCeti TauCeti.Isogeny

namespace NajmanSupersingular

variable {K : Type*} [Field K] (p : ℕ) [ExpChar K p]
  (W : WeierstrassCurve K) [W.IsElliptic]

private theorem characteristicCastNeZero (K : Type*) [Field K] (p : ℕ) [ExpChar K p] :
    (p : ℤ) ≠ 0 := by
  exact_mod_cast expChar_ne_zero K p

/-- Multiplication by `p` on a supersingular curve is the second relative Frobenius
followed by a degree-one isogeny. -/
theorem exists_degreeOne_comp_secondFrobenius (hW : W.IsSupersingular p) :
    ∃ a : Isogeny (W.toAffine.map (iterateFrobenius K p 2)) W.toAffine,
      a.degree = 1 ∧ a.comp (iterateRelativeFrobeniusIsogeny p W.toAffine 2) =
        mulByIntIsogenyOfNeZero W.toAffine (characteristicCastNeZero (K := K) p) := by
  let φ := mulByIntIsogenyOfNeZero W.toAffine (characteristicCastNeZero (K := K) p)
  have hs : φ.separableDegree = 1 :=
    (W.isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_eq_one p).mp hW
  have hi : φ.inseparableDegree = p ^ 2 := by
    have h := φ.separableDegree_mul_inseparableDegree
    rw [hs, one_mul] at h
    simpa only [φ, degree_mulByIntIsogenyOfNeZero, Int.natAbs_natCast] using h
  obtain ⟨a, ha, -⟩ := existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq p φ hi
  have := isSeparable_of_comp_iterateRelativeFrobeniusIsogeny_eq hi ha
  exact ⟨a, (degree_eq_separableDegree_of_comp_iterateRelativeFrobeniusIsogeny_eq ha).trans hs, ha⟩

/-- When the curve is supersingular, its second Frobenius twist is isomorphic to the
original curve by a Weierstrass change of variables. This identification sends each
point with Frobenius-transformed coordinates to its `p`-multiple. -/
theorem exists_variableChange_secondFrobenius_pointwise [DecidableEq K]
    (hW : W.IsSupersingular p) :
    ∃ (C : WeierstrassCurve.VariableChange K)
      (hC : C • W.toAffine.map (iterateFrobenius K p 2) = W.toAffine),
      ∀ P : W.toAffine.Point,
        (Hom.ofIsogeny (variableChangeIsogeny C hC)).pointMap
            (Point.mapAlong (iterateFrobenius K p 2) (iterateFrobenius K p 2).injective P) =
          p • P := by
  obtain ⟨a, hdeg, ha⟩ := exists_degreeOne_comp_secondFrobenius p W hW
  obtain ⟨C, hC, rfl⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one a hdeg
  refine ⟨C, hC, fun P ↦ ?_⟩
  rw [← pointMap_iterateRelativeFrobeniusIsogeny, ← Hom.comp_pointMap,
    Hom.ofIsogeny_comp_ofIsogeny, ha]
  rw [ofIsogeny_mulByIntIsogeny, Hom.zsmul_pointMap, Hom.id_pointMap, natCast_zsmul]

#print axioms exists_degreeOne_comp_secondFrobenius
#print axioms exists_variableChange_secondFrobenius_pointwise

end NajmanSupersingular

end

section

open WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauCeti.Isogeny

namespace NajmanSupersingular

variable {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K)

/-- The point action of a degree-one variable-change isogeny is the usual coordinate change. -/
theorem pointMap_variableChange (P : W.toAffine.Point) :
    (Isogeny.Hom.ofIsogeny (variableChangeIsogeny C (rfl : C • W.toAffine = C • W.toAffine))).pointMap P =
      (Point.addEquivVariableChange W C).symm P := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Point.zero_def]
  rw [Point.coe_addEquivVariableChange_symm, Point.equivVariableChange_symm_some,
    Isogeny.Hom.pointMap_eq_iff, Isogeny.Hom.tautologicalPoint_ofIsogeny,
    variableChangeIsogeny_pullback, tautologicalPoint_variableChangePullback, genericPoint_eq_some,
    pointEquivVariableChange_symm_some, Point.equivBaseChangeSelf_some,
    some_sub_baseChange_mem_polePoints_iff, coe_pointEquivDegreeOnePlace_some]
  let v := (Place.ofPrime K W.toAffine.FunctionField (CoordinateRing.pointPlace h.1)).valuation
  let ι : K →+* W.toAffine.FunctionField := algebraMap K _
  let D := C⁻¹
  have hD : (C.baseChange W.toAffine.FunctionField)⁻¹ = D.baseChange W.toAffine.FunctionField :=
    (map_inv (VariableChange.mapHom ι) C).symm
  rw [hD]
  simp only [VariableChange.baseChange, VariableChange.map_u, VariableChange.map_r,
    VariableChange.map_s, VariableChange.map_t, Units.coe_map, MonoidHom.coe_ofClass,
    map_add, map_mul, map_pow]
  have hx : v (W.toAffine.genericX - ι x) < 1 :=
    valuation_pointPlace_genericX_sub_lt_one W.toAffine h.1
  have hy : v (W.toAffine.genericY - ι y) < 1 :=
    valuation_pointPlace_genericY_sub_lt_one W.toAffine h.1
  have hv (c : K) (a : W.toAffine.FunctionField) (ha : v a < 1) : v (ι c * a) < 1 := by
    rw [map_mul]
    have hc : v (ι c) ≤ 1 := Valuation.IsTrivialOn.valuation_algebraMap_le_one v c
    exact (mul_le_mul' hc (le_refl _)).trans_lt (by simpa only [one_mul] using ha)
  constructor
  · change v _ < 1
    calc
      _ = v (ι ((D.u : K) ^ 2) * (W.toAffine.genericX - ι x)) := by
        congr 1
        simp only [ι, D, map_pow]
        ring
      _ < 1 := hv _ _ hx
  · change v _ < 1
    calc
      _ = v (ι ((D.u : K) ^ 3) * (W.toAffine.genericY - ι y) +
          ι ((D.u : K) ^ 2 * D.s) * (W.toAffine.genericX - ι x)) := by
        congr 1
        simp only [ι, D, map_mul, map_pow]
        ring
      _ < 1 := v.map_add_lt (hv _ _ hy) (hv _ _ hx)

#print axioms pointMap_variableChange

end NajmanSupersingular

end

section

open WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauCeti.Isogeny

namespace NajmanSupersingular

variable {K L : Type*} [Field K] [Field L]

private theorem map_tateNormalFormCoeffs (W : WeierstrassCurve K) (P : W.toAffine.Point)
    (φ : K →+* L) :
    (PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W.map φ, Point.mapAlong φ φ.injective P⟩) =
      Prod.map φ φ (PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W, P⟩) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Point.zero_def]
  · simp [PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some, Polynomial.eval_map_apply,
      Polynomial.map_mapRingHom_evalEval, map_ofNat]

private theorem smul_mk_eq_of_pointMap [DecidableEq K]
    {V W : WeierstrassCurve K} [V.IsElliptic] [W.IsElliptic]
    (C : VariableChange K) (hC : C • V = W)
    (P : V.toAffine.Point) (Q : W.toAffine.Point)
    (h : (Isogeny.Hom.ofIsogeny (variableChangeIsogeny C (show C • V.toAffine = W.toAffine from hC))).pointMap P = Q) :
    C • (⟨V, P⟩ : PointedWeierstrassCurve K) = ⟨W, Q⟩ := by
  subst W
  rw [pointMap_variableChange, Point.coe_addEquivVariableChange_symm] at h
  rw [PointedWeierstrassCurve.smul_mk, h]

/-- At a supersingular marked elliptic curve, taking the `p²`-power of each Tate coordinate
is the same as multiplying the marked point by `p` and renormalizing. -/
theorem tateNormalFormCoeffs_secondFrobenius_eq_diamond [DecidableEq K]
    (p : ℕ) [ExpChar K p] (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : W.IsSupersingular p) (P : W.toAffine.Point) :
    PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W, p • P⟩ =
      Prod.map (fun x ↦ x ^ p ^ 2) (fun x ↦ x ^ p ^ 2)
        (PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W, P⟩) := by
  let φ := iterateFrobenius K p 2
  let V := W.map φ
  have : V.IsElliptic := inferInstanceAs ((W.map φ).IsElliptic)
  obtain ⟨C, hC, h⟩ := exists_variableChange_secondFrobenius_pointwise p W hW
  let Q := Point.mapAlong φ φ.injective P
  have h' : C • (⟨V, Q⟩ : PointedWeierstrassCurve K) = ⟨W, p • P⟩ :=
    smul_mk_eq_of_pointMap C (show C • V = W from hC) Q (p • P) (h P)
  rw [← h', PointedWeierstrassCurve.tateNormalFormCoeffs_smul]
  exact map_tateNormalFormCoeffs W P φ

#print axioms tateNormalFormCoeffs_secondFrobenius_eq_diamond

end NajmanSupersingular

end

section

/-!
# Diamond automorphisms on the open fine level-`Γ₁` moduli scheme
-/

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj EllipticCurveGeom

namespace NajmanSupersingular

noncomputable section

universe u

private theorem naiveExactOrder_pow_coprime {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {Z : Over S} {x : Z ⟶ Over.mk E.structureMap} {N m : ℕ} [NeZero N]
    (hx : E.IsOfNaiveExactOrder x N) (hm : N.Coprime m) :
    E.IsOfNaiveExactOrder (x ^ m) N := by
  rw [isOfNaiveExactOrder_iff_forall_lt] at hx ⊢
  obtain ⟨hx, hlt⟩ := hx
  refine ⟨by rw [← pow_mul, Nat.mul_comm, pow_mul, hx, one_pow], ?_⟩
  intro j hj hjn
  have hmod : (m * j) % N ≠ 0 := by
    intro h
    have hd : N ∣ m * j := Nat.dvd_of_mod_eq_zero h
    exact (not_le_of_gt hjn) (Nat.le_of_dvd hj (hm.dvd_of_dvd_mul_left hd))
  rw [← pow_mul, pow_eq_pow_of_modEq (Nat.mod_modEq _ _).symm hx]
  exact hlt _ (Nat.pos_of_ne_zero hmod) (Nat.mod_lt _ (NeZero.pos N))

variable (B : Scheme.{u}) {N : ℕ} [NeZero N]

/-- Pullback of the universal marked point from `Y₁(N)`. -/
abbrev pullbackMarked {A : EllObj B} (f : A ⟶ EllObj.yOne B N) :=
  pointsPullback f.isPullback f.zero_total (EllObj.yOnePoint (B := B) (N := N))

private theorem pullbackMarked_eq {A : EllObj B} (f : A ⟶ EllObj.yOne B N) :
    pullbackMarked B f = pointsPullback (f ≫ EllObj.yOneι B N).isPullback
      (f ≫ EllObj.yOneι B N).zero_total (EllObj.universalTatePoint B) :=
  (pointsPullback_comp _ _ _ _ _).symm

private theorem pullbackMarked_comp {A A' : EllObj B} (f : A ⟶ A') (g : A' ⟶ EllObj.yOne B N) :
    pullbackMarked B (f ≫ g) = pointsPullback f.isPullback f.zero_total (pullbackMarked B g) :=
  pointsPullback_comp _ _ _ _ _

private theorem hom_ext_marked (hN : 4 ≤ N) {A : EllObj B} {f g : A ⟶ EllObj.yOne B N}
    (h : pullbackMarked B f = pullbackMarked B g) : f = g := by
  have hP : A.curve.IsOfNaiveExactOrder (pullbackMarked B f) N :=
    EllObj.isOfNaiveExactOrder_yOnePoint.pointsPullback f.isPullback f.zero_total
  obtain ⟨l, _, huniq⟩ := EllObj.existsUnique_hom_yOne hN hP
  exact (huniq f (pullbackMarked_eq B f).symm).trans
    (huniq g ((pullbackMarked_eq B g).symm.trans h.symm)).symm

/-- The morphism of universal families induced by multiplication by a prime-to-level scalar. -/
def diamondFamily (hN : 4 ≤ N) (m : ℕ) (hm : m.Coprime N) :
    EllObj.yOne B N ⟶ EllObj.yOne B N :=
  (EllObj.existsUnique_hom_yOne hN
    (naiveExactOrder_pow_coprime EllObj.isOfNaiveExactOrder_yOnePoint hm.symm)).choose

theorem pullbackMarked_diamondFamily (hN : 4 ≤ N) (m : ℕ) (hm : m.Coprime N) :
    pullbackMarked B (diamondFamily B hN m hm) = (EllObj.yOnePoint (B := B) (N := N)) ^ m := by
  rw [pullbackMarked_eq]
  exact (EllObj.existsUnique_hom_yOne hN
    (naiveExactOrder_pow_coprime EllObj.isOfNaiveExactOrder_yOnePoint hm.symm)).choose_spec.1

private theorem diamondFamily_inverse (hN : 4 ≤ N) (m n : ℕ) (hm : m.Coprime N)
    (hn : n.Coprime N) (hmn : m * n ≡ 1 [MOD N]) :
    diamondFamily B hN m hm ≫ diamondFamily B hN n hn = 𝟙 _ := by
  apply hom_ext_marked B hN
  rw [pullbackMarked_comp, pullbackMarked_diamondFamily, map_pow]
  change pullbackMarked B (diamondFamily B hN m hm) ^ n = _
  rw [pullbackMarked_diamondFamily, ← pow_mul,
    pow_eq_pow_of_modEq hmn EllObj.isOfNaiveExactOrder_yOnePoint.pow_eq_one, pow_one]
  exact (pointsPullback_id _).symm

/-- A prime-to-level scalar defines an automorphism of the universal family, with inverse
given by a scalar inverse modulo the level. -/
def diamondFamilyIso (hN : 4 ≤ N) (m : ℕ) (hm : m.Coprime N) :
    EllObj.yOne B N ≅ EllObj.yOne B N := by
  let n := (m⁻¹ : ZMod N).val
  have hn : n.Coprime N := ZMod.val_coe_unit_coprime ((ZMod.unitOfCoprime m hm)⁻¹)
  have hmn : m * n ≡ 1 [MOD N] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
    rw [Nat.cast_mul, Nat.cast_one]
    exact ZMod.mul_val_inv hm)
  exact ⟨diamondFamily B hN m hm, diamondFamily B hN n hn,
    diamondFamily_inverse B hN m n hm hn hmn,
    diamondFamily_inverse B hN n m hn hm (by rwa [Nat.mul_comm])⟩

/-- The diamond automorphism `⟨m⟩` of the level-`Γ₁(N)` base scheme. -/
def diamondIso (hN : 4 ≤ N) (m : ℕ) (hm : m.Coprime N) :
    (EllObj.yOne B N).base ≅ (EllObj.yOne B N).base where
  hom := (diamondFamilyIso B hN m hm).hom.base
  inv := (diamondFamilyIso B hN m hm).inv.base
  hom_inv_id := congrArg (fun f : EllObj.yOne B N ⟶ EllObj.yOne B N ↦ f.base)
    (diamondFamilyIso B hN m hm).hom_inv_id
  inv_hom_id := congrArg (fun f : EllObj.yOne B N ⟶ EllObj.yOne B N ↦ f.base)
    (diamondFamilyIso B hN m hm).inv_hom_id

/-- On any family with a classified point, composing with the diamond operator classifies the
multiple of its marked point. -/
theorem pullbackMarked_comp_diamondFamily (hN : 4 ≤ N) (m : ℕ) (hm : m.Coprime N)
    {A : EllObj B} (f : A ⟶ EllObj.yOne B N) :
    pullbackMarked B (f ≫ (diamondFamilyIso B hN m hm).hom) = (pullbackMarked B f) ^ m := by
  change pullbackMarked B (f ≫ diamondFamily B hN m hm) = _
  rw [pullbackMarked_comp, pullbackMarked_diamondFamily, map_pow]

#print axioms diamondIso
#print axioms pullbackMarked_comp_diamondFamily

end
end NajmanSupersingular

end

section

/-!
# Geometric Frobenius on an affine curve descended to a finite field
-/

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular

universe u

variable {K : Type u} [Field K] [PerfectField K] (p : ℕ) [Fact p.Prime] [CharP K p]

private noncomputable abbrev absoluteFrob (X : Scheme.{u}) (g : X ⟶ Spec (.of K)) :=
  X.frobenius p (natCast_eq_zero_of_hom g (natCast_spec_eq_zero (CommRingCat.of K)))

private instance absoluteFrob_dominant (X : Scheme.{u}) [IsIntegral X]
    (g : X ⟶ Spec (.of K)) : IsDominant (absoluteFrob p X g) := by
  rw [isDominant_iff_genericPoint_eq, Scheme.frobenius_apply]

omit [PerfectField K] in
private theorem absoluteFrob_functionField (X : Scheme.{u}) [IsIntegral X] [IsAffine X]
    (g : X ⟶ Spec (.of K)) [X.Over (Spec (.of K))]
    [CharP X.functionField p] :
    (absoluteFrob p X g).functionFieldMap.hom = frobenius X.functionField p := by
  have := functionField_isFractionRing_of_isAffineOpen X ⊤ (isAffineOpen_top X)
  apply IsLocalization.ringHom_ext (nonZeroDivisors Γ(X, ⊤))
  ext s
  change (absoluteFrob p X g).functionFieldMap (X.germToFunctionField ⊤ s) =
    (X.germToFunctionField ⊤ s : X.functionField) ^ p
  have h := congr($((absoluteFrob p X g).germToFunctionField_functionFieldMap ⊤) s)
  change (absoluteFrob p X g).functionFieldMap (X.germToFunctionField ⊤ s) =
    X.germToFunctionField ⊤ ((absoluteFrob p X g).appTop s) at h
  rw [h, absoluteFrob, Scheme.frobenius_appTop_apply, map_pow]

private theorem absoluteFrob_degree (X : Scheme.{u}) [IsIntegral X] [IsAffine X]
    (g : X ⟶ Spec (.of K)) [X.Over (Spec (.of K))]
    (hK : IsFunctionField K X.functionField) :
    (absoluteFrob p X g).toRationalMap.topologicalDegree = p := by
  let : CharP X.functionField p :=
    charP_of_injective_algebraMap (algebraMap K X.functionField).injective p
  rw [Scheme.RationalMap.topologicalDegree_def, Scheme.Hom.functionFieldMap_toRationalMap,
    absoluteFrob_functionField p X g]
  exact hK.finrank_fieldRange_frobenius p

private theorem degree_of_iso {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (e : X ⟶ Y) [IsIso e] : e.toRationalMap.topologicalDegree = 1 := by
  rw [Scheme.RationalMap.topologicalDegree_def, Scheme.Hom.functionFieldMap_toRationalMap]
  have h : e.functionFieldMap.hom.fieldRange = ⊤ := by
    rw [RingHom.fieldRange_eq_top_iff]
    exact e.functionFieldEquiv.surjective
  rw [h, ← Subfield.relfinrank_top_right, Subfield.relfinrank_top_left]

section BaseChange

variable {k₀ : Type u} [Field k₀] [CharP k₀ p] {X₀ : Scheme.{u}}
  (π : X₀ ⟶ Spec (.of k₀)) (g : Spec (.of K) ⟶ Spec (.of k₀))
  (hk₀ : Nat.card k₀ = p ^ 1)

/-- The base change to `K` of the `p`-power Frobenius on a curve over a field with
`p` elements, expressed as an endomorphism over the new base. -/
noncomputable def geometricFrob : pullback π g ⟶ pullback π g :=
  (pullback.snd π g).iterateRelativeFrobenius p
    (natCast_eq_zero_of_hom g (natCast_spec_eq_zero (CommRingCat.of k₀))) 1 ≫
  (π.qPowerFrobeniusTwistBaseChangeIso p 1 hk₀ g).hom

omit [PerfectField K] [CharP K p] in
/-- The endomorphism is the actual base change of Frobenius on the finite-field model. -/
theorem geometricFrob_eq_baseChange :
    geometricFrob p π g hk₀ = ((Over.pullback g).map
      (Over.homMk (U := Over.mk π) (V := Over.mk π)
        (qPowerFrobenius k₀ π 1 hk₀) (qPowerFrobenius_over k₀ π 1 hk₀))).left :=
  (π.qPowerFrobenius_baseChange p 1 hk₀ g).symm

noncomputable instance geometricModel_over : (pullback π g).Over (Spec (.of K)) := ⟨pullback.snd π g⟩

instance geometricFrob_over : (geometricFrob p π g hk₀).IsOver (Spec (.of K)) := by
  constructor
  change geometricFrob p π g hk₀ ≫ pullback.snd π g = pullback.snd π g
  simp [geometricFrob]

omit [PerfectField K] in
/-- On a geometric point, base-changed Frobenius raises the coordinates of its image in the
original finite-field model to their `p`-th powers. -/
theorem geometricFrob_on_point_projection (x : Spec (.of K) ⟶ pullback π g) :
    x ≫ geometricFrob p π g hk₀ ≫ pullback.fst π g =
      Spec.map (CommRingCat.ofHom (frobenius K p)) ≫ x ≫ pullback.fst π g := by
  have h :
      geometricFrob p π g hk₀ ≫ pullback.fst π g =
        absoluteFrob p (pullback π g) (pullback.snd π g) ≫ pullback.fst π g := by
    rw [geometricFrob, Category.assoc, π.qPowerFrobeniusTwistBaseChangeIso_hom_fst,
      Scheme.Hom.iterateRelativeFrobenius_fst_assoc, Scheme.iterateFrobenius_one]
  rw [h]
  have hscalar : Spec.map (CommRingCat.ofHom (frobenius K p)) =
      (Spec (.of K)).frobenius p (natCast_spec_eq_zero (CommRingCat.of K)) :=
    (by simpa only [_root_.iterateFrobenius_one, Scheme.iterateFrobenius_one] using
        (Spec_map_iterateFrobenius (p := p) K 1))
  rw [hscalar]
  have hnatural := (Scheme.frobenius_naturality (p := p)
    (natCast_spec_eq_zero (CommRingCat.of K))
    (natCast_eq_zero_of_hom (pullback.snd π g) (natCast_spec_eq_zero (CommRingCat.of K))) x).symm
  simpa only [Category.assoc] using
    congrArg (fun m ↦ m ≫ pullback.fst π g) hnatural

private noncomputable abbrev first :=
  pullback.fst (pullback.snd π g)
    ((Spec (.of K)).iterateFrobenius p
      (natCast_eq_zero_of_hom g (natCast_spec_eq_zero (CommRingCat.of k₀))) 1)

private instance first_isIso : IsIso (first p π g) := by
  change IsIso (pullback.fst _ _)
  have : PerfectRing K p := inferInstance
  have : IsIso ((Spec (.of K)).iterateFrobenius p
      (natCast_eq_zero_of_hom g (natCast_spec_eq_zero (CommRingCat.of k₀))) 1) := by
    rw [Scheme.iterateFrobenius_one]
    exact Scheme.IsPerfect.isIso_frobenius (X := Spec (.of K)) (p := p)
  infer_instance

private theorem geometricFrob_eq_absoluteFrob_comp :
    geometricFrob p π g hk₀ =
      absoluteFrob p (pullback π g) (pullback.snd π g) ≫ inv (first p π g) ≫
        (π.qPowerFrobeniusTwistBaseChangeIso p 1 hk₀ g).hom := by
  have h := (pullback.snd π g).iterateRelativeFrobenius_fst p
    (natCast_eq_zero_of_hom g (natCast_spec_eq_zero (CommRingCat.of k₀))) 1
  have habs : _ ≫ first p π g = absoluteFrob p (pullback π g) (pullback.snd π g) :=
    h.trans (Scheme.iterateFrobenius_one _)
  rw [geometricFrob, ← habs, Category.assoc, IsIso.hom_inv_id_assoc]

instance geometricFrob_dominant [IsIntegral (pullback π g)] :
    IsDominant (geometricFrob p π g hk₀) := by
  rw [geometricFrob_eq_absoluteFrob_comp]
  infer_instance

/-- Base-changed Frobenius has degree `p` on an integral affine curve whose function
field has one variable over the perfect base. -/
theorem geometricFrob_degree [IsIntegral (pullback π g)] [IsAffine (pullback π g)]
    (hK : IsFunctionField K (pullback π g).functionField) :
    (geometricFrob p π g hk₀).toRationalMap.topologicalDegree = p := by
  let e := π.qPowerFrobeniusTwistBaseChangeIso p 1 hk₀ g
  have := isIntegral_of_isOpenImmersion e.hom
  have h := geometricFrob_eq_absoluteFrob_comp p π g hk₀
  have toRationalMap_congr {Y Z : Scheme.{u}} (f f' : Y ⟶ Z) (hf : f = f') :
      f.toRationalMap = f'.toRationalMap := by subst f'; rfl
  rw [Scheme.RationalMap.topologicalDegree_congr (toRationalMap_congr _ _ h),
    Scheme.Hom.topologicalDegree_comp, Scheme.Hom.topologicalDegree_comp,
    degree_of_iso (inv (first p π g)), degree_of_iso e.hom, mul_one, mul_one]
  exact absoluteFrob_degree p _ _ hK

/-- The base-changed second Frobenius has function-field extension degree `p²`. -/
theorem geometricFrobSquared_degree [IsIntegral (pullback π g)] [IsAffine (pullback π g)]
    (hK : IsFunctionField K (pullback π g).functionField) :
    Module.finrank
      ((geometricFrob p π g hk₀ ≫ geometricFrob p π g hk₀).functionFieldAlgHom K).fieldRange
        (pullback π g).functionField = p ^ 2 := by
  let f := geometricFrob p π g hk₀
  have h := Scheme.Hom.topologicalDegree_comp f f
  rw [geometricFrob_degree p π g hk₀ hK, ← pow_two] at h
  rw [Scheme.RationalMap.topologicalDegree_def, Scheme.Hom.functionFieldMap_toRationalMap] at h
  exact h

end BaseChange

#print axioms geometricFrob_eq_baseChange
#print axioms geometricFrob_on_point_projection
#print axioms geometricFrobSquared_degree

end NajmanSupersingular

end

section

/-!
# Descent of the supersingular gonality lower bound along a cover

This is the argument of Corollary 3.3 and the geometric characteristic-`p` part of
Theorem 1.2 after the geometry has provided the agreement points, the Frobenius degree,
and the degree of the covering map.
-/

open AlgebraicGeometry CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular

section FunctionFields

variable {k F L I : Type*} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L]
  [Fintype I] [IsAlgClosed k]

/-- Lemma 3.1 applied to a finite indexed family of distinct agreement places. -/
theorem card_le_mul_gonality_of_agreement (hL : IsFunctionField k L)
    (q : ℕ) (hq : 1 < q) (frobenius : L →ₐ[k] L) (diamond : L ≃ₐ[k] L)
    (hdeg : Module.finrank frobenius.fieldRange L = q) (j : I ↪ Place k L)
    (hagree : ∀ i, GonalityFrobenius.AgreesAt (j i) frobenius diamond.toAlgHom) :
    Fintype.card I ≤ (q + 1) * gonality k L := by
  classical
  let s := Finset.univ.map j
  have hcard : s.card = Fintype.card I := by simp [s]
  rw [← hcard]
  apply GonalityFrobenius.card_agreement_le_gonality hL frobenius diamond q hq hdeg
  intro P hP
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hP
  exact ⟨(j i).degree_eq_one_of_isAlgClosed_of_isFunctionField hL, hagree i⟩

omit [IsAlgClosed k] in
/-- The bound obtained from the mass count on a cover descends in proportion to the
covering degree, as used in the geometric assertion of Theorem 1.2. -/
theorem gonality_lower_bound_of_cover [Algebra F L] [IsScalarTower k F L]
    (hF : IsFunctionField k F) {p D D' : ℕ}
    (hdeg_pos : 0 < Module.finrank F L)
    (hdegrees : D' = Module.finrank F L * D)
    (hmass : ((p : ℚ) - 1) * D' / 12 ≤ (Fintype.card I : ℚ))
    (hcount : Fintype.card I ≤ (p ^ 2 + 1) * gonality k L) :
    ((p : ℚ) - 1) * D / (12 * ((p : ℚ) ^ 2 + 1)) ≤ (gonality k F : ℚ) := by
  have hp : (0 : ℚ) < (p : ℚ) ^ 2 + 1 := by positivity
  have hd : (0 : ℚ) < (Module.finrank F L : ℚ) := by exact_mod_cast hdeg_pos
  have h₁ : (Fintype.card I : ℚ) ≤ ((p : ℚ) ^ 2 + 1) * gonality k L := by exact_mod_cast hcount
  have h₂ : (gonality k L : ℚ) ≤ (Module.finrank F L : ℚ) * gonality k F := by
    exact_mod_cast gonality_le_finrank_mul_gonality (F' := L) hF
  have h := hmass.trans (h₁.trans (mul_le_mul_of_nonneg_left h₂ hp.le))
  rw [hdegrees, Nat.cast_mul] at h
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < 12)] at h
  apply (div_le_iff₀ (mul_pos (by norm_num) hp)).mpr
  apply le_of_mul_le_mul_left _ hd
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h

end FunctionFields

section Schemes

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {I : Type*} [Fintype I]
  (X : Scheme.{u}) [IsIntegral X] [X.Over (Spec (.of k))] [X.IsSeparated]
  [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]

/-- Agreement at geometric points of a scheme supplies the agreement places in Lemma 3.1. -/
theorem card_le_mul_gonality_of_scheme_agreement
    (hK : IsFunctionField k X.functionField)
    (q : ℕ) (hq : 1 < q)
    (frobenius : X ⟶ X) [IsDominant frobenius] [frobenius.IsOver (Spec (.of k))]
    (diamond : X ≅ X) [diamond.hom.IsOver (Spec (.of k))]
    (hdeg : Module.finrank (frobenius.functionFieldAlgHom k).fieldRange X.functionField = q)
    (j : I ↪ CodimensionOnePoint X)
    (Fj Dj : I → CodimensionOnePoint X)
    (hF : ∀ i, frobenius (j i : X) = (Fj i : X))
    (hD : ∀ i, diamond.hom (j i : X) = (Dj i : X))
    (hagree : Fj = Dj) :
    Fintype.card I ≤ (q + 1) * gonality k X.functionField := by
  subst Dj
  let σ : X.functionField ≃ₐ[k] X.functionField :=
    AlgEquiv.ofRingEquiv (f := diamond.hom.functionFieldEquiv)
      (diamond.hom.functionFieldMap_algebraMap k)
  let J : I ↪ Place k X.functionField :=
    ⟨fun i ↦ X.toPlace (k := k) (j i : X),
      (CodimensionOnePoint.toPlace_injective (k := k) (X := X)).comp j.injective⟩
  apply card_le_mul_gonality_of_agreement hK q hq (frobenius.functionFieldAlgHom k) σ hdeg J
  intro i
  have h₁ := place_comap_eq_of_dominant (k := k) frobenius _ _ (hF i)
  have h₂ := place_comap_eq_of_dominant (k := k) diamond.hom _ _ (hD i)
  exact h₁.trans h₂.symm

end Schemes

#print axioms card_le_mul_gonality_of_agreement
#print axioms gonality_lower_bound_of_cover
#print axioms card_le_mul_gonality_of_scheme_agreement

end NajmanSupersingular

end

section

/-!
# The geometric gonality estimate from supersingular agreement points
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular

universe u

variable {K k₀ : Type u} [Field K] [IsAlgClosed K] [Field k₀] (p : ℕ)
  [hp : Fact p.Prime] [CharP K p] [CharP k₀ p] {X₀ : Scheme.{u}}
  (π : X₀ ⟶ Spec (.of k₀)) (g : Spec (.of K) ⟶ Spec (.of k₀))
  (hk₀ : Nat.card k₀ = p ^ 1)

variable [IsIntegral (pullback π g)] [IsAffine (pullback π g)]
  [∀ x : CodimensionOnePoint (pullback π g), IsDiscreteValuationRing ((pullback π g).presheaf.stalk x.val)]

/-- The agreement bound on the actual geometric base change of a finite-field curve.
The indexing type represents any supplied finite set of distinct noncuspidal agreement points. -/
theorem card_le_mul_gonality_on_geometricModel
    (hK : IsFunctionField K (pullback π g).functionField)
    {I : Type*} [Fintype I] (j image : I → CodimensionOnePoint (pullback π g)) (hj : Function.Injective j)
    (diamond : pullback π g ≅ pullback π g) [diamond.hom.IsOver (Spec (.of K))]
    (hF : ∀ i, (geometricFrob p π g hk₀ ≫ geometricFrob p π g hk₀) (j i).val = (image i).val)
    (hD : ∀ i, diamond.hom (j i).val = (image i).val) :
    Fintype.card I ≤ (p ^ 2 + 1) * gonality K (pullback π g).functionField := by
  have hp₂ : 1 < p ^ 2 := by nlinarith [hp.out.one_lt]
  exact card_le_mul_gonality_of_scheme_agreement (pullback π g) hK (p ^ 2) hp₂
    (geometricFrob p π g hk₀ ≫ geometricFrob p π g hk₀) diamond
    (geometricFrobSquared_degree p π g hk₀ hK) ⟨j, hj⟩ image image hF hD rfl

/-- The characteristic-`p` numerical conclusion of Theorem 1.2 for a model with a cover
of the stated degree and a family of agreement points of at least the stated mass count. -/
theorem gonality_of_geometric_cover_and_agreement
    {F : Type*} [Field F] [Algebra K F] [Algebra F (pullback π g).functionField]
    [IsScalarTower K F (pullback π g).functionField] (hF : IsFunctionField K F)
    (hK : IsFunctionField K (pullback π g).functionField)
    {I : Type*} [Fintype I] (j image : I → CodimensionOnePoint (pullback π g)) (hj : Function.Injective j)
    (diamond : pullback π g ≅ pullback π g) [diamond.hom.IsOver (Spec (.of K))]
    (hFr : ∀ i, (geometricFrob p π g hk₀ ≫ geometricFrob p π g hk₀) (j i).val = (image i).val)
    (hD : ∀ i, diamond.hom (j i).val = (image i).val) {D D' : ℕ}
    (hdeg_pos : 0 < Module.finrank F (pullback π g).functionField)
    (hdegrees : D' = Module.finrank F (pullback π g).functionField * D)
    (hmass : ((p : ℚ) - 1) * D' / 12 ≤ (Fintype.card I : ℚ)) :
    ((p : ℚ) - 1) * D / (12 * ((p : ℚ) ^ 2 + 1)) ≤ (gonality K F : ℚ) :=
  gonality_lower_bound_of_cover hF hdeg_pos hdegrees hmass
    (card_le_mul_gonality_on_geometricModel p π g hk₀ hK j image hj diamond hFr hD)

section Numerical

/-- The characteristic-two and characteristic-three instances give the same constant in
Theorem 1.2 when one of those primes is prime to the level. -/
theorem one_sixtieth_bound_of_six_not_dvd {N D d : ℕ} (hN : ¬ 6 ∣ N)
    (h : ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      ((p : ℚ) - 1) * D / (12 * ((p : ℚ) ^ 2 + 1)) ≤ (d : ℚ)) :
    (D : ℚ) / 60 ≤ d := by
  by_cases h₂ : 2 ∣ N
  · have h₃ : ¬ 3 ∣ N := fun h₃ ↦ hN ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h₂ h₃)
    convert h 3 (by decide) h₃ using 1; ring
  · convert h 2 (by decide) h₂ using 1; ring

end Numerical

#print axioms card_le_mul_gonality_on_geometricModel
#print axioms gonality_of_geometric_cover_and_agreement
#print axioms one_sixtieth_bound_of_six_not_dvd

end NajmanSupersingular

end

section

/-!
# The supersingular mass in characteristics two and three

In characteristic two the supersingular isomorphism class is represented by
`y² + y = x³`. Its group of admissible Weierstrass changes of variables has order 24.
-/

open WeierstrassCurve Polynomial

namespace NajmanSupersingular

variable (K : Type*) [Field K]

private theorem card_roots_of_separable [IsAlgClosed K] (f : K[X]) (hf : f.Separable) :
    Nat.card {x : K // f.eval x = 0} = f.natDegree := by
  classical
  let e : {x : K // f.eval x = 0} ≃ f.roots.toFinset :=
    Equiv.subtypeEquivRight fun x ↦ by
      simp only [Multiset.mem_toFinset, mem_roots hf.ne_zero, IsRoot.def]
  rw [Nat.card_congr e, Nat.card_eq_finsetCard, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hf),
    IsAlgClosed.card_roots_eq_natDegree]

section Binary

variable [CharP K 2]

/-- The supersingular Weierstrass model in characteristic two. -/
def binarySupersingular : WeierstrassCurve K :=
  deuringNormalForm 0

private theorem three_eq_one : (3 : K) = 1 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  linear_combination h2

instance binarySupersingular_isElliptic : (binarySupersingular K).IsElliptic := by
  apply (isElliptic_deuringNormalForm_iff 0).mpr
  have h₂ : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h₂₇ : (27 : K) = 1 := by linear_combination 13 * h₂
  simp [h₂₇]

theorem binarySupersingular_isSupersingular : (binarySupersingular K).IsSupersingular 2 := by
  apply isSupersingular_iff_j_eq_zero_of_char_two.mpr
  simp [binarySupersingular, deuringNormalForm_j]

/-- Every supersingular Weierstrass curve over an algebraically closed field of
characteristic two is isomorphic by a change of variables to `y² + y = x³`. -/
theorem exists_variableChange_eq_binarySupersingular [IsAlgClosed K]
    (W : WeierstrassCurve K) [W.IsElliptic] (hW : W.IsSupersingular 2) :
    ∃ C : VariableChange K, C • W = binarySupersingular K :=
  exists_variableChange_of_j_eq W (binarySupersingular K) <| by
    rw [isSupersingular_iff_j_eq_zero_of_char_two.mp hW,
      isSupersingular_iff_j_eq_zero_of_char_two.mp (binarySupersingular_isSupersingular K)]

private theorem fixesBinary_iff (C : VariableChange K) :
    C • binarySupersingular K = binarySupersingular K ↔
      (C.u : K) ^ 3 = 1 ∧ C.r = C.s ^ 2 ∧ C.r ^ 2 = C.s ∧ C.t ^ 2 + C.t = C.r ^ 3 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h3 := three_eq_one K
  have hu (n : ℕ) : (((C.u⁻¹ : Kˣ) : K) ^ n) ≠ 0 := pow_ne_zero n (Units.ne_zero _)
  have hu₃ : (((C.u⁻¹ : Kˣ) : K) ^ 3) = 1 ↔ (C.u : K) ^ 3 = 1 := by
    rw [Units.val_inv_eq_inv_val, inv_pow, inv_eq_one]
  constructor
  · intro h
    have h₂ := congrArg WeierstrassCurve.a₂ h
    have h₃ := congrArg WeierstrassCurve.a₃ h
    have h₄ := congrArg WeierstrassCurve.a₄ h
    have h₆ := congrArg WeierstrassCurve.a₆ h
    simp only [variableChange_a₂, binarySupersingular, deuringNormalForm_a₁, deuringNormalForm_a₂,
      mul_zero, sub_zero, zero_add, h3, one_mul] at h₂
    simp only [variableChange_a₃, binarySupersingular, deuringNormalForm_a₁, deuringNormalForm_a₃,
      mul_zero, add_zero, h2, zero_mul, mul_one] at h₃
    simp [variableChange_a₄, binarySupersingular, h2, h3] at h₄
    simp [variableChange_a₆, binarySupersingular] at h₆
    refine ⟨hu₃.mp h₃, sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left (hu 2)), ?_, ?_⟩
    · linear_combination h₄
    · linear_combination -h₆
  · rintro ⟨hu, hr, hs, ht⟩
    have ht' : C.r ^ 3 - C.t - C.t ^ 2 = 0 := by linear_combination -ht
    have hr' : C.r - C.s ^ 2 = 0 := sub_eq_zero.mpr hr
    have hs' : -C.s + C.r ^ 2 = 0 := by linear_combination hs
    apply WeierstrassCurve.ext <;>
      simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
        variableChange_a₆, binarySupersingular, h2, h3, hr', hs', ht', hu]

private abbrev binaryTorsor :=
  {u : K // u ^ 3 = 1} × (Σ s : {s : K // s ^ 4 = s}, {t : K // t ^ 2 + t = (s.val ^ 2) ^ 3})

private noncomputable def binaryAutEquiv :
    (binarySupersingular K).autGroup ≃ binaryTorsor K where
  toFun c :=
    let hc := (fixesBinary_iff K c.val).mp c.property
    (⟨c.val.u, hc.1⟩, ⟨⟨c.val.s, by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, ← hc.2.1, hc.2.2.1]⟩,
      ⟨c.val.t, hc.2.1 ▸ hc.2.2.2⟩⟩)
  invFun := fun ⟨u, s, t⟩ ↦
    let hu : u.val ≠ 0 := by
      intro h
      have hv := u.property
      rw [h, zero_pow (by decide : (3 : ℕ) ≠ 0)] at hv
      exact zero_ne_one hv
    ⟨⟨Units.mk0 u.val hu, s.val ^ 2, s.val, t.val⟩, (fixesBinary_iff K _).mpr
      ⟨u.property, rfl, by rw [← pow_mul]; exact s.property, t.property⟩⟩
  left_inv := by
    intro c
    apply Subtype.ext
    apply VariableChange.ext
    · apply Units.ext
      rfl
    · exact ((fixesBinary_iff K c.val).mp c.property).2.1.symm
    · rfl
    · rfl
  right_inv := by
    intro c
    rfl

private theorem card_cube_roots [IsAlgClosed K] :
    Nat.card {u : K // u ^ 3 = 1} = 3 := by
  let f : K[X] := X ^ 3 - 1
  let e : {u : K // u ^ 3 = 1} ≃ {x : K // f.eval x = 0} :=
    Equiv.subtypeEquivRight fun x ↦ by simp [f, sub_eq_zero]
  rw [Nat.card_congr e, card_roots_of_separable K f]
  · simpa [f] using (natDegree_X_pow_sub_C (R := K) (n := 3) (1 : K))
  · have h3 : (↑(3 : ℕ) : K) ≠ 0 := by
      rw [Nat.cast_ofNat, three_eq_one]
      exact one_ne_zero
    simpa [f] using separable_X_pow_sub_C (1 : K) h3 one_ne_zero

private theorem card_fourth_power_fixed [IsAlgClosed K] :
    Nat.card {s : K // s ^ 4 = s} = 4 := by
  let f : K[X] := X ^ 4 - X
  let e : {s : K // s ^ 4 = s} ≃ {x : K // f.eval x = 0} :=
    Equiv.subtypeEquivRight fun x ↦ by simp [f, sub_eq_zero]
  rw [Nat.card_congr e, card_roots_of_separable K f]
  · have hlt : (X : K[X]).natDegree < (X ^ 4 : K[X]).natDegree := by simp
    rw [show f = X ^ 4 - X from rfl, natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  · have hd : f.derivative = (-1 : K[X]) := by
      have h4 : (4 : K) = 0 := by linear_combination 2 * CharP.cast_eq_zero K 2
      simp [f, derivative_pow, h4]
    rw [separable_def', hd]
    exact ⟨0, -1, by simp⟩

private theorem card_artin_schreier [IsAlgClosed K] (a : K) :
    Nat.card {t : K // t ^ 2 + t = a} = 2 := by
  let f : K[X] := X ^ 2 + X - C a
  let e : {t : K // t ^ 2 + t = a} ≃ {x : K // f.eval x = 0} :=
    Equiv.subtypeEquivRight fun x ↦ by simp [f, sub_eq_zero]
  rw [Nat.card_congr e, card_roots_of_separable K f]
  · rw [show f = X ^ 2 + (X - C a) by simp [f, add_sub_assoc]]
    have hlt : (X - C a).natDegree < (X ^ 2 : K[X]).natDegree := by simp
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  · have hd : f.derivative = (1 : K[X]) := by
      have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
      simp [f, derivative_pow, h2]
    rw [separable_def', hd]
    exact isCoprime_one_right

/-- The unique geometric supersingular model in characteristic two has 24 automorphisms. -/
theorem card_autGroup_binarySupersingular [IsAlgClosed K] :
    Nat.card (binarySupersingular K).autGroup = 24 := by
  classical
  rw [Nat.card_congr (binaryAutEquiv K), Nat.card_prod, card_cube_roots K]
  have : Finite {s : K // s ^ 4 = s} :=
    Nat.finite_of_card_ne_zero (by rw [card_fourth_power_fixed]; decide)
  let (s : {s : K // s ^ 4 = s}) : Finite {t : K // t ^ 2 + t = (s.val ^ 2) ^ 3} :=
    Nat.finite_of_card_ne_zero (by rw [card_artin_schreier]; decide)
  let := Fintype.ofFinite {s : K // s ^ 4 = s}
  let (s : {s : K // s ^ 4 = s}) : Fintype {t : K // t ^ 2 + t = (s.val ^ 2) ^ 3} :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [Finset.sum_congr rfl (fun s _ ↦ (Fintype.card_eq_nat_card).trans (card_artin_schreier K _))]
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card_fourth_power_fixed]
  decide

#print axioms exists_variableChange_eq_binarySupersingular
#print axioms card_autGroup_binarySupersingular

end Binary

section Ternary

variable [CharP K 3]

private theorem two_ne_zero_ternary : (2 : K) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using (not_congr (CharP.cast_eq_zero_iff K 3 2)).mpr (by decide)

local instance : NeZero (2 : K) := ⟨two_ne_zero_ternary K⟩

/-- The supersingular Weierstrass model in characteristic three. -/
abbrev ternarySupersingular := TauCeti.CurveX3SubX.curve K

theorem ternarySupersingular_isSupersingular : (ternarySupersingular K).IsSupersingular 3 := by
  apply isSupersingular_iff_j_eq_zero_of_char_three.mpr
  rw [j_eq_zero_iff_of_char_three]
  simp [ternarySupersingular, b₂]

/-- Every supersingular Weierstrass curve over an algebraically closed field of characteristic
three is isomorphic by a change of variables to `y² = x³ - x`. -/
theorem exists_variableChange_eq_ternarySupersingular [IsAlgClosed K]
    (W : WeierstrassCurve K) [W.IsElliptic] (hW : W.IsSupersingular 3) :
    ∃ C : VariableChange K, C • W = ternarySupersingular K :=
  exists_variableChange_of_j_eq W (ternarySupersingular K) <| by
    rw [isSupersingular_iff_j_eq_zero_of_char_three.mp hW,
      isSupersingular_iff_j_eq_zero_of_char_three.mp (ternarySupersingular_isSupersingular K)]

private theorem fixesTernary_iff (C : VariableChange K) :
    C • ternarySupersingular K = ternarySupersingular K ↔
      (C.u : K) ^ 4 = 1 ∧ C.r ^ 3 = C.r ∧ C.s = 0 ∧ C.t = 0 := by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  constructor
  · intro h
    have h₁ := congrArg WeierstrassCurve.a₁ h
    have h₃ := congrArg WeierstrassCurve.a₃ h
    simp [variableChange_a₁, ternarySupersingular, Units.ne_zero, two_ne_zero_ternary K] at h₁
    simp [variableChange_a₃, ternarySupersingular, two_ne_zero_ternary K] at h₃
    have h₄ := congrArg WeierstrassCurve.a₄ h
    have h₆ := congrArg WeierstrassCurve.a₆ h
    simp [variableChange_a₄, ternarySupersingular, h3, h₁, h₃] at h₄
    simp [variableChange_a₆, ternarySupersingular, h₃] at h₆
    exact ⟨h₄, by linear_combination h₆, h₁, h₃⟩
  · rintro ⟨hu4, hr, hs, ht⟩
    have hr' : -C.r + C.r ^ 3 = 0 := by linear_combination hr
    apply WeierstrassCurve.ext <;>
      simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
        variableChange_a₆, ternarySupersingular, h3, hs, ht, hu4, hr']

private noncomputable def ternaryAutEquiv :
    (ternarySupersingular K).autGroup ≃ {u : K // u ^ 4 = 1} × {r : K // r ^ 3 = r} where
  toFun c :=
    let hc := (fixesTernary_iff K c.val).mp c.property
    (⟨c.val.u, hc.1⟩, ⟨c.val.r, hc.2.1⟩)
  invFun := fun ⟨u, r⟩ ↦
    let hu : u.val ≠ 0 := by
      intro h
      have hv := u.property
      rw [h, zero_pow (by decide : (4 : ℕ) ≠ 0)] at hv
      exact zero_ne_one hv
    ⟨⟨Units.mk0 u.val hu, r, 0, 0⟩, (fixesTernary_iff K _).mpr
      ⟨u.property, r.property, rfl, rfl⟩⟩
  left_inv := by
    intro c
    apply Subtype.ext
    apply VariableChange.ext
    · apply Units.ext
      rfl
    · rfl
    · exact ((fixesTernary_iff K c.val).mp c.property).2.2.1.symm
    · exact ((fixesTernary_iff K c.val).mp c.property).2.2.2.symm
  right_inv _ := rfl

private theorem card_fourth_roots_ternary [IsAlgClosed K] :
    Nat.card {u : K // u ^ 4 = 1} = 4 := by
  let f : K[X] := X ^ 4 - 1
  let e : {u : K // u ^ 4 = 1} ≃ {x : K // f.eval x = 0} :=
    Equiv.subtypeEquivRight fun x ↦ by simp [f, sub_eq_zero]
  rw [Nat.card_congr e, card_roots_of_separable K f]
  · simpa [f] using (natDegree_X_pow_sub_C (R := K) (n := 4) (1 : K))
  · simpa [f] using separable_X_pow_sub_C' 3 4 (1 : K) (by decide) one_ne_zero

private theorem card_cube_fixed_ternary [IsAlgClosed K] :
    Nat.card {r : K // r ^ 3 = r} = 3 := by
  let f : K[X] := X ^ 3 - X
  let e : {r : K // r ^ 3 = r} ≃ {x : K // f.eval x = 0} :=
    Equiv.subtypeEquivRight fun x ↦ by simp [f, sub_eq_zero]
  rw [Nat.card_congr e, card_roots_of_separable K f]
  · have hlt : (X : K[X]).natDegree < (X ^ 3 : K[X]).natDegree := by simp
    rw [show f = X ^ 3 - X from rfl, natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  · have hd : f.derivative = (-1 : K[X]) := by
      have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
      simp [f, derivative_pow, h3]
    rw [separable_def', hd]
    exact ⟨0, -1, by simp⟩

/-- The unique geometric supersingular model in characteristic three has 12 automorphisms. -/
theorem card_autGroup_ternarySupersingular [IsAlgClosed K] :
    Nat.card (ternarySupersingular K).autGroup = 12 := by
  rw [Nat.card_congr (ternaryAutEquiv K), Nat.card_prod, card_fourth_roots_ternary K,
    card_cube_fixed_ternary K]

#print axioms exists_variableChange_eq_ternarySupersingular
#print axioms card_autGroup_ternarySupersingular

end Ternary

end NajmanSupersingular

end

section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve

namespace NajmanSupersingular

universe u
variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

private noncomputable def modelIsoOfChange (c : W.autGroup) : W.projModel ≅ W.projModel :=
  eqToIso (congrArg projModel ((show c.val • W = W from c.property).symm)) ≪≫
    W.projModelVariableChangeIso c.val

omit [W.IsElliptic] in
private theorem modelIsoOfChange_over (c : W.autGroup) :
    (modelIsoOfChange W c).hom ≫ W.projModelOver = W.projModelOver := by
  change (_ ≫ (W.projModelVariableChangeIso c.val).hom) ≫ W.projModelOver = _
  rw [Category.assoc, projModelVariableChangeIso_hom_projModelOver]
  exact eqToHom_projModelOver (show c.val • W = W from c.property).symm

omit [W.IsElliptic] in
private theorem modelIsoOfChange_zero (c : W.autGroup) :
    W.projModelZero ≫ (modelIsoOfChange W c).hom = W.projModelZero := by
  dsimp only [modelIsoOfChange, Iso.trans_hom, eqToIso.hom]
  have h := eqToHom_naturality (fun V : WeierstrassCurve K ↦ V.projModelZero)
    (show c.val • W = W from c.property).symm
  rw [eqToHom_refl, Category.id_comp] at h
  rw [reassoc_of% h, projModelZero_projModelVariableChangeIso_hom]

private theorem geomIso_inv_over :
    W.toEllipticCurveGeomIso.inv ≫ W.toEllipticCurveGeom.structureMap = W.projModelOver := by
  rw [← toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]

private theorem geomIso_inv_zero :
    W.projModelZero ≫ W.toEllipticCurveGeomIso.inv = W.toEllipticCurveGeom.zero := by
  rw [← zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private noncomputable def ellObjEndOfModelIso (e : W.projModel ≅ W.projModel)
    (he : e.hom ≫ W.projModelOver = W.projModelOver)
    (hzero : W.projModelZero ≫ e.hom = W.projModelZero) :
    weierstrassEllObj W ⟶ weierstrassEllObj W where
  base := 𝟙 _
  base_structureMap := Category.id_comp _
  total := (W.toEllipticCurveGeomIso ≪≫ e ≪≫ W.toEllipticCurveGeomIso.symm).hom
  isPullback := by
    let u := W.toEllipticCurveGeomIso ≪≫ e ≪≫ W.toEllipticCurveGeomIso.symm
    change IsPullback u.hom _ _ _
    have : IsIso u.hom := ⟨⟨u.inv, u.hom_inv_id, u.inv_hom_id⟩⟩
    apply IsPullback.of_horiz_isIso
    constructor
    change (W.toEllipticCurveGeomIso.hom ≫ e.hom ≫ W.toEllipticCurveGeomIso.inv) ≫
      W.toEllipticCurveGeom.structureMap = W.toEllipticCurveGeom.structureMap ≫ 𝟙 _
    rw [Category.assoc, Category.assoc, geomIso_inv_over, he,
      toEllipticCurveGeomIso_hom_projModelOver, Category.comp_id]
  zero_total := by
    change W.toEllipticCurveGeom.zero ≫ (_ ≫ _ ≫ _) = 𝟙 _ ≫ W.toEllipticCurveGeom.zero
    rw [zero_toEllipticCurveGeomIso_hom_assoc, reassoc_of% hzero, Iso.symm_hom, geomIso_inv_zero, Category.id_comp]

private noncomputable def changeToVerticalAut (c : W.autGroup) : VerticalAut (weierstrassEllObj W) := by
  let f := ellObjEndOfModelIso W (modelIsoOfChange W c) (modelIsoOfChange_over W c)
    (modelIsoOfChange_zero W c)
  have : IsIso f := (EllObj.isIso_iff_isIso_base _ f).mpr (inferInstanceAs (IsIso (𝟙 _)))
  refine ⟨.of (asIso f), ?_⟩
  apply Aut.ext
  apply Iso.ext
  rfl

private noncomputable def totalIsoOfAut (a : VerticalAut (weierstrassEllObj W)) :
    W.toEllipticCurveGeom.carrier ≅ W.toEllipticCurveGeom.carrier :=
  ⟨a.val.asIso.hom.total, a.val.asIso.inv.total,
    congrArg (fun f : weierstrassEllObj W ⟶ weierstrassEllObj W ↦ f.total) a.val.asIso.hom_inv_id,
    congrArg (fun f : weierstrassEllObj W ⟶ weierstrassEllObj W ↦ f.total) a.val.asIso.inv_hom_id⟩

/-- The geometric automorphisms in the fine-moduli count are precisely the admissible
Weierstrass changes of variables fixing the given curve. -/
noncomputable def autGroupEquivVerticalAut : W.autGroup ≃ VerticalAut (weierstrassEllObj W) := by
  apply Equiv.ofBijective (changeToVerticalAut W)
  constructor
  · intro a b h
    have he := congrArg (fun a : VerticalAut (weierstrassEllObj W) ↦ a.val.asIso.hom.total) h
    change W.toEllipticCurveGeomIso.hom ≫ (modelIsoOfChange W a).hom ≫ W.toEllipticCurveGeomIso.inv =
      W.toEllipticCurveGeomIso.hom ≫ (modelIsoOfChange W b).hom ≫ W.toEllipticCurveGeomIso.inv at he
    rw [cancel_epi, cancel_mono] at he
    exact Subtype.ext ((eqToHom_comp_projModelVariableChangeIso_hom_inj a.property b.property).mp he)
  · intro a
    let e := W.toEllipticCurveGeomIso.symm ≪≫ totalIsoOfAut W a ≪≫ W.toEllipticCurveGeomIso
    have hb : a.val.asIso.hom.base = 𝟙 (weierstrassEllObj W).base :=
      congrArg (fun a : Aut (weierstrassEllObj W).base ↦ a.asIso.hom) a.property
    let m : W.toEllipticCurveGeom.carrier ⟶ W.toEllipticCurveGeom.carrier := a.val.asIso.hom.total
    have he' : m ≫ W.toEllipticCurveGeom.structureMap = W.toEllipticCurveGeom.structureMap := by
      have hm := a.val.asIso.hom.total_structureMap
      rw [hb, Category.comp_id] at hm
      exact hm
    have hzero' : W.toEllipticCurveGeom.zero ≫ m = W.toEllipticCurveGeom.zero := by
      have hm := a.val.asIso.hom.zero_total
      rw [hb, Category.id_comp] at hm
      exact hm
    have he : e.hom ≫ W.projModelOver = W.projModelOver := by
      change (W.toEllipticCurveGeomIso.inv ≫ m ≫ W.toEllipticCurveGeomIso.hom) ≫ W.projModelOver = _
      simp only [Category.assoc, toEllipticCurveGeomIso_hom_projModelOver, he', geomIso_inv_over]
    have hzero : W.projModelZero ≫ e.hom = W.projModelZero := by
      change W.projModelZero ≫ W.toEllipticCurveGeomIso.inv ≫ m ≫ W.toEllipticCurveGeomIso.hom = _
      rw [reassoc_of% geomIso_inv_zero W, reassoc_of% hzero', zero_toEllipticCurveGeomIso_hom]
    obtain ⟨C, ⟨hC, heC⟩, -⟩ :=
      existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom e he hzero
    refine ⟨⟨C, hC⟩, ?_⟩
    apply Subtype.ext
    apply Aut.ext
    apply Iso.ext
    apply EllObj.hom_ext
    change W.toEllipticCurveGeomIso.hom ≫ (modelIsoOfChange W ⟨C, hC⟩).hom ≫
      W.toEllipticCurveGeomIso.inv = a.val.asIso.hom.total
    rw [← show e.hom = (modelIsoOfChange W ⟨C, hC⟩).hom from heC]
    change W.toEllipticCurveGeomIso.hom ≫
      (W.toEllipticCurveGeomIso.inv ≫ m ≫ W.toEllipticCurveGeomIso.hom) ≫ W.toEllipticCurveGeomIso.inv = m
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

#print axioms autGroupEquivVerticalAut

end NajmanSupersingular

end

section

open AlgebraicGeometry CategoryTheory Opposite
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular

universe u
variable {K : Type u} [Field K] [IsAlgClosed K]
  (W : WeierstrassCurve K) [W.IsElliptic] {N : ℕ} [NeZero N]

omit [IsAlgClosed K] [NeZero N] in
private theorem level_ne_zero_residueFields (hN : (N : K) ≠ 0) (s : Spec (.of K)) :
    (N : (Spec (.of K)).residueField s) ≠ 0 :=
  (Spec.natCast_residueField_ne_zero_iff s).mpr hN

/-- The geometric points of the open fine moduli scheme represented by a specified elliptic
curve over the given field. -/
noncomputable def gammaOneClassifiedPoints (hN : (N : K) ≠ 0) (hlevel : 4 ≤ N) :=
  Set.range fun α : (ModuliProblem.gammaOne (Spec (.of K)) N).obj (op (weierstrassEllObj W)) ↦
    ((ModuliProblem.gammaOneRepresentableBy
      (hN := level_ne_zero_residueFields hN) hlevel).homEquiv.symm α).base

/-- A fixed elliptic curve contributes the exact-order vector count divided by its
geometric automorphism order. -/
theorem card_gammaOneClassifiedPoints (hN : (N : K) ≠ 0) (hlevel : 4 ≤ N) :
    (Nat.card (gammaOneClassifiedPoints W hN hlevel) : ℚ) =
      (ArithmeticFunction.jordanTotient 2 N : ℚ) / Nat.card W.autGroup := by
  let A := VerticalAut (weierstrassEllObj W)
  let L := (ModuliProblem.gammaOne (Spec (.of K)) N).obj (op (weierstrassEllObj W))
  have : Finite A := Finite.of_equiv W.autGroup (autGroupEquivVerticalAut W)
  have hL : (Nat.card L : ℤ) = ArithmeticFunction.jordanTotient 2 N := by
    change (Nat.card ((ModuliProblem.gammaOne (Spec (.of K)) N).obj (op (weierstrassEllObj W))) : ℤ) = _
    rw [card_gammaOne_of_isSepClosed W N hN, card_exactOrder_eq_jordanTotient (NeZero.ne N)]
  have : Finite L := Nat.finite_of_card_ne_zero (by
    intro h
    have hh := ArithmeticFunction.jordanTotient_pos (k := 2) (by decide) (NeZero.ne N)
    rw [← hL, h, Nat.cast_zero] at hh
    exact (lt_irrefl 0 hh))
  have hcount := card_mul_card_orbits_of_free A L
    (eq_one_of_smul_eq_self_gammaOne (weierstrassEllObj W) N (level_ne_zero_residueFields hN) hlevel)
  have hpoints := Nat.card_congr
    (orbitsEquivClassifiedPoints (weierstrassEllObj W)
      (ModuliProblem.gammaOneRepresentableBy (hN := level_ne_zero_residueFields hN) hlevel))
  change Nat.card (Orbits A L) = Nat.card (gammaOneClassifiedPoints W hN hlevel) at hpoints
  rw [hpoints, ← Nat.card_congr (autGroupEquivVerticalAut W)] at hcount
  apply (eq_div_iff (by exact_mod_cast (Nat.card_pos (α := W.autGroup)).ne')).mpr
  have hγ : (Nat.card L : ℚ) = (ArithmeticFunction.jordanTotient 2 N : ℚ) := by exact_mod_cast hL
  rw [← hγ]
  exact_mod_cast hcount

/-- In characteristic two, the unique supersingular Weierstrass class contributes
`J₂(N) / 24` geometric points of the actual fine moduli scheme. -/
theorem card_binarySupersingularGammaOne [CharP K 2]
    (hN : (N : K) ≠ 0) (hlevel : 4 ≤ N) :
    (Nat.card (gammaOneClassifiedPoints (binarySupersingular K) hN hlevel) : ℚ) =
      (ArithmeticFunction.jordanTotient 2 N : ℚ) / 24 := by
  rw [card_gammaOneClassifiedPoints, card_autGroup_binarySupersingular]
  rfl

omit [IsAlgClosed K] in
private theorem ternary_two_ne_zero [CharP K 3] : (2 : K) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using (not_congr (CharP.cast_eq_zero_iff K 3 2)).mpr (by decide)

local instance [CharP K 3] : NeZero (2 : K) := ⟨ternary_two_ne_zero⟩

/-- In characteristic three, the unique supersingular Weierstrass class contributes
`J₂(N) / 12` geometric points of the actual fine moduli scheme. -/
theorem card_ternarySupersingularGammaOne [CharP K 3]
    (hN : (N : K) ≠ 0) (hlevel : 4 ≤ N) :
    (Nat.card (gammaOneClassifiedPoints (ternarySupersingular K) hN hlevel) : ℚ) =
      (ArithmeticFunction.jordanTotient 2 N : ℚ) / 12 := by
  rw [card_gammaOneClassifiedPoints, card_autGroup_ternarySupersingular]
  rfl

#print axioms card_gammaOneClassifiedPoints
#print axioms card_binarySupersingularGammaOne
#print axioms card_ternarySupersingularGammaOne

end NajmanSupersingular

end

section

/-!
# The level-general Tate coordinate model of the fine open modular curve
-/

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj EllipticCurveGeom WeierstrassCurve

namespace NajmanSupersingular
namespace YOneModel

noncomputable section

universe u

variable (N : ℕ) [NeZero N]

abbrev levelFamily (B : Scheme.{u}) := EllObj.yOne B N

private abbrev tateBase := Spec (.of (ULift.{u} UniversalTate.Ring))

/-- Factorization through the based exact-order locus is equivalent to factorization on the Tate
coordinate component. -/
theorem exists_lift_iff {S B : Scheme.{u}} (f : S ⟶ B ⨯ tateBase.{u}) :
    (∃ l : S ⟶ (levelFamily N B).base, l ≫ (EllObj.yOneι B N).base = f) ↔
      ∃ g : S ⟶ TauCeti.AlgebraicGeometry.UniversalTate.yOne N,
        g ≫ TauCeti.AlgebraicGeometry.UniversalTate.yOneι N = f ≫ prod.snd := by
  let E := (EllObj.universalTate B).curve
  let E' := E.baseChange f
  let hg := E.isPullback_baseChange f
  let u := (E.baseChangeIso f).hom ≫ pullback.fst E.structureMap f
  let v := EllObj.prodCurveProj B UniversalTate.curveGeom.{u}
  let h₀ : E'.zero ≫ u = f ≫ E.zero := by simp [u, E']
  let P := pointsPullback hg h₀ (EllObj.universalTatePoint B)
  have hleft : P.left ≫ (u ≫ v) = (f ≫ prod.snd) ≫ UniversalTate.pointHom.left := by
    have hp := pointsPullback_left_comp hg h₀ (EllObj.universalTatePoint B)
    change P.left ≫ u = _ at hp
    rw [← Category.assoc, hp, Category.assoc]
    change f ≫ ((EllObj.prodCurvePoint B UniversalTate.pointHom).left ≫ v) = _
    rw [EllObj.prodCurvePoint_left_prodCurveProj, Category.assoc]
    rfl
  have hzero : E'.zero ≫ (u ≫ v) = (f ≫ prod.snd) ≫ UniversalTate.curveGeom.zero := by
    rw [← Category.assoc, h₀, Category.assoc]
    change f ≫ ((EllObj.prodCurve B UniversalTate.curveGeom).curve.zero ≫ v) = _
    rw [EllObj.zero_prodCurveProj, Category.assoc]
  have hright := (EllipticCurveGeom.exists_comp_yOneι_eq_iff_of_isPullback
    (hg.paste_horiz (EllObj.isPullback_prodCurveProj B UniversalTate.curveGeom)) hzero hleft N)
  let Q := pointsBaseChangeEquiv hg h₀ P
  have hQ : Q.left = (Over.mk f).hom ≫ (EllObj.universalTatePoint B).left := by
    rw [pointsBaseChangeEquiv_left, pointsPullback_left_comp]
    rfl
  have hiff := E.exists_lift_naiveExactOrderPreimageι_iff N (EllObj.universalTatePoint B) hQ
  rw [← EllObj.yOneι_base] at hiff
  refine hiff.trans ((isOfNaiveExactOrder_pointsBaseChangeEquiv_iff hg h₀).trans ?_)
  rw [hright, isOfNaiveExactOrder_iff_forall_lt]
  simp only [isEmpty_equalizer_one_iff]

abbrev universalY : Scheme.{u} := TauCeti.AlgebraicGeometry.UniversalTate.yOne N
abbrev universalι : universalY.{u} N ⟶ tateBase.{u} := TauCeti.AlgebraicGeometry.UniversalTate.yOneι N

def forgetBase (B : Scheme.{u}) : (levelFamily N B).base ⟶ universalY.{u} N :=
  ((exists_lift_iff N (EllObj.yOneι B N).base).mp ⟨𝟙 _, Category.id_comp _⟩).choose

@[reassoc (attr := simp)]
theorem forgetBase_comp (B : Scheme.{u}) :
    forgetBase N B ≫ universalι N = (EllObj.yOneι B N).base ≫ prod.snd :=
  ((exists_lift_iff N (EllObj.yOneι B N).base).mp ⟨𝟙 _, Category.id_comp _⟩).choose_spec

private theorem exists_productLift (B : Scheme.{u}) :
    ∃ l : B ⨯ universalY.{u} N ⟶ (levelFamily N B).base,
      l ≫ (EllObj.yOneι B N).base = prod.map (𝟙 B) (universalι N) :=
  (exists_lift_iff N _).mpr ⟨prod.snd, by simp⟩

/-- The based open moduli scheme is the product with the universal exact-order locus. -/
def productIso (B : Scheme.{u}) : (levelFamily N B).base ≅ B ⨯ universalY.{u} N where
  hom := prod.lift (levelFamily N B).structureMap (forgetBase N B)
  inv := (exists_productLift N B).choose
  hom_inv_id := by
    rw [← cancel_mono (EllObj.yOneι B N).base, Category.assoc,
      (exists_productLift N B).choose_spec, Category.id_comp]
    apply prod.hom_ext <;> simp
  inv_hom_id := by
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, Category.id_comp, EllObj.yOne_structureMap,
        ← Category.assoc, (exists_productLift N B).choose_spec]
      simp
    · rw [← cancel_mono (universalι N)]
      simp only [Category.assoc, prod.lift_snd_assoc, Category.id_comp, forgetBase_comp]
      rw [← Category.assoc, (exists_productLift N B).choose_spec]
      simp


#print axioms productIso

end
end YOneModel
end NajmanSupersingular

end

section

/-!
# Classifying morphisms into the open modular curve and their Tate parameters
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry EllipticCurveGeom WeierstrassCurve

namespace NajmanSupersingular
namespace YOneModel

noncomputable section

universe u
variable (N : ℕ) [NeZero N]
set_option maxHeartbeats 1600000

/-- A diagram over the universal Tate form identifies the image of a classifying morphism of
elliptic-curve families. -/
theorem forgetBase_eq_of_classifying (hlevel : 4 ≤ N) {B : Scheme.{u}} {A : EllObj B} (f : A ⟶ levelFamily N B)
    (p : A.base ⟶ (universalY.{u} N)) (g : A.curve.carrier ⟶ UniversalTate.curveGeom.{u}.carrier)
    (hg : IsPullback g A.curve.structureMap UniversalTate.curveGeom.structureMap (p ≫ (universalι N)))
    (hz : A.curve.zero ≫ g = (p ≫ (universalι N)) ≫ UniversalTate.curveGeom.zero)
    (hp : (pullbackMarked B f).left ≫ g = (p ≫ (universalι N)) ≫ UniversalTate.pointHom.left) :
    f.base ≫ forgetBase N B = p := by
  let f' := f ≫ EllObj.yOneι B N
  have hMarked : pullbackMarked B f = pointsPullback f'.isPullback
      f'.zero_total (EllObj.universalTatePoint B) :=
    (pointsPullback_comp _ _ _ _ _).symm
  let fg := EllObj.homProdCurveEquiv A f'
  have hcoords : fg.val.1 = (f.base ≫ forgetBase N B) ≫ (universalι N) := by
    rw [EllObj.homProdCurveEquiv_apply_fst, Category.assoc, forgetBase_comp,
      ← Category.assoc]
    rfl
  have hpoint : (pullbackMarked B f).left ≫ fg.val.2 =
      fg.val.1 ≫ UniversalTate.pointHom.left := by
    have h := (EllObj.pointsPullback_prodCurvePoint_eq_iff f' UniversalTate.pointHom
      (pullbackMarked B f)).mp hMarked.symm
    exact h
  have he : A.curve.IsOfNaiveExactOrder (pullbackMarked B f) N :=
    EllObj.isOfNaiveExactOrder_yOnePoint.pointsPullback f.isPullback f.zero_total
  have hN := (isOfNaiveExactOrder_iff_forall_lt.mp he)
  have hv : ∀ n : ℕ, 0 < n → n < N → ∀ s,
      ((pullbackMarked B f) ^ n).left s ≠ A.curve.zero s := fun n hn hn' ↦
    (isEmpty_equalizer_one_iff _).mp (hN.2 n hn hn')
  obtain ⟨c, -, hu⟩ := EllipticCurveGeom.existsUnique_yOne hlevel hN.1 hv
  have h₁ := hu (p, g) ⟨hg, hz, hp⟩
  have h₂ := hu (f.base ≫ forgetBase N B, fg.val.2)
    ⟨hcoords ▸ fg.property.1, hcoords ▸ fg.property.2, hcoords ▸ hpoint⟩
  exact congrArg Prod.fst (h₂.trans h₁.symm)

section Field

variable (k : Type u) [Field k] [DecidableEq k]

abbrev baseField := Spec (.of k)

abbrev curveFamily (W : WeierstrassCurve k) [W.IsElliptic] : EllObj (baseField k) :=
  ⟨baseField k, 𝟙 _, W.toEllipticCurveGeom⟩

def geomPoint (W : WeierstrassCurve k) [W.IsElliptic] (P : W.toAffine.Point) :
    𝟙_ (Over (baseField k)) ⟶ Over.mk W.toEllipticCurveGeom.structureMap :=
  W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd P)

@[reassoc]
private theorem geomPoint_affine_left (W : WeierstrassCurve k) [W.IsElliptic]
    {x y : k} (h : W.toAffine.Nonsingular x y) :
    (geomPoint k W (.some x y h)).left ≫ W.toEllipticCurveGeomIso.hom =
      W.projModelAffinePoint h.1 := by
  suffices hh : (W.projModelPointsEquiv.symm (.some x y h)).val =
      W.projModelAffinePoint h.1 by
    simpa [geomPoint] using hh
  let q : {f : baseField k ⟶ W.projModel // f ≫ W.projModelOver = 𝟙 _} :=
    ⟨W.projModelAffinePoint h.1, by simp⟩
  have he : (W.toProjective.map (RingHom.id k)).Equation ![x, y, 1] :=
    (Projective.equation_some (W' := W.toProjective.map (RingHom.id k)) x y).mpr h.1
  have hq : W.projModelPointsEquiv q = .some x y h := by
    have hi : IsUnit ((![x, y, 1] : Fin 3 → k) (2 : Fin 3)) := by
      change IsUnit (1 : k)
      exact isUnit_one
    have hsec : W.projModelPoint (RingHom.id k) he hi ≫ W.projModelOver = 𝟙 _ := by
      rw [projModelPoint_projModelOver, CommRingCat.ofHom_id, Spec.map_id]
    change W.projModelPointsEquiv ⟨W.projModelPoint (RingHom.id k) he hi, hsec⟩ = _
    rw [projModelPointsEquiv_projModelPoint, Projective.Point.toAffine_some
      ((Projective.nonsingular_some (W' := W.toProjective) x y).mpr h)]
  change (W.projModelPointsEquiv.symm (.some x y h)).val = q.val
  rw [← hq, Equiv.symm_apply_apply]

omit [NeZero N] in
theorem geomPoint_exactOrder {W : WeierstrassCurve k} [W.IsElliptic]
    {P : W.toAffine.Point} (hP : addOrderOf P = N) :
    W.toEllipticCurveGeom.IsOfNaiveExactOrder (geomPoint k W P) N := by
  apply isOfNaiveExactOrder_iff_orderOf_eq.mpr
  exact (W.toEllipticCurveGeomPointsMulEquiv.symm.orderOf_eq _).trans hP

private def standardPoint (p : PointedWeierstrassCurve.tateNormalFormExactOrder k N) :
    baseField k ⟶ (universalY.{u} N) :=
  (TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv k N).symm p

private theorem standardDiagramCore (φ : ULift.{u} UniversalTate.Ring →+* k)
    (W : WeierstrassCurve k) [W.IsElliptic] (hW : UniversalTate.curveULift.map φ = W)
    (hn : W.toAffine.Nonsingular 0 0) :
    ∃ g : W.toEllipticCurveGeom.carrier ⟶ UniversalTate.curveGeom.{u}.carrier,
      IsPullback g W.toEllipticCurveGeom.structureMap UniversalTate.curveGeom.structureMap
        (Spec.map (CommRingCat.ofHom φ)) ∧
      W.toEllipticCurveGeom.zero ≫ g = Spec.map (CommRingCat.ofHom φ) ≫ UniversalTate.curveGeom.zero ∧
      (geomPoint k W (.some 0 0 hn)).left ≫ g =
        Spec.map (CommRingCat.ofHom φ) ≫ UniversalTate.pointHom.left := by
  subst W
  let C := UniversalTate.curveULift
  refine ⟨(toEllipticCurveGeomIso (C.map φ)).hom ≫ C.projModelBaseChange φ ≫
    (toEllipticCurveGeomIso C).inv, isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange C φ,
    zero_toEllipticCurveGeomIso_hom_projModelBaseChange C φ, ?_⟩
  have key : (((C.map φ).projModelPointsEquiv.symm (.some 0 0 hn)).val ≫
      C.projModelBaseChange φ) = Spec.map (CommRingCat.ofHom φ) ≫ UniversalTate.point := by
    rw [projModelPointsEquiv_symm_some_projModelBaseChange, UniversalTate.point_def,
      SpecMap_projModelAffinePoint]
    simp only [map_zero]
    rfl
  simpa [geomPoint, Category.assoc, UniversalTate.pointHom, C] using
    congrArg (fun f ↦ f ≫ (toEllipticCurveGeomIso C).inv) key

private theorem standardPoint_diagram (p : PointedWeierstrassCurve.tateNormalFormExactOrder k N) :
    let W := tateNormalForm p.val.1 p.val.2
    letI : W.IsElliptic :=
      ⟨PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder p.property⟩
    let P := Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero p.val.1 p.property.1)
    ∃ g : W.toEllipticCurveGeom.carrier ⟶ UniversalTate.curveGeom.{u}.carrier,
      IsPullback g W.toEllipticCurveGeom.structureMap UniversalTate.curveGeom.structureMap
        (standardPoint N k p ≫ (universalι N)) ∧
      W.toEllipticCurveGeom.zero ≫ g = (standardPoint N k p ≫ (universalι N)) ≫ UniversalTate.curveGeom.zero ∧
      (geomPoint k W P).left ≫ g = (standardPoint N k p ≫ (universalι N)) ≫ UniversalTate.pointHom.left := by
  dsimp only
  rw [standardPoint, TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv_symm_comp_yOneι]
  let : (tateNormalForm p.val.1 p.val.2).IsElliptic :=
    ⟨PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder p.property⟩
  exact standardDiagramCore k _ _ (UniversalTate.map_liftULift _) _


private theorem exists_geomIso_of_pointed_change
    {W V : WeierstrassCurve k} [W.IsElliptic] [V.IsElliptic]
    {x y x' y' : k} (hP : W.toAffine.Nonsingular x y) (hQ : V.toAffine.Nonsingular x' y')
    (C : VariableChange k)
    (h : C • (⟨W, .some x y hP⟩ : PointedWeierstrassCurve k) = ⟨V, .some x' y' hQ⟩) :
    ∃ e : V.toEllipticCurveGeom.carrier ≅ W.toEllipticCurveGeom.carrier,
      e.hom ≫ W.toEllipticCurveGeom.structureMap = V.toEllipticCurveGeom.structureMap ∧
      V.toEllipticCurveGeom.zero ≫ e.hom = W.toEllipticCurveGeom.zero ∧
      (geomPoint k V (.some x' y' hQ)).left ≫ e.hom = (geomPoint k W (.some x y hP)).left := by
  obtain ⟨hC, hX, hY⟩ := (PointedWeierstrassCurve.smul_mk_some_eq_mk_some_iff C hP hQ).mp h
  let e₀ : V.projModel ≅ W.projModel :=
    eqToIso (congrArg projModel hC.symm) ≪≫ W.projModelVariableChangeIso C
  let e : V.toEllipticCurveGeom.carrier ≅ W.toEllipticCurveGeom.carrier :=
    V.toEllipticCurveGeomIso ≪≫ e₀ ≪≫ W.toEllipticCurveGeomIso.symm
  have hm : e₀.hom ≫ W.projModelOver = V.projModelOver := by
    dsimp only [e₀, Iso.trans_hom, eqToIso.hom]
    rw [Category.assoc, projModelVariableChangeIso_hom_projModelOver]
    exact eqToHom_projModelOver hC.symm
  have hz : V.projModelZero ≫ e₀.hom = W.projModelZero := by
    dsimp only [e₀, Iso.trans_hom, eqToIso.hom]
    have hs := eqToHom_naturality (fun V' : WeierstrassCurve k ↦ V'.projModelZero) hC.symm
    rw [eqToHom_refl, Category.id_comp] at hs
    rw [reassoc_of% hs, projModelZero_projModelVariableChangeIso_hom]
  have hw : W.toEllipticCurveGeomIso.inv ≫ W.toEllipticCurveGeom.structureMap =
      W.projModelOver := by rw [← toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
  have hwz : W.projModelZero ≫ W.toEllipticCurveGeomIso.inv =
      W.toEllipticCurveGeom.zero := by
    rw [← zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨e, ?_, ?_, ?_⟩
  · simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, hw]
    rw [hm, toEllipticCurveGeomIso_hom_projModelOver]
  · simp only [e, Iso.trans_hom, Iso.symm_hom]
    rw [zero_toEllipticCurveGeomIso_hom_assoc, reassoc_of% hz, hwz]
  have hAffine : V.projModelAffinePoint hQ.1 ≫ e₀.hom = W.projModelAffinePoint hP.1 := by
    dsimp only [e₀, Iso.trans_hom, eqToIso.hom]
    rw [← Category.assoc, projModelAffinePoint_eqToHom _ hC.symm,
      projModelAffinePoint_projModelVariableChangeIso_hom, projModelAffinePoint_inj]
    exact ⟨hX, hY⟩
  apply (cancel_mono W.toEllipticCurveGeomIso.hom).mp
  simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [geomPoint_affine_left_assoc, hAffine, geomPoint_affine_left]

/-- The Tate parameters read from the scheme-valued classifying morphism are the
normal-form coefficients of its marked Weierstrass curve. -/
theorem classifiedTateCoefficients (hlevel : 4 ≤ N)
    {W : WeierstrassCurve k} [W.IsElliptic] (P : W.toAffine.Point) (hP : addOrderOf P = N)
    (f : curveFamily k W ⟶ levelFamily N (baseField k))
    (hf : pullbackMarked (baseField k) f = geomPoint k W P) :
    (TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv k N
      (f.base ≫ forgetBase N (baseField k))).val =
      PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W, P⟩ := by
  have h₂ : 2 • P ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by decide : (2 : ℕ) ≠ 0) (by omega)
  have h₃ : 3 • P ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by decide : (3 : ℕ) ≠ 0) (by omega)
  let X : PointedWeierstrassCurve k := ⟨W, P⟩
  have hX : X ∈ PointedWeierstrassCurve.exactOrder k N :=
    (PointedWeierstrassCurve.mem_exactOrder_iff _).mpr ⟨inferInstance, hP⟩
  let t : PointedWeierstrassCurve.tateNormalFormExactOrder k N :=
    ⟨X.tateNormalFormCoeffs, PointedWeierstrassCurve.tateNormalFormCoeffs_mem_tateNormalFormExactOrder hlevel hX⟩
  obtain ⟨hb, C, hc⟩ := PointedWeierstrassCurve.exists_smul_eq_tateNormalForm X h₂ h₃
  let V := tateNormalForm t.val.1 t.val.2
  let : V.IsElliptic := ⟨PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder t.property⟩
  let hQ := nonsingular_tateNormalForm_zero t.val.1 hb
  let Q : V.toAffine.Point := .some 0 0 hQ
  have hk : ∃ e : V.toEllipticCurveGeom.carrier ≅ W.toEllipticCurveGeom.carrier,
      e.hom ≫ W.toEllipticCurveGeom.structureMap = V.toEllipticCurveGeom.structureMap ∧
      V.toEllipticCurveGeom.zero ≫ e.hom = W.toEllipticCurveGeom.zero ∧
      (geomPoint k V Q).left ≫ e.hom = (geomPoint k W P).left := by
    rcases hPaff : P with _ | ⟨x, y, h⟩
    · exact False.elim (h₂ (by rw [hPaff, ← Affine.Point.zero_def, nsmul_zero]))
    · have hleft : C • X = C • (⟨W, .some x y h⟩ : PointedWeierstrassCurve k) :=
        congrArg (fun R : W.toAffine.Point ↦ C • (⟨W, R⟩ : PointedWeierstrassCurve k)) hPaff
      exact exists_geomIso_of_pointed_change k h hQ C (hleft.symm.trans hc)
  obtain ⟨e, he, hz, hp⟩ := hk
  have he' : e.inv ≫ V.toEllipticCurveGeom.structureMap = W.toEllipticCurveGeom.structureMap := by
    rw [← he, Iso.inv_hom_id_assoc]
  have hz' : W.toEllipticCurveGeom.zero ≫ e.inv = V.toEllipticCurveGeom.zero := by
    rw [← hz, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hp' : (geomPoint k W P).left ≫ e.inv = (geomPoint k V Q).left := by
    rw [← hp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨g, hg, hzg, hpg⟩ := standardPoint_diagram N k t
  have hePB : IsPullback e.inv W.toEllipticCurveGeom.structureMap
      V.toEllipticCurveGeom.structureMap (𝟙 (baseField k)) :=
    IsPullback.of_horiz_isIso ⟨by simpa using he'⟩
  have heq : f.base ≫ forgetBase N (baseField k) = standardPoint N k t := by
    apply forgetBase_eq_of_classifying N hlevel f _ (e.inv ≫ g)
    · simpa only [Category.id_comp] using hePB.paste_horiz hg
    · rw [← Category.assoc, hz', hzg]
    · rw [hf, ← Category.assoc, hp']
      exact hpg
  rw [heq, standardPoint, Equiv.apply_symm_apply]

#print axioms classifiedTateCoefficients

end Field

end
end YOneModel
end NajmanSupersingular

end

section

/-!
# Frobenius and diamond agreement on the actual `Y₁(N)` scheme
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry EllipticCurveGeom WeierstrassCurve

namespace NajmanSupersingular
namespace YOneModel

noncomputable section

universe u
variable (N : ℕ) [NeZero N] (k : Type u) [Field k]

abbrev geometricCurve := (levelFamily N (baseField k)).base
abbrev structureMap : geometricCurve N k ⟶ baseField k := (levelFamily N (baseField k)).structureMap

instance : (geometricCurve N k).Over (baseField k) := ⟨structureMap N k⟩

@[reassoc]
theorem productIso_hom_fst :
    (productIso N (baseField k)).hom ≫ prod.fst = structureMap N k :=
  prod.lift_fst _ _

@[reassoc]
theorem productIso_hom_snd :
    (productIso N (baseField k)).hom ≫ prod.snd = forgetBase N (baseField k) :=
  prod.lift_snd _ _

theorem section_ext_of_forgetBase {x y : baseField k ⟶ geometricCurve N k}
    (hx : x ≫ structureMap N k = 𝟙 _) (hy : y ≫ structureMap N k = 𝟙 _)
    (he : x ≫ forgetBase N (baseField k) = y ≫ forgetBase N (baseField k)) : x = y := by
  apply (cancel_mono (productIso N (baseField k)).hom).mp
  apply prod.hom_ext
  · rw [Category.assoc, Category.assoc, productIso_hom_fst, hx, hy]
  · rw [Category.assoc, Category.assoc, productIso_hom_snd, he]

section Frobenius

variable (p : ℕ) [Fact p.Prime] [CharP k p]

private abbrev productScheme := baseField k ⨯ universalY.{u} N

omit [NeZero N] [Fact p.Prime] in
private theorem p_zero_product : (p : Γ(productScheme N k, ⊤)) = 0 :=
  Scheme.natCast_eq_zero_of_hom prod.fst (Scheme.natCast_spec_eq_zero (CommRingCat.of k))

private def absolutePowerProduct (r : ℕ) : productScheme N k ⟶ productScheme N k :=
  (productScheme N k).iterateFrobenius p (p_zero_product N k p) r

private def relativePowerProduct (r : ℕ) : productScheme N k ⟶ productScheme N k :=
  prod.lift prod.fst (absolutePowerProduct N k p r ≫ prod.snd)

/-- The Frobenius power on the open modular curve, with the scalars in the geometric base held fixed. -/
def frobeniusPower (r : ℕ) : geometricCurve N k ⟶ geometricCurve N k :=
  (productIso N (baseField k)).hom ≫ relativePowerProduct N k p r ≫ (productIso N (baseField k)).inv

@[reassoc]
theorem frobeniusPower_over (r : ℕ) :
    frobeniusPower N k p r ≫ structureMap N k = structureMap N k := by
  rw [← productIso_hom_fst]
  simp [frobeniusPower, relativePowerProduct]

instance (r : ℕ) : (frobeniusPower N k p r).IsOver (baseField k) :=
  ⟨frobeniusPower_over N k p r⟩

/-- The Tate coordinate projection of geometric Frobenius. -/
@[reassoc]
theorem frobeniusPower_forgetBase (r : ℕ) :
    frobeniusPower N k p r ≫ forgetBase N (baseField k) =
      (productIso N (baseField k)).hom ≫
        (productScheme N k).iterateFrobenius p (p_zero_product N k p) r ≫ prod.snd := by
  rw [← productIso_hom_snd]
  simp [frobeniusPower, relativePowerProduct, absolutePowerProduct]

private def scalarFrobenius (r : ℕ) : baseField k ⟶ baseField k :=
  Spec.map (CommRingCat.ofHom (iterateFrobenius k p r))

private theorem scalarFrobenius_eq (r : ℕ) :
    scalarFrobenius k p r =
      (baseField k).iterateFrobenius p (Scheme.natCast_spec_eq_zero (CommRingCat.of k)) r :=
  Scheme.Spec_map_iterateFrobenius k r

/-- After forgetting the base section, the Frobenius action on a geometric point is
precomposition with the Frobenius of its residue field. -/
theorem frobeniusPower_point_forgetBase (r : ℕ) (x : baseField k ⟶ geometricCurve N k) :
    (x ≫ frobeniusPower N k p r) ≫ forgetBase N (baseField k) =
      scalarFrobenius k p r ≫ x ≫ forgetBase N (baseField k) := by
  have h := Scheme.iterateFrobenius_naturality (p := p)
    (Scheme.natCast_spec_eq_zero (CommRingCat.of k)) (p_zero_product N k p)
    (x ≫ (productIso N (baseField k)).hom) r
  change _ ≫ (x ≫ (productIso N (baseField k)).hom) =
    (x ≫ (productIso N (baseField k)).hom) ≫ absolutePowerProduct N k p r at h
  rw [← productIso_hom_snd, frobeniusPower, scalarFrobenius_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, relativePowerProduct, prod.lift_snd]
  simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ (prod.snd : productScheme N k ⟶ _)) h.symm

variable [DecidableEq k]

/-- On Tate coordinates, the Frobenius power raises each coefficient to the corresponding
power of the characteristic. -/
theorem frobeniusPower_TateCoordinates (r : ℕ) (x : baseField k ⟶ geometricCurve N k) :
    (TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv k N
      ((x ≫ frobeniusPower N k p r) ≫ forgetBase N (baseField k))).val =
      Prod.map (fun z ↦ z ^ p ^ r) (fun z ↦ z ^ p ^ r)
        (TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv k N
          (x ≫ forgetBase N (baseField k))).val := by
  rw [frobeniusPower_point_forgetBase]
  simp only [TauCeti.AlgebraicGeometry.UniversalTate.coe_yOnePointsEquiv_apply, Category.assoc,
    scalarFrobenius, Spec.preimage_comp, Spec.preimage_map, CommRingCat.hom_comp,
    CommRingCat.hom_ofHom, RingHom.comp_apply, Prod.map_apply, iterateFrobenius_def]

/-- At a point of the actual open modular scheme classified by a supersingular elliptic
curve, second Frobenius agrees with the characteristic diamond automorphism. -/
theorem frobeniusSquared_eq_diamond_at_classifiedPoint
    (hlevel : 4 ≤ N) (hc : p.Coprime N)
    {W : WeierstrassCurve k} [W.IsElliptic] (hss : W.IsSupersingular p)
    (P : W.toAffine.Point) (hP : addOrderOf P = N)
    (f : curveFamily k W ⟶ levelFamily N (baseField k))
    (hf : pullbackMarked (baseField k) f = geomPoint k W P) :
    f.base ≫ frobeniusPower N k p 2 = f.base ≫ (diamondIso (baseField k) hlevel p hc).hom := by
  let d := (diamondFamilyIso (baseField k) hlevel p hc).hom
  have hclass : pullbackMarked (baseField k) (f ≫ d) = geomPoint k W (p • P) := by
    rw [pullbackMarked_comp_diamondFamily, hf, geomPoint, geomPoint, ofAdd_nsmul, map_pow]
  have hP' : addOrderOf (p • P) = N := by
    apply Eq.trans _ hP
    exact Nat.Coprime.addOrderOf_nsmul (by simpa only [hP] using hc.symm)
  have hcoord := classifiedTateCoefficients N k hlevel P hP f hf
  have hcoord' := classifiedTateCoefficients N k hlevel (p • P) hP' (f ≫ d) hclass
  apply section_ext_of_forgetBase N k
  · rw [Category.assoc, frobeniusPower_over]
    exact f.base_structureMap
  · change (f ≫ d).base ≫ structureMap N k = 𝟙 _
    exact (f ≫ d).base_structureMap
  apply (TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv k N).injective
  apply Subtype.ext
  change _ = (TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv k N
    ((f ≫ d).base ≫ forgetBase N (baseField k))).val
  rw [frobeniusPower_TateCoordinates, hcoord, hcoord',
    tateNormalFormCoeffs_secondFrobenius_eq_diamond p W hss P]

/-- The Tate normal form of the elliptic curve represented by a field-valued point. -/
abbrev pointTateCurve (x : baseField k ⟶ geometricCurve N k) : WeierstrassCurve k :=
  let t := TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv k N
    (x ≫ forgetBase N (baseField k))
  tateNormalForm t.val.1 t.val.2

instance pointTateCurve_isElliptic (x : baseField k ⟶ geometricCurve N k) :
    (pointTateCurve N k x).IsElliptic :=
  ⟨PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder
    (TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv k N
      (x ≫ forgetBase N (baseField k))).property⟩

/-- Every based field point of the open modular curve is classified by an elliptic curve in
Tate normal form and its marked origin. -/
theorem exists_classifying_of_fieldPoint (hlevel : 4 ≤ N) (x : baseField k ⟶ geometricCurve N k)
    (hx : x ≫ structureMap N k = 𝟙 _) :
    ∃ (P : (pointTateCurve N k x).toAffine.Point)
      (f : curveFamily k (pointTateCurve N k x) ⟶ levelFamily N (baseField k)),
      addOrderOf P = N ∧ pullbackMarked (baseField k) f = geomPoint k _ P ∧ f.base = x := by
  let t := TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv k N
    (x ≫ forgetBase N (baseField k))
  obtain ⟨hb, h⟩ := PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff.mp t.property
  let W := pointTateCurve N k x
  let P : W.toAffine.Point := .some 0 0 (nonsingular_tateNormalForm_zero t.val.1 hb)
  have hP : addOrderOf P = N := ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp h).2
  have hp := geomPoint_exactOrder N k hP
  obtain ⟨f, hf, -⟩ := EllObj.existsUnique_hom_yOne (B := baseField k)
    (X := curveFamily k W) hlevel hp
  have hMarked : pullbackMarked (baseField k) f = geomPoint k W P :=
    (pointsPullback_comp _ _ _ _ _).symm.trans hf
  refine ⟨P, f, hP, hMarked, ?_⟩
  apply section_ext_of_forgetBase N k f.base_structureMap hx
  apply (TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv k N).injective
  apply Subtype.ext
  rw [classifiedTateCoefficients N k hlevel P hP f hMarked]
  exact PointedWeierstrassCurve.tateNormalFormCoeffs_tateNormalForm t.val.1 hb

/-- The second geometric Frobenius and the characteristic diamond agree at every
supersingular geometric point of the actual `Y₁(N)` scheme. -/
theorem frobeniusSquared_eq_diamond_at_supersingularPoint
    (hlevel : 4 ≤ N) (hc : p.Coprime N)
    (x : baseField k ⟶ geometricCurve N k) (hx : x ≫ structureMap N k = 𝟙 _)
    (hss : (pointTateCurve N k x).IsSupersingular p) :
    x ≫ frobeniusPower N k p 2 = x ≫ (diamondIso (baseField k) hlevel p hc).hom := by
  obtain ⟨P, f, hP, hf, hfx⟩ := exists_classifying_of_fieldPoint N k hlevel x hx
  rw [← hfx]
  exact frobeniusSquared_eq_diamond_at_classifiedPoint N k p hlevel hc hss P hP f hf

#print axioms exists_classifying_of_fieldPoint
#print axioms frobeniusSquared_eq_diamond_at_supersingularPoint

#print axioms frobeniusPower_TateCoordinates
#print axioms frobeniusSquared_eq_diamond_at_classifiedPoint

end Frobenius
end
end YOneModel
end NajmanSupersingular

end

section

/-!
# The base change of the fine open modular curve and Frobenius
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular
namespace YOneModel

noncomputable section

universe u

variable (N : ℕ) [NeZero N] {k k₀ : Type u} [Field k] [Field k₀]
  (g : baseField k ⟶ baseField k₀)

/-- The map between the based fine modular curves induced by the map of base fields. -/
def baseChangeProjection : geometricCurve N k ⟶ geometricCurve N k₀ :=
  (productIso N (baseField k)).hom ≫ prod.map g (𝟙 _) ≫ (productIso N (baseField k₀)).inv

@[reassoc]
theorem baseChangeProjection_over :
    baseChangeProjection N g ≫ structureMap N k₀ = structureMap N k ≫ g := by
  rw [← productIso_hom_fst, ← productIso_hom_fst]
  simp [baseChangeProjection]

@[reassoc]
theorem baseChangeProjection_forgetBase :
    baseChangeProjection N g ≫ forgetBase N (baseField k₀) = forgetBase N (baseField k) := by
  rw [← productIso_hom_snd, ← productIso_hom_snd]
  simp [baseChangeProjection]

@[reassoc]
private theorem productIso_inv_over :
    (productIso N (baseField k)).inv ≫ structureMap N k = prod.fst := by
  rw [← productIso_hom_fst N k, Iso.inv_hom_id_assoc]

@[reassoc]
private theorem productIso_inv_forgetBase :
    (productIso N (baseField k)).inv ≫ forgetBase N (baseField k) = prod.snd := by
  rw [← productIso_hom_snd N k, Iso.inv_hom_id_assoc]

private theorem yOne_hom_ext {T : Scheme.{u}} {f f' : T ⟶ geometricCurve N k}
    (h₁ : f ≫ structureMap N k = f' ≫ structureMap N k)
    (h₂ : f ≫ forgetBase N (baseField k) = f' ≫ forgetBase N (baseField k)) : f = f' := by
  apply (cancel_mono (productIso N (baseField k)).hom).mp
  apply prod.hom_ext
  · simpa only [Category.assoc, productIso_hom_fst] using h₁
  · simpa only [Category.assoc, productIso_hom_snd] using h₂

/-- The based fine open modular curve is the base change of the corresponding curve over
the smaller field. -/
theorem isPullback_baseChangeProjection :
    IsPullback (baseChangeProjection N g) (structureMap N k) (structureMap N k₀) g := by
  refine IsPullback.of_isLimit' ⟨baseChangeProjection_over N g⟩ <|
    PullbackCone.IsLimit.mk _ (fun s ↦
      prod.lift s.snd (s.fst ≫ forgetBase N (baseField k₀)) ≫ (productIso N (baseField k)).inv)
      ?_ ?_ ?_
  · intro s
    apply yOne_hom_ext N
    · simp only [Category.assoc, baseChangeProjection_over, productIso_inv_over_assoc,
        prod.lift_fst_assoc]
      exact s.condition.symm
    · simp only [Category.assoc, baseChangeProjection_forgetBase, productIso_inv_forgetBase, prod.lift_snd]
  · intro s
    simp only [Category.assoc, productIso_inv_over, prod.lift_fst]
  · intro s b hb₁ hb₂
    apply yOne_hom_ext N
    · simp only [hb₂, Category.assoc, productIso_inv_over, prod.lift_fst]
    · have hb := congrArg (fun x ↦ x ≫ forgetBase N (baseField k₀)) hb₁
      simpa only [Category.assoc, baseChangeProjection_forgetBase, productIso_inv_forgetBase,
        prod.lift_snd] using hb


section Frobenius

variable (p : ℕ) [Fact p.Prime] [CharP k p] [CharP k₀ p]

private abbrev productCurve (K : Type u) [Field K] := baseField K ⨯ universalY.{u} N

omit [NeZero N] [Fact p.Prime] in
private theorem p_zero_on_product (K : Type u) [Field K] [CharP K p] :
    (p : Γ(productCurve N K, ⊤)) = 0 :=
  Scheme.natCast_eq_zero_of_hom prod.fst (Scheme.natCast_spec_eq_zero (CommRingCat.of K))

/-- The Frobenius power commutes with extension of the base field. -/
theorem frobeniusPower_comp_baseChangeProjection (r : ℕ) :
    frobeniusPower N k p r ≫ baseChangeProjection N g =
      baseChangeProjection N g ≫ frobeniusPower N k₀ p r := by
  apply yOne_hom_ext N
  · simp only [Category.assoc, baseChangeProjection_over, frobeniusPower_over_assoc,
      frobeniusPower_over]
  · have h := Scheme.iterateFrobenius_naturality (p := p)
      (p_zero_on_product N p k) (p_zero_on_product N p k₀)
      (prod.map g (𝟙 (universalY.{u} N))) r
    rw [Category.assoc, baseChangeProjection_forgetBase]
    rw [Category.assoc, frobeniusPower_forgetBase, frobeniusPower_forgetBase]
    simp only [baseChangeProjection, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← reassoc_of% h, prod.map_snd, Category.comp_id]

/-- When the base is the field with `p` elements, its geometric Frobenius power is
the absolute Frobenius power of the finite-field curve. -/
theorem frobeniusPower_eq_absolute_of_primeCard (hcard : Nat.card k₀ = p) (r : ℕ) :
    frobeniusPower N k₀ p r = (geometricCurve N k₀).iterateFrobenius p
      (Scheme.natCast_eq_zero_of_hom (structureMap N k₀)
        (Scheme.natCast_spec_eq_zero (CommRingCat.of k₀))) r := by
  have hb' := Scheme.iterateFrobenius_spec_eq_id k₀ 1 (by simpa using hcard : Nat.card k₀ = p ^ 1)
  have hb₁ : (baseField k₀).frobenius p (Scheme.natCast_spec_eq_zero (CommRingCat.of k₀)) = 𝟙 _ := by
    simpa only [Scheme.iterateFrobenius_one] using hb'
  have hb : (baseField k₀).iterateFrobenius p (Scheme.natCast_spec_eq_zero (CommRingCat.of k₀)) r = 𝟙 _ := by
    induction r with
    | zero => simp
    | succ r ih => rw [Scheme.iterateFrobenius_succ, hb₁, Category.comp_id, ih]
  have h := Scheme.iterateFrobenius_naturality (p := p)
    (Scheme.natCast_eq_zero_of_hom (structureMap N k₀) (Scheme.natCast_spec_eq_zero (CommRingCat.of k₀)))
    (p_zero_on_product N p k₀) (productIso N (baseField k₀)).hom r
  apply yOne_hom_ext N
  · rw [frobeniusPower_over,
      Scheme.iterateFrobenius_naturality (p := p)
        (Scheme.natCast_eq_zero_of_hom (structureMap N k₀)
          (Scheme.natCast_spec_eq_zero (CommRingCat.of k₀)))
        (Scheme.natCast_spec_eq_zero (CommRingCat.of k₀)) (structureMap N k₀) r,
      hb, Category.comp_id]
  · rw [frobeniusPower_forgetBase, ← productIso_hom_snd, ← reassoc_of% h]

/-- The endomorphism used for the agreement theorem is precisely the base-changed
Frobenius power from the model over the prime field. -/
theorem frobeniusPower_isBaseChange_of_primeCard (hcard : Nat.card k₀ = p) (r : ℕ) :
    (frobeniusPower N k p r) ≫ baseChangeProjection N g =
      baseChangeProjection N g ≫ (geometricCurve N k₀).iterateFrobenius p
        (Scheme.natCast_eq_zero_of_hom (structureMap N k₀)
          (Scheme.natCast_spec_eq_zero (CommRingCat.of k₀))) r := by
  rw [frobeniusPower_comp_baseChangeProjection, frobeniusPower_eq_absolute_of_primeCard N p hcard]

#print axioms isPullback_baseChangeProjection
#print axioms frobeniusPower_isBaseChange_of_primeCard

end Frobenius
end
end YOneModel
end NajmanSupersingular

end

section

/-!
# The actual second Frobenius of a fine open modular curve has degree p²
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular
namespace YOneModel

noncomputable section

universe u
variable (N : ℕ) [NeZero N] (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
  [PerfectField k]

variable {k₀ : Type u} [Field k₀] [CharP k₀ p] (g : baseField k ⟶ baseField k₀)
  (hcard : Nat.card k₀ = p ^ 1)

private abbrev modelIso :
    geometricCurve N k ≅ pullback (structureMap N k₀) g :=
  (isPullback_baseChangeProjection N g).isoPullback

omit [PerfectField k] in
private theorem frobeniusPower_eq_geometricFrob :
    frobeniusPower N k p 1 ≫ (modelIso N k g).hom =
      (modelIso N k g).hom ≫ geometricFrob p (structureMap N k₀)
        g hcard := by
  apply pullback.hom_ext
  · have h₁ : (modelIso N k g).hom ≫ pullback.fst _ _ = baseChangeProjection N g :=
      (isPullback_baseChangeProjection N g).isoPullback_hom_fst
    have h₂ : geometricFrob p (structureMap N k₀)
        g hcard ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ Scheme.qPowerFrobenius k₀
        (structureMap N k₀) 1 hcard := by
      rw [geometricFrob_eq_baseChange]
      simp only [Over.pullback_map_left, Over.homMk_left]
      change pullback.lift (pullback.fst (structureMap N k₀) g ≫ _) (pullback.snd (structureMap N k₀) g) _ ≫
        pullback.fst (structureMap N k₀) g = _
      exact pullback.lift_fst _ _ _
    simp only [Category.assoc, h₁, h₂, reassoc_of% h₁]
    rw [Scheme.qPowerFrobenius_eq_iterated]
    exact frobeniusPower_isBaseChange_of_primeCard N g p (by simpa using hcard) 1
  · have h₁ : (modelIso N k g).hom ≫ pullback.snd _ _ = structureMap N k :=
      (isPullback_baseChangeProjection N g).isoPullback_hom_snd
    have h₂ : geometricFrob p (structureMap N k₀)
        g hcard ≫ pullback.snd _ _ = pullback.snd _ _ :=
      (show (geometricFrob p (structureMap N k₀) g
        hcard).IsOver (baseField k) from inferInstance).comp_over
    simp only [Category.assoc, h₁, h₂, frobeniusPower_over]

include g hcard in
omit [PerfectField k] in
private theorem frobeniusPower_two_eq_comp :
    frobeniusPower N k p 2 = frobeniusPower N k p 1 ≫ frobeniusPower N k p 1 := by
  have h₁ := frobeniusPower_isBaseChange_of_primeCard N g p
    (by simpa using hcard) 1
  have h₂ := frobeniusPower_isBaseChange_of_primeCard N g p
    (by simpa using hcard) 2
  apply (cancel_mono (modelIso N k g).hom).mp
  apply pullback.hom_ext
  · have h₃ := (isPullback_baseChangeProjection N g).isoPullback_hom_fst
    simp only [Category.assoc, h₃, h₂]
    rw [show (2 : ℕ) = 1 + 1 by decide, Scheme.iterateFrobenius_add]
    simp only [← Category.assoc, h₁]
  · have h₃ := (isPullback_baseChangeProjection N g).isoPullback_hom_snd
    simp only [Category.assoc, h₃, frobeniusPower_over]

omit [PerfectField k] in
private theorem frobeniusPower_two_conj :
    frobeniusPower N k p 2 =
      (modelIso N k g).hom ≫
        geometricFrob p (structureMap N k₀) g hcard ≫
        geometricFrob p (structureMap N k₀) g hcard ≫ (modelIso N k g).inv := by
  have hc := frobeniusPower_eq_geometricFrob N k p g hcard
  apply (cancel_mono (modelIso N k g).hom).mp
  rw [frobeniusPower_two_eq_comp N k p g hcard]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hc, ← reassoc_of% hc]

variable [IsIntegral (geometricCurve N k)]

include g hcard in
/-- The actual second Frobenius of an integral open modular curve is dominant. -/
theorem isDominant_frobeniusPower_two : IsDominant (frobeniusPower N k p 2) := by
  have := IsIntegral.of_isIso (modelIso N k g).hom
  rw [frobeniusPower_two_conj N k p g hcard]
  infer_instance

private theorem degree_iso {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (e : X ⟶ Y) [IsIso e] : e.toRationalMap.topologicalDegree = 1 := by
  rw [Scheme.RationalMap.topologicalDegree_def, Scheme.Hom.functionFieldMap_toRationalMap]
  have h : e.functionFieldMap.hom.fieldRange = ⊤ := by
    rw [RingHom.fieldRange_eq_top_iff]
    exact e.functionFieldEquiv.surjective
  rw [h, ← Subfield.relfinrank_top_right, Subfield.relfinrank_top_left]

include g hcard in
/-- The actual second Frobenius of an integral affine open modular curve has degree `p²`. -/
theorem frobeniusPower_two_degree [IsAffine (geometricCurve N k)]
    [IsDominant (frobeniusPower N k p 2)] (hX : IsFunctionField k (geometricCurve N k).functionField) :
    Module.finrank ((frobeniusPower N k p 2).functionFieldAlgHom k).fieldRange
      (geometricCurve N k).functionField = p ^ 2 := by
  let e := modelIso N k g
  let G := geometricFrob p (structureMap N k₀) g hcard
  have : IsIntegral (pullback (structureMap N k₀) g) := IsIntegral.of_isIso e.hom
  have : IsAffine (pullback (structureMap N k₀) g) := (IsAffine.iff_of_isIso e.inv).mpr inferInstance
  have : e.hom.IsOver (baseField k) :=
    ⟨(isPullback_baseChangeProjection N g).isoPullback_hom_snd⟩
  let fe := AlgEquiv.ofRingEquiv (f := e.hom.functionFieldEquiv)
    (e.hom.functionFieldMap_algebraMap k)
  have := hX.essFiniteType
  have := Algebra.EssFiniteType.of_surjective fe.symm.toAlgHom fe.symm.surjective
  have hP : IsFunctionField k (pullback (structureMap N k₀) g).functionField :=
    isFunctionField_iff_trdeg_eq_one.mpr (fe.trdeg_eq.trans hX.trdeg_eq_one)
  have heq : frobeniusPower N k p 2 = e.hom ≫ (G ≫ G) ≫ e.inv := by
    rw [frobeniusPower_two_conj N k p g hcard, Category.assoc]
  have toRationalMap_congr {X Y : Scheme.{u}} (f f' : X ⟶ Y) (hf : f = f') :
      f.toRationalMap = f'.toRationalMap := by subst f'; rfl
  have hdeg : (frobeniusPower N k p 2).toRationalMap.topologicalDegree = p ^ 2 := by
    rw [Scheme.RationalMap.topologicalDegree_congr (toRationalMap_congr _ _ heq),
      Scheme.Hom.topologicalDegree_comp, Scheme.Hom.topologicalDegree_comp,
      degree_iso e.hom, degree_iso e.inv, one_mul, mul_one,
      Scheme.RationalMap.topologicalDegree_def, Scheme.Hom.functionFieldMap_toRationalMap]
    exact geometricFrobSquared_degree p (structureMap N k₀) g hcard hP
  rw [Scheme.RationalMap.topologicalDegree_def, Scheme.Hom.functionFieldMap_toRationalMap] at hdeg
  exact hdeg

#print axioms isDominant_frobeniusPower_two
#print axioms frobeniusPower_two_degree

#print axioms frobeniusPower_eq_geometricFrob
#print axioms frobeniusPower_two_eq_comp

end
end YOneModel
end NajmanSupersingular

end

section

/-!
# The characteristic-two and characteristic-three gonality bounds on the integral fine model
-/

open AlgebraicGeometry CategoryTheory Opposite MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular
namespace YOneModel

noncomputable section

universe u
variable {k : Type u} [Field k] {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem level_ne_zero_at_points (hN : (N : k) ≠ 0) (s : baseField k) :
    (N : (baseField k).residueField s) ≠ 0 :=
  (Spec.natCast_residueField_ne_zero_iff s).mpr hN

private def sectionPointEmbedding [SmoothOfRelativeDimension 1 (structureMap N k)] :
    {x : baseField k ⟶ geometricCurve N k // x ≫ structureMap N k = 𝟙 _} ↪
      CodimensionOnePoint (geometricCurve N k) where
  toFun x := ⟨x.val (IsLocalRing.closedPoint k),
    coheight_eq_of_isClosed_of_smoothOfRelativeDimension (structureMap N k)
      (isClosed_singleton_of_section x.property)⟩
  inj' := by
    intro x y h
    apply Subtype.ext
    have : IsIso ((structureMap N k).residueFieldMap (x.val (IsLocalRing.closedPoint k))) :=
      isIso_residueFieldMap_of_section x.property _
    exact hom_ext_of_isIso_residueFieldMap (f := structureMap N k)
      (x.property.trans y.property.symm) (congrArg Subtype.val h)

variable [IsAlgClosed k] [IsIntegral (geometricCurve N k)]

omit [IsAlgClosed k] [IsIntegral (geometricCurve N k)] in
theorem section_of_mem_gammaOneClassifiedPoints
    (W : WeierstrassCurve k) [W.IsElliptic] (hN : (N : k) ≠ 0) (hlevel : 4 ≤ N)
    (x : gammaOneClassifiedPoints W hN hlevel) :
    x.val ≫ structureMap N k = 𝟙 _ := by
  obtain ⟨α, hα⟩ := x.property
  rw [← hα]
  exact ((ModuliProblem.gammaOneRepresentableBy
    (hN := level_ne_zero_at_points hN) hlevel).homEquiv.symm α).base_structureMap

variable (p : ℕ) [Fact p.Prime] [CharP k p]

omit [IsAlgClosed k] [IsIntegral (geometricCurve N k)] in
theorem agreement_of_mem_gammaOneClassifiedPoints
    (W : WeierstrassCurve k) [W.IsElliptic] (hss : W.IsSupersingular p)
    (hN : (N : k) ≠ 0) (hlevel : 4 ≤ N) (hc : p.Coprime N)
    (x : gammaOneClassifiedPoints W hN hlevel) :
    x.val ≫ frobeniusPower N k p 2 = x.val ≫ (diamondIso (baseField k) hlevel p hc).hom := by
  classical
  obtain ⟨α, hα⟩ := x.property
  let e : (weierstrassEllObj W ⟶ levelFamily N (baseField k)) ≃
      (ModuliProblem.gammaOne (baseField k) N).obj (op (weierstrassEllObj W)) :=
    (ModuliProblem.gammaOneRepresentableBy (hN := level_ne_zero_at_points hN) hlevel).homEquiv
  let f := e.symm α
  let P := gammaOneEquivExactOrder W N hN α
  have hf : pullbackMarked (baseField k) f = geomPoint k W P.val := by
    have h := ModuliProblem.gammaOneEquiv_gammaOneRepresentableBy_homEquiv
      (hN := level_ne_zero_at_points hN) hlevel f
    change (ModuliProblem.gammaOneEquiv (weierstrassEllObj W) (e f)).val = _ at h
    rw [show e f = α from e.apply_symm_apply α] at h
    exact (EllipticCurveGeom.pointsPullback_comp _ _ _ _ _).symm.trans
      (h.symm.trans (by
        change _ = W.toEllipticCurveGeomPointsMulEquiv.symm
          (W.toEllipticCurveGeomPointsMulEquiv _)
        exact (W.toEllipticCurveGeomPointsMulEquiv.symm_apply_apply _).symm))
  rw [← hα]
  exact frobeniusSquared_eq_diamond_at_classifiedPoint N k p hlevel hc hss P.val P.property f hf

variable {k₀ : Type u} [Field k₀] [CharP k₀ p]

/-- Count a finite family of distinct sections on the geometric modular curve where squared
Frobenius agrees with the same diamond operator. This allows contributions from several j-values. -/
theorem card_gammaOneAgreement_le_mul_gonality
    (g : baseField k ⟶ baseField k₀) (hcard : Nat.card k₀ = p ^ 1)
    (hN : (N : k) ≠ 0) (hlevel : 4 ≤ N) (hc : p.Coprime N)
    {I : Type*} [Finite I] (x : I ↪ (baseField k ⟶ geometricCurve N k))
    (hOver : ∀ t, x t ≫ structureMap N k = 𝟙 _)
    (agree : ∀ t, x t ≫ frobeniusPower N k p 2 =
      x t ≫ (diamondIso (baseField k) hlevel p hc).hom) :
    Nat.card I ≤ (p ^ 2 + 1) * gonality k (geometricCurve N k).functionField := by
  classical
  have : IsAffine (geometricCurve N k) :=
    EllObj.isAffine_yOne_base (baseField k) N (level_ne_zero_at_points hN)
  have : SmoothOfRelativeDimension 1 (structureMap N k) :=
    EllObj.smoothOfRelativeDimension_one_yOne_structureMap (baseField k) N
      (level_ne_zero_at_points hN) hlevel
  have : SmoothOfRelativeDimension 1 (geometricCurve N k ↘ baseField k) := inferInstanceAs
    (SmoothOfRelativeDimension 1 (structureMap N k))
  have : Smooth (geometricCurve N k ↘ baseField k) :=
    SmoothOfRelativeDimension.smooth 1 (geometricCurve N k ↘ baseField k)
  have (y : CodimensionOnePoint (geometricCurve N k)) :
      IsDiscreteValuationRing ((geometricCurve N k).presheaf.stalk (y : geometricCurve N k)) :=
    isDiscreteValuationRing_stalk_of_smooth k y
  have hK : IsFunctionField k (geometricCurve N k).functionField :=
    (isFunctionField_functionField_iff k).mpr
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension (geometricCurve N k ↘ baseField k))
  let F := frobeniusPower N k p 2
  let D := diamondIso (baseField k) hlevel p hc
  have : IsDominant F := isDominant_frobeniusPower_two N k p g hcard
  have : D.hom.IsOver (baseField k) :=
    ⟨(diamondFamilyIso (baseField k) hlevel p hc).hom.base_structureMap⟩
  let J : I ↪ CodimensionOnePoint (geometricCurve N k) :=
    ⟨fun t ↦ sectionPointEmbedding ⟨x t, hOver t⟩,
      fun _ _ h ↦ x.injective (congrArg Subtype.val (sectionPointEmbedding.injective h))⟩
  let image (t : I) : CodimensionOnePoint (geometricCurve N k) :=
    sectionPointEmbedding ⟨x t ≫ F, by
      change (x t ≫ frobeniusPower N k p 2) ≫ structureMap N k = 𝟙 _
      rw [Category.assoc, frobeniusPower_over, hOver]⟩
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card]
  refine card_le_mul_gonality_of_scheme_agreement (geometricCurve N k) hK (p ^ 2)
    (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by decide)) F D
    (frobeniusPower_two_degree N k p g hcard hK) J image image (fun _ ↦ rfl) ?_ rfl
  intro t
  exact congrArg (fun z : baseField k ⟶ geometricCurve N k ↦ z (IsLocalRing.closedPoint k))
    (agree t).symm

/-- A single actual supersingular isomorphism class contributes its full share to the
lower bound on the integral, fine open modular curve. -/
theorem card_gammaOneClassifiedPoints_le_mul_gonality
    (g : baseField k ⟶ baseField k₀) (hcard : Nat.card k₀ = p ^ 1)
    (W : WeierstrassCurve k) [W.IsElliptic] (hss : W.IsSupersingular p)
    (hN : (N : k) ≠ 0) (hlevel : 4 ≤ N) (hc : p.Coprime N)
    [Finite (gammaOneClassifiedPoints W hN hlevel)] :
    Nat.card (gammaOneClassifiedPoints W hN hlevel) ≤
      (p ^ 2 + 1) * gonality k (geometricCurve N k).functionField := by
  exact card_gammaOneAgreement_le_mul_gonality p g hcard hN hlevel hc
    ⟨Subtype.val, Subtype.val_injective⟩ (section_of_mem_gammaOneClassifiedPoints W hN hlevel)
    (agreement_of_mem_gammaOneClassifiedPoints p W hss hN hlevel hc)

private theorem card_bound_from_single_class
    (g : baseField k ⟶ baseField k₀) (hcard : Nat.card k₀ = p ^ 1)
    (W : WeierstrassCurve k) [W.IsElliptic] (hss : W.IsSupersingular p)
    (hN : (N : k) ≠ 0) (hlevel : 4 ≤ N) (hc : p.Coprime N)
    (m : ℚ) (hm : 0 < m)
    (hcount : (Nat.card (gammaOneClassifiedPoints W hN hlevel) : ℚ) =
      (ArithmeticFunction.jordanTotient 2 N : ℚ) / m) :
    (ArithmeticFunction.jordanTotient 2 N : ℚ) / (m * ((p : ℚ) ^ 2 + 1)) ≤
      (gonality k (geometricCurve N k).functionField : ℚ) := by
  have hpos : (0 : ℚ) < (Nat.card (gammaOneClassifiedPoints W hN hlevel) : ℚ) := by
    have h := ArithmeticFunction.jordanTotient_pos (k := 2) (by decide) (NeZero.ne N)
    rw [hcount]
    exact div_pos (by exact_mod_cast h) hm
  have : Finite (gammaOneClassifiedPoints W hN hlevel) :=
    Nat.finite_of_card_ne_zero (fun h ↦ hpos.ne' (by simp [h]))
  have hb := card_gammaOneClassifiedPoints_le_mul_gonality p g hcard W hss hN hlevel hc
  have hq : (Nat.card (gammaOneClassifiedPoints W hN hlevel) : ℚ) ≤
      ((p : ℚ) ^ 2 + 1) * gonality k (geometricCurve N k).functionField := by exact_mod_cast hb
  rw [hcount] at hq
  rw [div_mul_eq_div_div, div_le_iff₀ (by positivity : (0 : ℚ) < (p : ℚ) ^ 2 + 1), mul_comm]
  exact hq

section SmallCharacteristic

variable {K : Type} [Field K] [IsAlgClosed K] [IsIntegral (geometricCurve N K)]

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The characteristic-two part of Corollary 3.3 for the integral Y₁(N) model. -/
theorem jordanTotient_div_120_le_gonality_char_two
    [CharP K 2] (hlevel : 4 ≤ N) (hc : Nat.Coprime 2 N) :
    (ArithmeticFunction.jordanTotient 2 N : ℚ) / 120 ≤
      (gonality K (geometricCurve N K).functionField : ℚ) := by
  have hN : (N : K) ≠ 0 :=
    (not_congr (CharP.cast_eq_zero_iff K 2 N)).mpr (Nat.prime_two.coprime_iff_not_dvd.mp hc)
  let g : baseField K ⟶ baseField (ZMod 2) := Spec.map (CommRingCat.ofHom (ZMod.castHom (dvd_refl 2) K))
  have hcard : Nat.card (ZMod 2) = 2 ^ 1 := by rw [Nat.card_eq_fintype_card, ZMod.card, pow_one]
  simpa only [Nat.cast_ofNat, show (24 : ℚ) * ((2 : ℚ) ^ 2 + 1) = 120 by norm_num] using
    card_bound_from_single_class 2 g hcard (binarySupersingular K)
      (binarySupersingular_isSupersingular K) hN hlevel hc 24 (by norm_num)
      (card_binarySupersingularGammaOne hN hlevel)

omit [IsAlgClosed K] in
private theorem two_ne_zero_of_char_three [CharP K 3] : (2 : K) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using (not_congr (CharP.cast_eq_zero_iff K 3 2)).mpr (by decide)

local instance [CharP K 3] : NeZero (2 : K) := ⟨two_ne_zero_of_char_three⟩

/-- The characteristic-three part of Corollary 3.3 for the integral Y₁(N) model. -/
theorem jordanTotient_div_120_le_gonality_char_three
    [CharP K 3] (hlevel : 4 ≤ N) (hc : Nat.Coprime 3 N) :
    (ArithmeticFunction.jordanTotient 2 N : ℚ) / 120 ≤
      (gonality K (geometricCurve N K).functionField : ℚ) := by
  have hN : (N : K) ≠ 0 :=
    (not_congr (CharP.cast_eq_zero_iff K 3 N)).mpr (Nat.prime_three.coprime_iff_not_dvd.mp hc)
  let g : baseField K ⟶ baseField (ZMod 3) := Spec.map (CommRingCat.ofHom (ZMod.castHom (dvd_refl 3) K))
  have hcard : Nat.card (ZMod 3) = 3 ^ 1 := by rw [Nat.card_eq_fintype_card, ZMod.card, pow_one]
  simpa only [Nat.cast_ofNat, show (12 : ℚ) * ((3 : ℚ) ^ 2 + 1) = 120 by norm_num] using
    card_bound_from_single_class 3 g hcard (ternarySupersingular K)
      (ternarySupersingular_isSupersingular K) hN hlevel hc 12 (by norm_num)
      (card_ternarySupersingularGammaOne hN hlevel)

end SmallCharacteristic

#print axioms jordanTotient_div_120_le_gonality_char_two
#print axioms jordanTotient_div_120_le_gonality_char_three

#print axioms card_gammaOneClassifiedPoints_le_mul_gonality

end
end YOneModel
end NajmanSupersingular

end

section

open AlgebraicGeometry CategoryTheory Opposite
open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace NajmanSupersingular

/-- The actual level-`Γ₁(N)` fiber has the cardinality given by the Euler product in the paper. -/
theorem card_gammaOne_eq_eulerProduct {K : Type*} [Field K] [IsSepClosed K]
    (W : WeierstrassCurve K) [W.IsElliptic] {N : ℕ} (hN : (N : K) ≠ 0) :
    (Nat.card ((ModuliProblem.gammaOne (Spec (.of K)) N).obj (op (weierstrassEllObj W))) : ℚ) =
      (N : ℚ) ^ 2 * ∏ p ∈ N.primeFactors, (1 - ((p : ℚ) ^ 2)⁻¹) := by
  rw [card_gammaOne_of_isSepClosed W N hN,
    card_exactOrder_eq_eulerProduct (fun h ↦ hN (by simp [h]))]

#print axioms card_gammaOne_eq_eulerProduct

end NajmanSupersingular

end
