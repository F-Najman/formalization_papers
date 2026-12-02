import Theorem13a
import IgusaTameActionJoint
import IgusaTameActionPairing

/-! # Supersingular orbits for full-determinant subgroups -/

open AlgebraicGeometry CategoryTheory IgusaPrincipalMass IgusaFullLevelUniversal
open IgusaTameAction
open scoped MatrixGroups

namespace Theorem13
noncomputable section

/-- A full-determinant subgroup has the same coset index on one Weil pairing fibre. -/
theorem index_comap_toGL {N : ℕ} (G : Subgroup (GL (Fin 2) (ZMod N)))
    (hdet : G.map Matrix.GeneralLinearGroup.det = ⊤) :
    (G.comap Matrix.SpecialLinearGroup.toGL).index = G.index := by
  let f := (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod N) →* GL (Fin 2) (ZMod N))
  have key (x y : SL(2, ZMod N)) :
      QuotientGroup.leftRel (G.comap f) x y ↔ QuotientGroup.leftRel G (f x) (f y) := by
    simp [QuotientGroup.leftRel_apply, Subgroup.mem_comap]
  refine Nat.card_congr (Equiv.ofBijective (Quotient.map' f fun x y ↦ (key x y).mp) ⟨?_, ?_⟩)
  · simp_rw [← Quotient.eq''] at key
    exact Quotient.ind' fun x ↦ Quotient.ind' fun y ↦ (key x y).mpr
  · refine Quotient.ind' fun x ↦ ?_
    have hx : Matrix.GeneralLinearGroup.det x ∈ G.map Matrix.GeneralLinearGroup.det := by
      rw [hdet]; trivial
    obtain ⟨y, hy, he⟩ := hx
    have hz : x * y⁻¹ ∈ f.range := by
      rw [show f.range = _ from Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
      simp [MonoidHom.mem_ker, he]
    obtain ⟨z, hz⟩ := hz
    refine ⟨Quotient.mk'' z, Quotient.sound' ?_⟩
    simpa [QuotientGroup.leftRel_apply, hz] using hy

variable {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K] {N p : ℕ} [NeZero N]
variable (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) (ζ : Additive (rootsOfUnity N K))
variable (G : Subgroup (GL (Fin 2) (ZMod N)))

private abbrev H := G.comap Matrix.SpecialLinearGroup.toGL
private abbrev S := SupersingularPoints K p N hN ζ

/-- The determinant-one part of G acts on actual supersingular sections with prescribed pairing. -/
@[instance_reducible] def orientedSectionAction : MulAction (H G) (S (p := p) hN ζ) where
  smul g x := ⟨x.val ≫ (schemeIso hN hlevel (Matrix.SpecialLinearGroup.toGL g.val⁻¹)).hom, by
    obtain ⟨s, a, ha⟩ := x.property
    refine ⟨s, ⟨changeMark (Matrix.SpecialLinearGroup.toGL g.val⁻¹) a.val, ?_⟩, ?_⟩
    · exact (pairing_changeMark_sl s.equation hN g.val⁻¹ a.val).trans a.property
    · exact (classify_changeMark hN hlevel _ _).trans (congrArg (· ≫ _) ha)⟩
  one_smul x := by
    apply Subtype.ext
    change x.val ≫ (schemeIso hN hlevel (Matrix.SpecialLinearGroup.toGL (1 : SL(2, ZMod N))⁻¹)).hom = x.val
    simp
  mul_smul g h x := by
    apply Subtype.ext
    change x.val ≫ (schemeIso hN hlevel (Matrix.SpecialLinearGroup.toGL (g.val * h.val)⁻¹)).hom =
      (x.val ≫ (schemeIso hN hlevel (Matrix.SpecialLinearGroup.toGL h.val⁻¹)).hom) ≫ _
    simp [schemeIso_mul, Category.assoc]

/-- Change-of-basis orbits of supersingular geometric sections in one Weil pairing fibre. -/
abbrev SupersingularGOrbits :=
  @NajmanSupersingular.Orbits (H G) (S (p := p) hN ζ) _ (orientedSectionAction hN hlevel ζ G)

theorem index_le_card_supersingularGOrbits [CharP K p] (hp : p.Prime)
    (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) (hsgn : (-1 : GL (Fin 2) (ZMod N)) ∈ G)
    (hdet : G.map Matrix.GeneralLinearGroup.det = ⊤) :
    ((p : ℚ)-1) * G.index / 12 ≤ (Nat.card (SupersingularGOrbits (p := p) hN hlevel ζ G) : ℚ) := by
  let _ := orientedSectionAction (p := p) hN hlevel ζ G
  have hc := card_supersingularPoints hp hlevel hN ζ hζ
  have hsl := IgusaGonality.two_mul_principalIndex_eq_card_SL hlevel
  have hD : 0 < IgusaGonality.principalIndex N := by
    have : 0 < Nat.card SL(2, ZMod N) := Nat.card_pos
    omega
  have hpQ : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hpos : 0 < (Nat.card (S (p := p) hN ζ) : ℚ) := by rw [hc]; positivity
  have : Finite (S (p := p) hN ζ) := Nat.finite_of_card_ne_zero (fun e ↦ by
    rw [e, Nat.cast_zero] at hpos; exact hpos.false)
  let a : H G := ⟨-1, by change Matrix.SpecialLinearGroup.toGL (-1 : SL(2, ZMod N)) ∈ G; simpa using hsgn⟩
  have ha : a ≠ 1 := fun e ↦ sl_negOne_ne_one hlevel (congrArg Subtype.val e)
  have htriv (x : S (p := p) hN ζ) : a • x = x := by
    apply Subtype.ext
    change x.val ≫ (schemeIso hN hlevel (Matrix.SpecialLinearGroup.toGL (-1 : SL(2, ZMod N))⁻¹)).hom = x.val
    rw [inv_neg, inv_one, schemeIso_negOne, Category.comp_id]
  have horb := NajmanSupersingular.two_mul_card_le_card_mul_card_orbits_of_trivial
    (H G) (S (p := p) hN ζ) a ha htriv
  have hindex : Nat.card (H G) * G.index = 2 * IgusaGonality.principalIndex N := by
    rw [hsl, ← index_comap_toGL G hdet, Subgroup.card_mul_index]
  have horbQ : 2 * (Nat.card (S (p := p) hN ζ) : ℚ) ≤
      Nat.card (SupersingularGOrbits (p := p) hN hlevel ζ G) * (Nat.card (H G) : ℚ) := by
    exact_mod_cast horb
  have hiQ : (Nat.card (H G) : ℚ) * G.index = 2 * IgusaGonality.principalIndex N := by
    exact_mod_cast hindex
  have hH : (0 : ℚ) < Nat.card (H G) := by exact_mod_cast (Nat.card_pos : 0 < Nat.card (H G))
  apply (le_of_mul_le_mul_right _ hH)
  rw [hc] at horbQ
  calc
    _ = 2 * (((p : ℚ)-1) * IgusaGonality.principalIndex N / 12) := by
      linear_combination ((p : ℚ)-1) / 12 * hiQ
    _ ≤ _ := horbQ

#print axioms index_comap_toGL
#print axioms index_le_card_supersingularGOrbits

end
end Theorem13
