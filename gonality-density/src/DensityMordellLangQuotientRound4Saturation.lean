import DensityMordellLangQuotientRound4SliceRelation
import DensityMordellLangQuotientRound4CosetClassifier
import Mathlib.Tactic.Group

/-!
# Extending a quotient chart from a slice to its saturation
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u v

section Group

variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D]
    {C J T : D} [GrpObj C] [GrpObj J]
    (i : C ⟶ J) [IsMonHom i] (t : T ⟶ J)

set_option backward.isDefEq.respectTransparency false in
/-- Translating each of two slice representatives by a subgroup point
preserves and reflects the same-coset relation. -/
theorem cosetSliceAction_sameCoset_iff {Z : D} (a b : Z ⟶ C ⊗ T) :
    (∃ c : Z ⟶ C, a ≫ cosetSliceAction i t = (c ≫ i) * (b ≫ cosetSliceAction i t)) ↔
      ∃ c : Z ⟶ C, a ≫ snd C T ≫ t = (c ≫ i) * (b ≫ snd C T ≫ t) := by
  let x := a ≫ fst C T
  let y := b ≫ fst C T
  let A := a ≫ snd C T ≫ t
  let B := b ≫ snd C T ≫ t
  have ha : a ≫ cosetSliceAction i t = (x ≫ i) * A := by
    simp only [cosetSliceAction, MonObj.comp_mul, x, A, Category.assoc]
  have hb : b ≫ cosetSliceAction i t = (y ≫ i) * B := by
    simp only [cosetSliceAction, MonObj.comp_mul, y, B, Category.assoc]
  rw [ha, hb]
  change (∃ c : Z ⟶ C, (x ≫ i) * A = (c ≫ i) * ((y ≫ i) * B)) ↔ _
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨x⁻¹ * c * y, ?_⟩
    change A = ((x⁻¹ * c * y) ≫ i) * B
    simp only [MonObj.mul_comp, GrpObj.inv_comp]
    calc
      A = (x ≫ i)⁻¹ * ((x ≫ i) * A) := by group
      _ = _ := by rw [hc]; group
  · rintro ⟨c, hc⟩
    refine ⟨x * c * y⁻¹, ?_⟩
    simp only [MonObj.mul_comp, GrpObj.inv_comp]
    change A = (c ≫ i) * B at hc
    rw [hc]
    group

omit [GrpObj C] [IsMonHom i] in
set_option backward.isDefEq.respectTransparency false in
/-- A local same-coset witness descends uniquely along an effective epimorphism
because the subgroup inclusion is a monomorphism. -/
theorem exists_sameCoset_of_effectiveEpi [Mono i] {X Z : D} (e : Z ⟶ X) [EffectiveEpi e]
    (a b : X ⟶ J) (c : Z ⟶ C)
    (hc : e ≫ a = (c ≫ i) * (e ≫ b)) :
    ∃ d : X ⟶ C, a = (d ≫ i) * b := by
  have hci : c ≫ i = e ≫ (a / b) := by
    rw [GrpObj.comp_div, hc, mul_div_cancel_right]
  have h {W : D} (x y : W ⟶ Z) (hxy : x ≫ e = y ≫ e) : x ≫ c = y ≫ c := by
    apply (cancel_mono i).mp
    simpa only [Category.assoc, hci] using congrArg (· ≫ (a / b)) hxy
  let d := EffectiveEpi.desc e c (fun _ _ hxy ↦ h _ _ hxy)
  have hd : e ≫ d = c := EffectiveEpi.fac e c _
  refine ⟨d, (cancel_epi e).mp ?_⟩
  rw [MonObj.comp_mul, ← Category.assoc, hd]
  exact hc

set_option backward.isDefEq.respectTransparency false in
/-- A quotient of a slice extends to a quotient of its saturation whenever the
action map onto that saturation and its square are effective epimorphisms. -/
theorem exists_cosetClassifier_of_slice_saturation [HasPullbacks D] [Mono i]
    {S P : D} (j : S ⟶ J) [Mono j]
    (p : C ⊗ T ⟶ S) (hp : p ≫ j = cosetSliceAction i t)
    [EffectiveEpi p] [EffectiveEpi (p ⊗ₘ p)]
    (hBaseChange : ∀ {X : D} (f : X ⟶ S ⊗ S), EffectiveEpi (pullback.fst f (p ⊗ₘ p)))
    (q : T ⟶ P)
    (hQ : ∀ {X : D} (a b : X ⟶ T), a ≫ q = b ≫ q ↔
      ∃ c : X ⟶ C, a ≫ t = (c ≫ i) * (b ≫ t)) :
    ∃ d : S ⟶ P, p ≫ d = snd C T ≫ q ∧
      ∀ {X : D} (a b : X ⟶ S), a ≫ d = b ≫ d ↔
        ∃ c : X ⟶ C, a ≫ j = (c ≫ i) * (b ≫ j) := by
  have hLocal {X : D} (x y : X ⟶ C ⊗ T) :
      x ≫ snd C T ≫ q = y ≫ snd C T ≫ q ↔
        ∃ c : X ⟶ C, x ≫ p ≫ j = (c ≫ i) * (y ≫ p ≫ j) := by
    simp only [hp]
    exact (by simpa only [Category.assoc] using hQ (x ≫ snd C T) (y ≫ snd C T) :
      _ ↔ _).trans (cosetSliceAction_sameCoset_iff i t x y).symm
  have hComp {Z : D} (a b : Z ⟶ C ⊗ T) (h : a ≫ p = b ≫ p) :
      a ≫ (snd C T ≫ q) = b ≫ (snd C T ≫ q) := by
    apply (hLocal a b).mpr
    exact ⟨1, by rw [← Category.assoc, h, Category.assoc, MonObj.one_comp, _root_.one_mul]⟩
  let d := EffectiveEpi.desc p (snd C T ≫ q) (fun a b h ↦ hComp a b h)
  have hd : p ≫ d = snd C T ≫ q := EffectiveEpi.fac p _ _
  refine ⟨d, hd, fun {X} a b ↦ ?_⟩
  let e := pullback.fst (lift a b) (p ⊗ₘ p)
  have : EffectiveEpi e := hBaseChange (lift a b)
  let fst := pullback.snd (lift a b) (p ⊗ₘ p) ≫ CartesianMonoidalCategory.fst (C ⊗ T) (C ⊗ T)
  let snd := pullback.snd (lift a b) (p ⊗ₘ p) ≫ CartesianMonoidalCategory.snd (C ⊗ T) (C ⊗ T)
  have ha : e ≫ a = fst ≫ p := by
    simpa only [e, fst, Category.assoc, lift_fst, tensorHom_fst] using
      congrArg (· ≫ CartesianMonoidalCategory.fst S S) (pullback.condition (f := lift a b) (g := p ⊗ₘ p))
  have hb : e ≫ b = snd ≫ p := by
    simpa only [e, snd, Category.assoc, lift_snd, tensorHom_snd] using
      congrArg (· ≫ CartesianMonoidalCategory.snd S S) (pullback.condition (f := lift a b) (g := p ⊗ₘ p))
  constructor
  · intro h
    have h' : fst ≫ CartesianMonoidalCategory.snd C T ≫ q =
        snd ≫ CartesianMonoidalCategory.snd C T ≫ q := by
      rw [← hd, ← Category.assoc, ← ha, Category.assoc, h, ← Category.assoc, hb, Category.assoc]
    obtain ⟨c, hc⟩ := (hLocal fst snd).mp h'
    refine exists_sameCoset_of_effectiveEpi i e (a ≫ j) (b ≫ j) c ?_
    simpa only [← Category.assoc, ha, hb] using hc
  · rintro ⟨c, hc⟩
    have he : fst ≫ p ≫ j = ((e ≫ c) ≫ i) * (snd ≫ p ≫ j) := by
      rw [← Category.assoc, ← ha, Category.assoc, hc, MonObj.comp_mul,
        ← Category.assoc e c, ← Category.assoc e b, hb, Category.assoc]
      simp only [Category.assoc]
    have h' := (hLocal fst snd).mpr ⟨e ≫ c, he⟩
    apply (cancel_epi e).mp
    simpa only [← hd, ← Category.assoc, ← ha, ← hb] using h'

end Group

#print axioms cosetSliceAction_sameCoset_iff
#print axioms exists_sameCoset_of_effectiveEpi
#print axioms exists_cosetClassifier_of_slice_saturation

end
end GonalityDensity
