import DensityPicardHenselianLifting
import DensityPicardDivisorConnected
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Lifting relative effective divisors from an algebraically closed residue field

Point addition expresses each divisor in the special fibre as a lifted
lower-degree divisor plus a residue point of the smooth curve. The two
constituents lift independently to the Henselian base.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open Opposite TauCeti.AlgebraicGeometry IsLocalRing Scheme

namespace GonalityDensity

noncomputable section

universe u

variable (R : CommRingCat.{u}) [HenselianLocalRing R] [IsAlgClosed (ResidueField R)]
  {X : Scheme.{u}} (f : X ⟶ Spec R) [IsProper f] [SmoothOfRelativeDimension 1 f]
  (H : ℕ → Over (Spec R))
  (r : ∀ d, (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy (H d))

local notation "S" => Spec R
local notation "s₀" => CommRingCat.localClosedPoint R
local notation "S₀" => Spec (CommRingCat.of (ResidueField R))

include r in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Every residue-field point of a degree-divisor representative lifts
to the Henselian base when the residue field is algebraically closed. -/
theorem exists_lift_localClosedPoint_of_degreeDivisor (n : ℕ)
    (t : S₀ ⟶ (H n).left) (ht : t ≫ (H n).hom = s₀) :
    ∃ a : S ⟶ (H n).left, a ≫ (H n).hom = 𝟙 S ∧ s₀ ≫ a = t := by
  induction n with
  | zero =>
    have hT : IsTerminal (H 0) := IsTerminal.ofUniqueHom (fun _ ↦ (r 0).homEquiv.symm default)
      fun _ _ ↦ (r 0).homEquiv.injective (Subsingleton.elim _ _)
    let e := (Over.mkIdTerminal (X := S)).uniqueUpToIso hT
    have h_inv : e.inv.left = (H 0).hom := (Category.comp_id _).symm.trans (Over.w e.inv)
    have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget S).mapIso e).inv)
    have : IsIso (H 0).hom := h_inv ▸ ‹IsIso e.inv.left›
    refine ⟨inv (H 0).hom, IsIso.inv_hom_id _, ?_⟩
    rw [← cancel_mono (H 0).hom, Category.assoc, IsIso.inv_hom_id, Category.comp_id, ht]
  | succ n ih =>
    let X' := Over.mk f
    let Z := H n ⊗ X'
    let p := (r n).effectiveCartierAddition (r (n + 1))
    let j := fst (H n) X'
    let k := snd (H n) X'
    have hp : Surjective p.left := inferInstanceAs
      (Surjective ((r n).effectiveCartierAddition (r (n + 1))).left)
    have hf : LocallyOfFiniteType p.left := inferInstanceAs
      (LocallyOfFiniteType ((r n).effectiveCartierAddition (r (n + 1))).left)
    obtain ⟨w, hw⟩ := (p.left.exists_comp_eq_iff_mem_range t).mpr (hp.surj _)
    have hwS : w ≫ Z.hom = s₀ := by
      rw [← Over.w p, ← Category.assoc, hw, ht]
    have hwj : (w ≫ j.left) ≫ (H n).hom = s₀ := by
      rw [Category.assoc, Over.w j, hwS]
    have hwk : (w ≫ k.left) ≫ f = s₀ := by
      change (w ≫ k.left) ≫ X'.hom = s₀
      rw [Category.assoc, Over.w k, hwS]
    obtain ⟨a, ha, hca⟩ := ih (w ≫ j.left) hwj
    have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
    obtain ⟨b, hb, hcb⟩ := exists_lift_localClosedPoint_of_smooth R f (w ≫ k.left) hwk
    let a' : Over.mk (𝟙 S) ⟶ H n := Over.homMk a ha
    let b' : Over.mk (𝟙 S) ⟶ X' := Over.homMk b hb
    let c : Over.mk s₀ ⟶ Over.mk (𝟙 S) := Over.homMk s₀ (Category.comp_id _)
    let w' : Over.mk s₀ ⟶ Z := Over.homMk w hwS
    let u : Over.mk (𝟙 S) ⟶ Z := lift a' b'
    have hcu : c ≫ u = w' := by
      apply hom_ext
      · apply Over.OverMorphism.ext
        change s₀ ≫ (u ≫ j).left = w ≫ j.left
        rw [lift_fst]
        exact hca
      · apply Over.OverMorphism.ext
        change s₀ ≫ (u ≫ k).left = w ≫ k.left
        rw [lift_snd]
        exact hcb
    refine ⟨(u ≫ p).left, Over.w _, ?_⟩
    change (c ≫ (u ≫ p)).left = t
    rw [← Category.assoc, hcu]
    exact hw

include r in
set_option backward.isDefEq.respectTransparency false in
/-- The reduction map on actual relative effective divisors is surjective
over a Henselian local ring with algebraically closed residue field. -/
theorem surjective_reduce_degreeDivisor (d : ℕ) :
    Function.Surjective
      ((relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map
        (Over.homMk s₀ (Category.comp_id _) : Over.mk s₀ ⟶ Over.mk (𝟙 S)).op) := by
  intro D
  let t := (r d).homEquiv.symm D
  let c : Over.mk s₀ ⟶ Over.mk (𝟙 S) := Over.homMk s₀ (Category.comp_id _)
  obtain ⟨a, ha, hra⟩ := exists_lift_localClosedPoint_of_degreeDivisor R f H r d t.left (Over.w t)
  let b : Over.mk (𝟙 S) ⟶ H d := Over.homMk a ha
  have hb : c ≫ b = t := Over.OverMorphism.ext hra
  exact ⟨(r d).homEquiv b, by
    change (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map c.op _ = _
    rw [← (r d).homEquiv_comp, hb, Equiv.apply_symm_apply]⟩

#print axioms exists_lift_localClosedPoint_of_degreeDivisor
#print axioms surjective_reduce_degreeDivisor

end
end GonalityDensity
