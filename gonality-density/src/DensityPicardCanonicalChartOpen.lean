import DensityPicardUniformNonspecialOpen

/-!
# Canonical base change of the nonspecial Abel chart

The arbitrary-test lifting criterion uniquely specifies the pullback
of the nonspecial Abel chart. This makes it possible to check a translated
atlas by a topological covering argument on the divisor schemes.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

section OpenCriterion

variable {S : Scheme.{u}} {T : Over S}

set_option backward.isDefEq.respectTransparency false in
private theorem open_le_of_same_test_implication
    (U W : T.left.Opens) (P : ∀ ⦃Z : Over S⦄, (Z ⟶ T) → Prop)
    (hU : ∀ ⦃Z : Over S⦄ (g : Z ⟶ T), Set.range g.left ⊆ (U : Set T.left) → P g)
    (hW : ∀ ⦃Z : Over S⦄ (g : Z ⟶ T), P g → Set.range g.left ⊆ (W : Set T.left)) :
    U ≤ W := by
  let j : Over.mk (U.ι ≫ T.hom) ⟶ T := Over.homMk U.ι rfl
  have h : Set.range j.left ⊆ (U : Set T.left) := le_of_eq U.range_ι
  have h' := hW j (hU j h)
  change Set.range U.ι ⊆ (W : Set T.left) at h'
  rwa [U.range_ι] at h'

end OpenCriterion

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]
  {d : ℕ} {H : Over (Spec (.of R))}
  (r : (relativeEffectiveCartierDegreeSubfunctor (C ↘ Spec (.of R)) d).toFunctor.RepresentableBy H)

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "W_D" => nonspecialDegreeDivisorOpen π r
local notation "H_W" => Over.mk (Scheme.Opens.ι W_D ≫ Over.hom H)
local notation "Pic" => relativePicardFppfSheaf f
local notation "e" => nonspecialDegreeDivisorOpen_class π r

/-- The open of a test on which its Picard class lifts to the actual
nonspecial genus-degree chart. -/
def nonspecialPicardClassOpen
    (hd : ∀ x : S, residueFibreGenus f x = d) {T : Over S}
    (z : (Pic).obj.obj (op T)) : T.left.Opens :=
  (exists_open_nonspecialDegreeDivisor_lift_of_finite_to_projectiveLine π r hd z).choose

/-- The lifting criterion defining the nonspecial Abel open. -/
theorem nonspecialPicardClassOpen_range_iff
    (hd : ∀ x : S, residueFibreGenus f x = d) {T V : Over S}
    (z : (Pic).obj.obj (op T)) (g : V ⟶ T) :
    (∃ a : V ⟶ H_W, (Pic).obj.map a.op e = (Pic).obj.map g.op z) ↔
      Set.range g.left ⊆ (nonspecialPicardClassOpen π r hd z : Set T.left) :=
  (exists_open_nonspecialDegreeDivisor_lift_of_finite_to_projectiveLine π r hd z).choose_spec g

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- The nonspecial open pulls back along every morphism of tests. -/
theorem nonspecialPicardClassOpen_preimage
    (hd : ∀ x : S, residueFibreGenus f x = d) {T V : Over S}
    (z : (Pic).obj.obj (op T)) (g : V ⟶ T) :
    nonspecialPicardClassOpen π r hd ((Pic).obj.map g.op z) =
      g.left ⁻¹ᵁ nonspecialPicardClassOpen π r hd z := by
  let P ⦃A : Over S⦄ (b : A ⟶ V) :=
    ∃ a : A ⟶ H_W, (Pic).obj.map a.op e = (Pic).obj.map (b ≫ g).op z
  have h₁ {A : Over S} (b : A ⟶ V) : P b ↔ Set.range b.left ⊆
      (nonspecialPicardClassOpen π r hd ((Pic).obj.map g.op z) : Set V.left) := by
    rw [← nonspecialPicardClassOpen_range_iff π r hd _ b]
    simp only [P, op_comp, Functor.map_comp_apply]
  have h₂ {A : Over S} (b : A ⟶ V) : P b ↔ Set.range b.left ⊆
      (g.left ⁻¹ᵁ nonspecialPicardClassOpen π r hd z : Set V.left) := by
    dsimp only [P]
    rw [nonspecialPicardClassOpen_range_iff π r hd z (b ≫ g)]
    constructor <;> intro h <;> rintro _ ⟨x, rfl⟩
    · exact h ⟨x, rfl⟩
    · exact h ⟨x, rfl⟩
  exact le_antisymm
    (open_le_of_same_test_implication _ _ P (fun _ b ↦ (h₁ b).mpr)
      (fun _ b ↦ (h₂ b).mp))
    (open_le_of_same_test_implication _ _ P (fun _ b ↦ (h₂ b).mpr)
      (fun _ b ↦ (h₁ b).mp))

#print axioms nonspecialPicardClassOpen
#print axioms nonspecialPicardClassOpen_range_iff
#print axioms nonspecialPicardClassOpen_preimage

end
end GonalityDensity
