import DensityMordellLangRapidTuples

/-!
# Coordinates on the ordered scheme power
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over B)

/-- The coordinate projections of the recursively defined scheme power. -/
def orderedSchemeProjection (X : Over B) : (n : ℕ) → Fin n → (orderedSchemePower X n ⟶ X)
  | 0 => Fin.elim0
  | n + 1 => Fin.cases (fst X (orderedSchemePower X n))
      (fun i ↦ snd X (orderedSchemePower X n) ≫ orderedSchemeProjection X n i)

@[simp]
theorem orderedSchemeProjection_zero (X : Over B) (n : ℕ) :
    orderedSchemeProjection X (n + 1) 0 = fst X (orderedSchemePower X n) := rfl

@[simp]
theorem orderedSchemeProjection_succ (X : Over B) (n : ℕ) (i : Fin n) :
    orderedSchemeProjection X (n + 1) i.succ =
      snd X (orderedSchemePower X n) ≫ orderedSchemeProjection X n i := rfl

@[simp]
private theorem orderedPair_comp_first {X T : Over B} (n : ℕ)
    (a : T ⟶ X) (b : T ⟶ orderedSchemePower X n) :
    (lift a b : T ⟶ orderedSchemePower X (n + 1)) ≫ orderedSchemeProjection X (n + 1) 0 = a := by
  change (lift a b) ≫ fst X (orderedSchemePower X n) = a
  exact lift_fst a b

@[simp]
private theorem orderedPair_comp_tail {X T : Over B} (n : ℕ)
    (a : T ⟶ X) (b : T ⟶ orderedSchemePower X n) (j : Fin n) :
    (lift a b : T ⟶ orderedSchemePower X (n + 1)) ≫ orderedSchemeProjection X (n + 1) j.succ =
      b ≫ orderedSchemeProjection X n j := by
  change (lift a b) ≫ snd X (orderedSchemePower X n) ≫ orderedSchemeProjection X n j = _
  exact lift_snd_assoc a b (orderedSchemeProjection X n j)

/-- The morphism to the ordered power specified by its coordinate maps. -/
def orderedSchemeLift (X T : Over B) : (n : ℕ) → (Fin n → (T ⟶ X)) → (T ⟶ orderedSchemePower X n)
  | 0, _ => toUnit T
  | n + 1, a => lift (a 0) (orderedSchemeLift X T n (fun i ↦ a i.succ))

@[simp, reassoc]
theorem orderedSchemeLift_projection {X T : Over B} (n : ℕ)
    (a : Fin n → (T ⟶ X)) (i : Fin n) :
    orderedSchemeLift X T n a ≫ orderedSchemeProjection X n i = a i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact orderedPair_comp_first n (a 0) _
    · exact (orderedPair_comp_tail n (a 0) _ j).trans (ih _ j)

theorem orderedSchemePower_hom_ext {X T : Over B} (n : ℕ)
    {a b : T ⟶ orderedSchemePower X n}
    (h : ∀ i, a ≫ orderedSchemeProjection X n i = b ≫ orderedSchemeProjection X n i) : a = b := by
  induction n with
  | zero => exact toUnit_unique a b
  | succ n ih =>
    apply CartesianMonoidalCategory.hom_ext
    · exact h 0
    · apply ih
      intro j
      have hj := h j.succ
      rw [orderedSchemeProjection_succ] at hj
      exact (Category.assoc _ _ _).trans (hj.trans (Category.assoc _ _ _).symm)

/-- The recursive power and the categorical finite product have the same coordinate maps. -/
def orderedSchemePowerIsoProduct (X : Over B) (n : ℕ) :
    orderedSchemePower X n ≅ (∏ᶜ fun _ : Fin n ↦ X) where
  hom := Pi.lift (orderedSchemeProjection X n)
  inv := orderedSchemeLift X _ n (Pi.π (fun _ : Fin n ↦ X))
  hom_inv_id := by
    apply orderedSchemePower_hom_ext
    intro i
    simp
  inv_hom_id := by
    apply Pi.hom_ext
    intro i
    simp

@[simp, reassoc]
theorem orderedSchemePowerIsoProduct_hom_π (X : Over B) (n : ℕ) (i : Fin n) :
    (orderedSchemePowerIsoProduct X n).hom ≫ Pi.π (fun _ : Fin n ↦ X) i =
      orderedSchemeProjection X n i :=
  Pi.lift_comp_π _ _

/-- An ordered-large section is assembled by adjoining the first coordinate
to an ordered-large tail. -/
theorem orderedLargeSections_succ_iff {X : Over B} (h : (U ⟶ X) → ℝ)
    (next : ℝ → ℝ) (S : Set (U ⟶ X)) (n : ℕ) (r : ℝ)
    (p : U ⟶ orderedSchemePower X (n + 1)) :
    p ∈ orderedLargeSections h next S (n + 1) r ↔
      ∃ (a : U ⟶ X) (_ : a ∈ S) (_ : r < h a)
        (b : U ⟶ orderedSchemePower X n)
        (_ : b ∈ orderedLargeSections h next S n (next (h a))), p = lift a b :=
  Iff.rfl

/-- Membership in an ordered-large collection holds for each coordinate. -/
theorem orderedLargeSections_projection_mem {X : Over B} (h : (U ⟶ X) → ℝ)
    (next : ℝ → ℝ) (S : Set (U ⟶ X)) {n : ℕ} {r : ℝ}
    {p : U ⟶ orderedSchemePower X n} (hp : p ∈ orderedLargeSections h next S n r)
    (i : Fin n) : p ≫ orderedSchemeProjection X n i ∈ S := by
  induction n generalizing r with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨a, ha, _, b, hb, rfl⟩ := (orderedLargeSections_succ_iff h next S n r p).mp hp
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [orderedPair_comp_first]
      exact ha
    · rw [orderedPair_comp_tail]
      exact ih hb j

/-- The first coordinate of an ordered-large section exceeds the initial bound. -/
theorem orderedLargeSections_first_lt {X : Over B} (h : (U ⟶ X) → ℝ)
    (next : ℝ → ℝ) (S : Set (U ⟶ X)) {n : ℕ} {r : ℝ}
    {p : U ⟶ orderedSchemePower X (n + 1)} (hp : p ∈ orderedLargeSections h next S (n + 1) r) :
    r < h (p ≫ orderedSchemeProjection X (n + 1) 0) := by
  obtain ⟨a, _, ha, b, _, rfl⟩ := (orderedLargeSections_succ_iff h next S n r p).mp hp
  rw [orderedPair_comp_first]
  exact ha

/-- Successive coordinates of an ordered-large section exceed their lower bounds. -/
theorem orderedLargeSections_adjacent_lt {X : Over B} (h : (U ⟶ X) → ℝ)
    (next : ℝ → ℝ) (S : Set (U ⟶ X)) {n : ℕ} {r : ℝ}
    {p : U ⟶ orderedSchemePower X (n + 1)} (hp : p ∈ orderedLargeSections h next S (n + 1) r)
    (i : Fin n) :
    next (h (p ≫ orderedSchemeProjection X (n + 1) i.castSucc)) <
      h (p ≫ orderedSchemeProjection X (n + 1) i.succ) := by
  induction n generalizing r with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨a, _, _, b, hb, rfl⟩ := (orderedLargeSections_succ_iff h next S (n + 1) r p).mp hp
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Fin.castSucc_zero, orderedPair_comp_first, orderedPair_comp_tail]
      exact orderedLargeSections_first_lt h next S hb
    · rw [Fin.castSucc_succ, orderedPair_comp_tail, orderedPair_comp_tail]
      exact ih hb j

#print axioms orderedSchemeLift_projection
#print axioms orderedSchemePower_hom_ext
#print axioms orderedSchemePowerIsoProduct_hom_π
#print axioms orderedLargeSections_succ_iff
#print axioms orderedLargeSections_projection_mem
#print axioms orderedLargeSections_first_lt
#print axioms orderedLargeSections_adjacent_lt

end
end GonalityDensity
