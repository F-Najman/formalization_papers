import ModularAffineJFinite
import ModularJLineCuspSmoothness

/-!
# The finite chart of the canonical modular normalization

Over the affine j-line the relative normalization is the fine modular scheme itself.
The boundary of the fine open maps to the infinity section over the arithmetic base.
-/

open AlgebraicGeometry CategoryTheory Limits Polynomial
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]

local notation "F" => primeToLevelModularJMap N
local notation "i" => projectiveLine.polynomialChartι (PrimeToLevelRing N) 0
local notation "j" => primeToLevelModularAffineJMap N

private def fineAffineJBaseChangeIso : pullback F i ≅ commonYOne N where
  hom := pullback.fst F i
  inv := pullback.lift (𝟙 _) j
    (by rw [Category.id_comp, primeToLevelModularAffineJMap_comp])
  hom_inv_id := (cancel_mono (pullback.fst F i)).mp (by simp)
  inv_hom_id := pullback.lift_fst _ _ _

/-- The part of the canonical arithmetic modular curve over the affine j-line. -/
abbrev modularNormalizationFiniteChart := pullback (modularNormalizationToJLine N) i

/-- The natural map from the fine moduli scheme to the canonical finite-j chart. -/
def modularToJLineFiniteChart : commonYOne N ⟶ modularNormalizationFiniteChart N :=
  pullback.lift (modularToJLineNormalization N) j
    (by rw [Scheme.Hom.toNormalization_fromNormalization, primeToLevelModularAffineJMap_comp])

@[reassoc (attr := simp)]
theorem modularToJLineFiniteChart_fst :
    modularToJLineFiniteChart N ≫ pullback.fst _ _ = modularToJLineNormalization N :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The canonical arithmetic relative normalization adds no points over finite j. -/
theorem modularToJLineFiniteChart_isIso_of_finite [IsFinite (primeToLevelModularAffineJMap N)] :
    IsIso (modularToJLineFiniteChart N) := by
  let a := fineAffineJBaseChangeIso N
  let s := pullback.snd F i
  have ha : a.inv ≫ s = j := pullback.lift_snd _ _ _
  have hs : s = a.hom ≫ j := by
    rw [← ha, ← Category.assoc, a.hom_inv_id, Category.id_comp]
  have : IsFinite s := by rw [hs]; infer_instance
  have hmap : a.inv ≫ s.toNormalization ≫ (F).normalizationPullback i =
      modularToJLineFiniteChart N := by
    apply pullback.hom_ext
    · simp only [Category.assoc, s, Scheme.Hom.toNormalization_normalizationPullback_fst,
        modularToJLineFiniteChart_fst]
      rw [← Category.assoc]
      change (a.inv ≫ a.hom) ≫ (F).toNormalization = (F).toNormalization
      rw [a.inv_hom_id, Category.id_comp]
    · simp only [Category.assoc, s, Scheme.Hom.normalizationPullback_snd,
        Scheme.Hom.toNormalization_fromNormalization]
      rw [ha]
      exact (pullback.lift_snd _ _ _).symm
  rw [← hmap]
  infer_instance

theorem modularToJLineFiniteChart_isIso (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    IsIso (modularToJLineFiniteChart N) := by
  have := primeToLevelModularAffineJMap_isFinite N hN hEven
  exact modularToJLineFiniteChart_isIso_of_finite N

/-- The arithmetic fine modular open is exactly the inverse image of the affine j-line
in the canonical model. -/
theorem modularToJLineNormalization_range_eq_of_finite [IsFinite (primeToLevelModularAffineJMap N)] :
    Set.range (modularToJLineNormalization N) =
      (modularNormalizationToJLine N) ⁻¹' Set.range i := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨j y, ?_⟩
    change (j ≫ i) y = (modularToJLineNormalization N ≫ modularNormalizationToJLine N) y
    rw [primeToLevelModularAffineJMap_comp, Scheme.Hom.toNormalization_fromNormalization]
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback (modularNormalizationToJLine N) i) x y hy.symm
    have := modularToJLineFiniteChart_isIso_of_finite N
    obtain ⟨w, hw⟩ := (modularToJLineFiniteChart N).surjective z
    exact ⟨w, by rw [← modularToJLineFiniteChart_fst N, Scheme.Hom.comp_apply, hw, hz]⟩

theorem modularToJLineNormalization_range_eq (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    Set.range (modularToJLineNormalization N) =
      (modularNormalizationToJLine N) ⁻¹' Set.range i := by
  have := primeToLevelModularAffineJMap_isFinite N hN hEven
  exact modularToJLineNormalization_range_eq_of_finite N

/-- The arithmetic boundary of the noncuspidal open lies over the infinity section. -/
theorem modularJLine_boundary_above_infinity (hN : 4 ≤ N) (hEven : 2 ∣ N)
    (x : normalizedModularJLine N) (hx : x ∉ Set.range (modularToJLineNormalization N)) :
    modularNormalizationToJLine N x ∈
      Set.range (projectiveLine.infinitySection (PrimeToLevelRing N)) := by
  rw [projectiveLine.range_infinitySection]
  rw [modularToJLineNormalization_range_eq N hN hEven] at hx
  exact hx

#print axioms modularToJLineFiniteChart_isIso
#print axioms modularToJLineNormalization_range_eq
#print axioms modularJLine_boundary_above_infinity

end
end NajmanSupersingular.YOneModel
