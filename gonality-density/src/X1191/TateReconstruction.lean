import TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic

/-! Recovering Tate normal form from the `j`-invariant and the weight-zero marked coordinate. -/

namespace X1191.TateReconstruction

open WeierstrassCurve

variable {F : Type*} [Field F]

def jInvariant (W : WeierstrassCurve F) : F := W.c₄ ^ 3 / W.Δ

def markedInvariant (W : WeierstrassCurve F) : F := W.b₂ * W.c₄ * W.c₆ / W.Δ

private def scaledB4 (j t : F) := (t ^ 2 - j * (j - 1728)) / 24

private def scaledB6 (j t : F) :=
  (-t ^ 3 + 36 * t * scaledB4 j t - j * (j - 1728) ^ 2) / 216

private def scaledB (j t : F) := (t - scaledB4 j t ^ 2 / scaledB6 j t) / 4

/-- The first Tate coefficient as a rational function of the two invariants. -/
def recoverA (j t : F) := scaledB j t * scaledB4 j t / scaledB6 j t

/-- The second Tate coefficient as a rational function of the two invariants. -/
def recoverB (j t : F) := scaledB j t ^ 3 / scaledB6 j t

variable [CharZero F]

/-- Away from `b = 0`, singular curves, and the special values `j = 0,1728`, the two
weight-zero invariants recover both normalized Tate coordinates. -/
theorem reconstruct (a b : F) (hb : b ≠ 0) (hΔ : (tateNormalForm a b).Δ ≠ 0)
    (h₄ : (tateNormalForm a b).c₄ ≠ 0) (h₆ : (tateNormalForm a b).c₆ ≠ 0) :
    let W := tateNormalForm a b
    recoverA (jInvariant W) (markedInvariant W) = a ∧
      recoverB (jInvariant W) (markedInvariant W) = b := by
  let W := tateNormalForm a b
  let k := W.c₄ * W.c₆ / W.Δ
  let j := jInvariant W
  let t := markedInvariant W
  change recoverA j t = a ∧ recoverB j t = b
  have hk : k ≠ 0 := div_ne_zero (mul_ne_zero h₄ h₆) hΔ
  have ht : t = W.b₂ * k := by dsimp [t, markedInvariant, k]; ring
  have hdiff : j - 1728 = W.c₆ ^ 2 / W.Δ := by
    change W.c₄ ^ 3 / W.Δ - 1728 = W.c₆ ^ 2 / W.Δ
    apply (eq_div_iff (show W.Δ ≠ 0 from hΔ)).mpr
    rw [sub_mul, div_mul_cancel₀ _ (show W.Δ ≠ 0 from hΔ)]
    linear_combination -W.c_relation
  have hJ4 : j * (j - 1728) = W.c₄ * k ^ 2 := by
    rw [hdiff]
    dsimp only [j, jInvariant, k]
    ring
  have hJ6 : j * (j - 1728) ^ 2 = W.c₆ * k ^ 3 := by
    rw [hdiff]
    dsimp only [j, jInvariant, k]
    ring
  have hy : scaledB4 j t = W.b₄ * k ^ 2 := by
    rw [scaledB4, hJ4, ht, show W.c₄ = W.b₂ ^ 2 - 24 * W.b₄ from rfl]
    ring
  have hz : scaledB6 j t = W.b₆ * k ^ 3 := by
    rw [scaledB6, hJ6, hy, ht, show W.c₆ = -W.b₂ ^ 3 + 36 * W.b₂ * W.b₄ - 216 * W.b₆ from rfl]
    ring
  have h₂ : W.b₂ = a ^ 2 + 4 * b := tateNormalForm_b₂ a b
  have h₄' : W.b₄ = a * b := tateNormalForm_b₄ a b
  have h₆' : W.b₆ = b ^ 2 := tateNormalForm_b₆ a b
  have hr : scaledB j t = b * k := by
    rw [scaledB, hy, hz, ht, h₂, h₄', h₆']
    field_simp [hb, hk]
    ring
  rw [recoverA, recoverB, hr, hy, hz, h₄', h₆']
  constructor <;> field_simp [hb, hk] <;> ring

/-- Both coordinates belong to the subfield generated over `ℚ` by the two invariants. -/
theorem coordinates_mem_adjoin (a b : F) (hb : b ≠ 0) (hΔ : (tateNormalForm a b).Δ ≠ 0)
    (h₄ : (tateNormalForm a b).c₄ ≠ 0) (h₆ : (tateNormalForm a b).c₆ ≠ 0) :
    let W := tateNormalForm a b
    let L := IntermediateField.adjoin ℚ ({jInvariant W, markedInvariant W} : Set F)
    a ∈ L ∧ b ∈ L := by
  let W := tateNormalForm a b
  let L := IntermediateField.adjoin ℚ ({jInvariant W, markedInvariant W} : Set F)
  let j : L := ⟨jInvariant W, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let t : L := ⟨markedInvariant W, IntermediateField.subset_adjoin _ _ (by simp)⟩
  obtain ⟨ha', hb'⟩ := reconstruct a b hb hΔ h₄ h₆
  exact ⟨(congrArg (fun x : F ↦ x ∈ L) ha').mp (recoverA j t).property,
    (congrArg (fun x : F ↦ x ∈ L) hb').mp (recoverB j t).property⟩

end X1191.TateReconstruction
