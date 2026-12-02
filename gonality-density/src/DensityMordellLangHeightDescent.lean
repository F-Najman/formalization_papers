import Mathlib.Algebra.Module.PID
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Northcott
import TauCeti.LinearAlgebra.QuadraticForm.OfParallelogram

/-!
# Mordell–Weil descent from a quadratic Northcott height

Finite weak Mordell–Weil quotient and a nonnegative quadratic Northcott
height imply finite generation for any abelian group.
-/

namespace GonalityDensity

noncomputable section

variable {G : Type*} [AddCommGroup G]

/-- The subgroup of multiples of a fixed natural number, as a ℤ-submodule. -/
abbrev multiplicationRange (G : Type*) [AddCommGroup G] (n : ℕ) : Submodule ℤ G :=
  LinearMap.range (n • (LinearMap.id : G →ₗ[ℤ] G))

private theorem quadratic_sub_le (Q : QuadraticMap ℤ G ℝ) (hQ : ∀ x, 0 ≤ Q x)
    (x y : G) : Q (x - y) ≤ 2 * Q x + 2 * Q y := by
  obtain ⟨B, hB⟩ := Q.exists_companion
  have hPlus := hB x y
  have hMinus := hB x (-y)
  rw [← sub_eq_add_neg, Q.map_neg, map_neg] at hMinus
  linarith only [hPlus, hMinus, hQ (x + y)]

/-- Weak Mordell–Weil and a quadratic Northcott height give finite generation. -/
theorem moduleFinite_of_weakMordellWeil_and_quadraticNorthcott (n : ℕ) (hn : 2 ≤ n)
    [Finite (G ⧸ multiplicationRange G n)]
    (Q : QuadraticMap ℤ G ℝ) [Northcott Q] (hQ : ∀ x, 0 ≤ Q x) :
    Module.Finite ℤ G := by
  let U := multiplicationRange G n
  choose r hr using U.mkQ_surjective
  obtain ⟨C, hC⟩ := (Set.finite_range (fun a : G ⧸ U => Q (r a))).bddAbove
  let S : Submodule ℤ G := Submodule.span ℤ {x | Q x ≤ C}
  have hS : S = ⊤ := by
    apply top_unique
    intro x _
    by_contra hx
    let Z : Set G := {y | y ∉ S}
    obtain ⟨z, hz, hmin⟩ := Northcott.exists_min_image (h := Q) Z ⟨x, hx⟩
    let a := r (U.mkQ z)
    have haQ : Q a ≤ C := hC (Set.mem_range_self (U.mkQ z))
    have haS : a ∈ S := Submodule.subset_span haQ
    have hzQ : C < Q z := lt_of_not_ge (fun h => hz (Submodule.subset_span h))
    have hm : z - a ∈ U := by
      rw [← U.ker_mkQ, LinearMap.mem_ker, map_sub]
      change U.mkQ z - U.mkQ (r (U.mkQ z)) = 0
      rw [hr, sub_self]
    obtain ⟨y, hy⟩ := hm
    have hyEq : n • y = z - a := hy
    have hNy : Q (z - a) = (n : ℝ) ^ 2 * Q y := by
      rw [← hyEq, ← Nat.cast_smul_eq_nsmul ℤ, Q.map_smul]
      norm_num [zsmul_eq_mul, pow_two]
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hN : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hnR]
    have hLess : Q y < Q z := by
      have h₁ := quadratic_sub_le Q hQ z a
      have h₂ := mul_le_mul_of_nonneg_right hN (hQ y)
      linarith only [h₁, h₂, hNy, hzQ, haQ]
    have hyS : y ∈ S := by
      by_contra hyNot
      exact (not_le_of_gt hLess) (hmin y hyNot)
    have hDiff : z - a ∈ S := hyEq ▸ S.nsmul_mem hyS n
    have hAdd : z - a + a ∈ S := S.add_mem hDiff haS
    exact hz (by simpa only [sub_add_cancel] using hAdd)
  exact ⟨hS ▸ Submodule.fg_span (Northcott.finite_le (h := Q) C)⟩

end
end GonalityDensity

#print axioms GonalityDensity.moduleFinite_of_weakMordellWeil_and_quadraticNorthcott
