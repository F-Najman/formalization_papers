import DensityMordellLangAmpleCubicalPolarization
import DensityMordellLangDominantSectionGrowth
import DensityCubePolarizedPullbacks
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import Mathlib.Data.Nat.Log

/-! # Multiplication on positive-dimensional abelian varieties -/

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] (A : AbelianVariety k)

local notation "S" => Spec (CommRingCat.of k)
local instance : A.toScheme.Over S := ⟨A.toOver.hom⟩

set_option backward.isDefEq.respectTransparency false in
private theorem sectionFinrank_pullback_iso (f : A.toOver ⟶ A.toOver) [IsIso f.left]
    (a : LineBundleClass A.toScheme) :
    lineBundleSectionFinrank k (LineBundleClass.pullback f.left a) =
      lineBundleSectionFinrank k a := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  let : f.left.IsOver S := ⟨Over.w f⟩
  rw [LineBundleClass.pullback_mk, lineBundleSectionFinrank_mk, lineBundleSectionFinrank_mk,
    InvertibleSheaf.pullback_obj_obj]
  exact Scheme.Hom.finrank_cohomology_pullback_of_isIso f.left k L.obj 0

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Multiplication by a natural number greater than one is never an isomorphism
on a positive-dimensional projective abelian variety over an infinite field. -/
theorem not_isIso_npow_of_abelianVariety_dim_pos [Infinite k] [A.toScheme.IsProjectiveOver k]
    (hDim : 0 < A.dim) {m : ℕ} (hm : 1 < m) :
    ¬ IsIso ((𝟙 A.toOver) ^ m).left := by
  intro hi
  obtain ⟨L, hAmp, hGen, hSym, hCube⟩ := exists_ample_symmetric_cubical_line A
  let a := LineBundleClass.mk L
  let f : A.toOver ⟶ A.toOver := (𝟙 A.toOver) ^ m
  let e := m ^ 2
  have he : 1 < e := by
    dsimp [e]
    nlinarith
  have hPull : LineBundleClass.pullback f.left a = a ^ e :=
    pullback_npow_lineBundleClass_of_symmetric_cubical A a hSym hCube m
  let H (n : ℕ) := lineBundleSectionFinrank k (a ^ n)
  have hStep (n : ℕ) : H (e * n) = H n := by
    have hh := sectionFinrank_pullback_iso A f (a ^ n)
    rwa [LineBundleClass.pullback_pow, hPull, ← pow_mul] at hh
  have hConst (n : ℕ) : H (e ^ n) = H 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', hStep, ih]
  have hFin : A.dim ≠ ⊤ := topologicalKrullDim_ne_top_of_locallyOfFiniteType A.toOver.hom
  obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hDim)
  have hvFin : v ≠ ⊤ := fun heq ↦ hFin (hv.symm.trans (congrArg (fun w : ℕ∞ ↦ (w : WithBot ℕ∞)) heq))
  lift v to ℕ using hvFin with d
  have hDim' : topologicalKrullDim A.toScheme = (d : WithBot ℕ∞) := hv.symm
  have hd : 0 < d := by
    rw [← hv] at hDim
    exact_mod_cast hDim
  obtain ⟨C, hC, n₀, hgrowth⟩ :=
    exists_section_growth_pullback_of_dominant (k := k) (𝟙 A.toScheme) d hd hDim' L hAmp hGen
  obtain ⟨r, hr⟩ := exists_nat_gt ((H 1 : ℝ) / C)
  let n := e ^ (Nat.log e (max r n₀) + 1)
  have hn : max r n₀ < n := Nat.lt_pow_succ_log_self he _
  have hn₀ : n₀ ≤ n := (le_max_right r n₀).trans hn.le
  have hrn : (r : ℝ) < n := by exact_mod_cast (le_max_left r n₀).trans_lt hn
  have hnOne : (1 : ℝ) ≤ n := by
    have hnNat : 1 ≤ n := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hn)
    exact_mod_cast hnNat
  have hPow : (n : ℝ) ≤ (n : ℝ) ^ d := by
    simpa using (pow_le_pow_right₀ hnOne (show 1 ≤ d from Nat.succ_le_of_lt hd))
  have hg := hgrowth n hn₀
  simp only [LineBundleClass.pullback_id] at hg
  change C * (n : ℝ) ^ d ≤ (H n : ℝ) at hg
  rw [hConst] at hg
  have hlt : (H 1 : ℝ) < (r : ℝ) * C := (div_lt_iff₀ hC).mp hr
  have hle : (r : ℝ) * C ≤ C * (n : ℝ) ^ d := by
    rw [mul_comm (r : ℝ) C]
    gcongr
    exact hrn.le.trans hPow
  exact hlt.not_ge (hle.trans hg)

#print axioms not_isIso_npow_of_abelianVariety_dim_pos

end
end GonalityDensity
