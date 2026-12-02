import Theorem13bCompactInvariantSpecial
import Theorem13bCuspFullRelative
import Theorem13bArithmeticModel

/-! # Smoothness of the arithmetic coarse compactification in good characteristic -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open SectionFive.GoodPrime TheoremTwelve.ArithmeticFull IgusaAuxiliaryModuli IsLocalRing
open scoped MatrixGroups
namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
  (hg : ¬ p ∣ N) (hl : 4 ≤ N)

local notation "R" => DVR p
local notation "F" => fullProjectiveJ N p hg hl
local notation "C" => coarseProjectiveJ N p G hg hl
local notation "q" => arithmeticCoarseProjection N G p hg hl

theorem arithmeticXG_special_smooth :
    Smooth (pullback.snd (arithmeticXGStructure N p G hg hl) (Spec.algebraMap R (ResidueField R))) := by
  have h : q ≫ C = F := by
    change q ≫ coarseAffineJ N p G hg hl ≫ _ = _
    rw [← Category.assoc, coarseAffineJ_comp]
  have : Finite (ResidueField R) := Finite.of_equiv (ZMod p) (residueFieldIso p).symm.toEquiv
  let _ : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv
  have : IsAffine (goodPrimeFamily N p hg hl).base := goodPrimeFamily_affine N p hg hl
  have := coarseAffineJ_finite N p G hg hl
  have hC : IsAffineHom C := IsAffineHom.of_comp _ (projectiveLine R ↘ Spec (.of R))
  have hF : IsAffineHom (q ≫ C) := h.symm ▸ fullProjectiveJ_affine N p hg hl
  let b := projectiveLine R ↘ Spec (.of R)
  have : SmoothOfRelativeDimension 1 ((q ≫ C).fromNormalization ≫ b) := by
    have H (g : (goodPrimeFamily N p hg hl).base ⟶ projectiveLine R)
        (e : g = F) (hg₀ : IsAffineHom g) : SmoothOfRelativeDimension 1 (g.fromNormalization ≫ b) := by
      subst g
      exact compactFull_smoothOfRelativeDimension N p hg hl
    exact H _ h hF
  have : IsProper (arithmeticXGStructure N p G hg hl) := arithmeticXG_proper N p G hg hl
  let σ := arithmeticAction N (goodPrimeLevel N p hg) ((by decide : 3 ≤ 4).trans hl) G
  exact quotientNormalization_special_smooth σ C b

#print axioms arithmeticXG_special_smooth
end
end Theorem13
