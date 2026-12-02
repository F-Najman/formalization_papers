import Theorem13bArithmeticModel
import TauCeti.AlgebraicGeometry.Normalization.Basic

/-! The finite affine j-cover is exactly the affine restriction of the arithmetic normalization. -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry TheoremTwelve.ArithmeticFull SectionFive.GoodPrime
open scoped MatrixGroups

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000

universe u

/-- If a map factors as a finite morphism into an open chart, its relative normalization
restricts to the given finite map on that chart. -/
theorem finite_open_relativeNormalization_pullback
    {X U Y : Scheme.{u}} (f : X ⟶ U) (i : U ⟶ Y)
    [IsFinite f] [IsOpenImmersion i] [IsAffineHom (f ≫ i)] :
    IsPullback (f ≫ i).toNormalization f (f ≫ i).fromNormalization i := by
  let j := f ≫ i
  let n := j.toNormalization
  let q := j.fromNormalization
  have H : IsPullback (𝟙 X) f j i := IsPullback.of_horiz_isIso_mono ⟨by simp [j]⟩
  let e := H.isoPullback
  let g := pullback.snd j i
  have : IsFinite g :=
    (MorphismProperty.cancel_left_of_respectsIso @IsFinite e.hom g).mp (by
      rw [H.isoPullback_hom_snd]; infer_instance)
  have : IsIso g.toNormalization := inferInstance
  have : IsIso (j.normalizationPullback i) := inferInstance
  let E : X ≅ pullback q i := e ≪≫ asIso g.toNormalization ≪≫ asIso (j.normalizationPullback i)
  have hfst : g.toNormalization ≫ j.normalizationPullback i ≫ pullback.fst q i =
      pullback.fst j i ≫ n := j.toNormalization_normalizationPullback_fst i
  have hsnd : j.normalizationPullback i ≫ pullback.snd q i = g.fromNormalization :=
    j.normalizationPullback_snd i
  have heF : e.hom ≫ pullback.fst j i = 𝟙 X := H.isoPullback_hom_fst
  have heS : e.hom ≫ g = f := H.isoPullback_hom_snd
  refine IsPullback.of_iso_pullback ⟨j.toNormalization_fromNormalization⟩ E ?_ ?_
  · change (e.hom ≫ g.toNormalization ≫ j.normalizationPullback i) ≫ pullback.fst q i = n
    rw [Category.assoc, Category.assoc, hfst, ← Category.assoc, heF, Category.id_comp]
  · change (e.hom ≫ g.toNormalization ≫ j.normalizationPullback i) ≫ pullback.snd q i = f
    rw [Category.assoc, Category.assoc, hsnd, g.toNormalization_fromNormalization, heS]

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (hg : ¬ p ∣ N) (hl : 4 ≤ N)

local notation "R" => DVR p
local notation "i" => projectiveLine.polynomialChartι R 0

/-- The arithmetic full-level affine j-cover is the pullback of its compactification. -/
theorem compactFull_affineJ_pullback :
    IsPullback (fullProjectiveJ N p hg hl).toNormalization
      (goodPrimeAffineJ N p hg hl) (fullProjectiveJ N p hg hl).fromNormalization i := by
  have := fullProjectiveJ_affine N p hg hl
  exact finite_open_relativeNormalization_pullback (goodPrimeAffineJ N p hg hl) i

variable (G : Subgroup (GL (Fin 2) (ZMod N)))

/-- The arithmetic coarse affine j-cover is the pullback of the quotient compactification. -/
theorem arithmeticXG_affineJ_pullback :
    IsPullback (coarseProjectiveJ N p G hg hl).toNormalization
      (coarseAffineJ N p G hg hl) (coarseProjectiveJ N p G hg hl).fromNormalization i := by
  let f := coarseAffineJ N p G hg hl
  have : IsFinite f := coarseAffineJ_finite N p G hg hl
  have : IsAffineHom (f ≫ i) := IsAffineHom.of_comp _ (projectiveLine R ↘ Spec (.of R))
  exact finite_open_relativeNormalization_pullback f i

#print axioms compactFull_affineJ_pullback
#print axioms arithmeticXG_affineJ_pullback

end
end Theorem13
