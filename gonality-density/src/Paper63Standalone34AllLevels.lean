import Paper63Standalone34
import Paper63Standalone34Moduli
import Theorem13bCompactInvariantArithmetic
import Theorem13bCriterionDimension
import Theorem13bGoodReduction

/-! # Lemma 3.4 on the arithmetic quotient of a fine auxiliary level -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open SectionFive.GoodPrime IgusaAuxiliaryModuli Theorem13
open scoped MatrixGroups

namespace Paper63Standalone34

noncomputable section

/-- At every positive level, the arithmetic quotient of a fine auxiliary level has the
supersingular lower bound of Lemma 3.4 and squared Frobenius agrees with its scalar diamond
at those points. Its affine moduli interpretation at the retained level is given by
`classifyRetained_eq_iff` and `classifyRetained_surjective`. -/
theorem lemma34_all_levels (N p : ℕ) [NeZero N] [Fact p.Prime]
    (G : Subgroup (GL (Fin 2) (ZMod N))) (hg : ¬ p ∣ N)
    (hs : (-1 : GL (Fin 2) (ZMod N)) ∈ G)
    (hd : G.map Matrix.GeneralLinearGroup.det = ⊤) :
    ∃ (M : ℕ) (hM : 4 ≤ M) (hNM : N ∣ M) (hpM : ¬ p ∣ M),
      let _ : NeZero M := ⟨by omega⟩
      let H := G.comap (reduceGL hNM)
      let f := arithmeticXGStructure M p H hpM hM
      IsProper f ∧ SmoothOfRelativeDimension 1 f ∧ GeometricallyIntegral f ∧
        ∃ A : Finset (SupersingularPoints M p H hpM hM),
          ((p : ℚ) - 1) * G.index / 12 ≤ A.card ∧
          ∀ z ∈ A, z.val ≫ Theorem11.primeFrobenius p 2 f =
            z.val ≫ (geometricDiamond M p H hpM hM).hom := by
  obtain ⟨M, hM, hNM, hpM, hs', hd', hidx⟩ := exists_fine_level G hg hs hd
  let _ : NeZero M := ⟨by omega⟩
  let H := G.comap (reduceGL hNM)
  obtain ⟨A, hA, hAgree⟩ := lemma34 M p H hpM hM hs' hd'
  rw [hidx] at hA
  let f := arithmeticXGStructure M p H hpM hM
  have : Smooth (pullback.snd f (Spec.algebraMap (DVR p) (ResidueField (DVR p)))) :=
    arithmeticXG_special_smooth M p H hpM hM
  exact ⟨M, hM, hNM, hpM, arithmeticXG_proper M p H hpM hM,
    arithmeticXG_smoothOfRelativeDimension_of_closed_smooth M p H hpM hM hd',
    arithmeticXG_geometricallyIntegral M p H hpM hM hd', A, hA, hAgree⟩

#print axioms lemma34_all_levels

end
end Paper63Standalone34
