import Paper63RetainedCanonical
import Paper63Standalone34AllLevels

/-! Lemma 3.4 on a good-reduction model of the fixed rational projective modular curve. -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry
open SectionFive.GoodPrime IgusaAuxiliaryModuli Theorem13
open scoped MatrixGroups

namespace Paper63RetainedCanonical

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- At every retained level and good prime, the fixed rational projective curve has a
smooth proper model bearing the retained diamond. Its geometric special fibre contains
the required supersingular points where squared Frobenius agrees with this diamond. -/
theorem lemma34_fixed_rational_model (N p : ℕ) [NeZero N] [Fact p.Prime]
    (G : Subgroup (GL (Fin 2) (ZMod N))) (hpN : ¬ p ∣ N)
    (hs : (-1 : GL (Fin 2) (ZMod N)) ∈ G)
    (hd : G.map Matrix.GeneralLinearGroup.det = ⊤) :
    (rationalCurve N G).IsProjectiveOver ℚ ∧ Smooth (rationalCurveStructure N G) ∧
    ∃ (M : ℕ) (hM : 4 ≤ M) (hNM : N ∣ M) (hpM : ¬ p ∣ M),
      let _ : NeZero M := ⟨by omega⟩
      let H := G.comap (reduceGL hNM)
      let f := arithmeticXGStructure M p H hpM hM
      let η := Spec.algebraMap (DVR p) ℚ
      IsProper f ∧ SmoothOfRelativeDimension 1 f ∧ GeometricallyIntegral f ∧
      ∃ a : rationalCurve N G ≅ pullback η f,
        a.hom ≫ pullback.fst η f = rationalCurveStructure N G ∧
        (rationalCurveDiamond N G hd (retainedPrimeUnit N (p := p) hpN)).hom ≫ a.hom =
          a.hom ≫ (Paper63Standalone34.rationalDiamond M p H hpM hM).hom ∧
        ∃ A : Finset (Paper63Standalone34.SupersingularPoints M p H hpM hM),
          ((p : ℚ) - 1) * G.index / 12 ≤ A.card ∧
          ∀ z ∈ A, z.val ≫ Theorem11.primeFrobenius p 2 f =
            z.val ≫ (Paper63Standalone34.geometricDiamond M p H hpM hM).hom := by
  obtain ⟨M, hM, hNM, hpM, hProper, hSmooth, hIntegral, A, hCount, hAgree⟩ :=
    Paper63Standalone34.lemma34_all_levels N p G hpN hs hd
  let _ : NeZero M := ⟨by omega⟩
  refine ⟨rationalCurve_projective N G hd, rationalCurve_smooth N G,
    M, hM, hNM, hpM, hProper, hSmooth, hIntegral, goodGenericIso N G hd hNM hM hpM, ?_, ?_,
    A, hCount, hAgree⟩
  · exact goodGenericIso_over N G hd hNM hM hpM
  · exact goodGenericIso_diamond N G hd hNM hM hpM hpN

#print axioms lemma34_fixed_rational_model

end
end Paper63RetainedCanonical
