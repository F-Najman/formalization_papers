import Theorem12GammaOne

/-! # The supersingular points of the fine modular open -/

open AlgebraicGeometry CategoryTheory Opposite
open TauCeti TauCeti.AlgebraicGeometry EllipticCurveGeom WeierstrassCurve
open NajmanSupersingular NajmanSupersingular.YOneModel IgusaPrincipalMass SectionFive

namespace Paper63.GammaOne

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K]
  {N : ℕ} [NeZero N] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Points of the fine open whose elliptic curve in the universal Tate coordinates is
supersingular. This condition makes no choice of supersingular isomorphism-class representatives. -/
abbrev SupersingularOpenPoints :=
  {x : baseField K ⟶ geometricCurve N K //
    x ≫ structureMap N K = 𝟙 _ ∧ (pointTateCurve N K x).IsSupersingular p}

variable (hK : (N : K) ≠ 0) (hN : 4 ≤ N)

set_option backward.isDefEq.respectTransparency false in
omit [IsAlgClosed K] in
private theorem mem_classifiedPoints_pointTateCurve {x : baseField K ⟶ geometricCurve N K}
    (hx : x ≫ structureMap N K = 𝟙 _) :
    x ∈ gammaOneClassifiedPoints (pointTateCurve N K x) hK hN := by
  obtain ⟨P, f, hP, hmark, hfx⟩ := exists_classifying_of_fieldPoint N K hN x hx
  let e := ModuliProblem.gammaOneRepresentableBy
    (hN := fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr hK) hN
  change x ∈ Set.range _
  refine ⟨e.homEquiv f, ?_⟩
  change (e.homEquiv.symm (e.homEquiv f)).base = x
  rwa [Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Classification exhausts the intrinsic supersingular locus of the fine open. -/
def supersingularSectionsEquivOpenPoints :
    TheoremTwelve.SupersingularSections hK hN p ≃ SupersingularOpenPoints (K := K) (N := N) p :=
  Equiv.subtypeEquivRight fun x ↦ by
    constructor
    · rintro ⟨W, hW⟩
      have hx := section_of_mem_gammaOneClassifiedPoints W.equation hK hN ⟨x, hW⟩
      have hxClass := mem_classifiedPoints_pointTateCurve hK hN hx
      have hWj := TheoremTwelve.classified_j hK hN W.equation ⟨x, hW⟩
      have hxj := TheoremTwelve.classified_j hK hN (pointTateCurve N K x) ⟨x, hxClass⟩
      obtain ⟨u, hu⟩ := W.equation.exists_variableChange_of_j_eq _ (hWj.symm.trans hxj)
      refine ⟨hx, ?_⟩
      rw [← hu, isSupersingular_variableChange_iff]
      exact W.supersingular
    · rintro ⟨hx, hss⟩
      exact ⟨⟨pointTateCurve N K x, inferInstance, hss⟩,
        mem_classifiedPoints_pointTateCurve hK hN hx⟩

include hK hN in
/-- The intrinsic supersingular locus on the fine open has the Eichler mass count. -/
theorem card_supersingularOpenPoints :
    (Nat.card (SupersingularOpenPoints (K := K) (N := N) p) : ℚ) =
      ((p : ℚ) - 1) * primitiveCount N / 24 := by
  rw [← Nat.card_congr (supersingularSectionsEquivOpenPoints p hK hN)]
  exact TheoremTwelve.card_supersingularSections hK hN p

end
end Paper63.GammaOne

#print axioms Paper63.GammaOne.supersingularSectionsEquivOpenPoints
#print axioms Paper63.GammaOne.card_supersingularOpenPoints
