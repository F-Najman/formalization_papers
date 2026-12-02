import IgusaFourSpecialization
import IgusaFourCountPoints

/-! # Marked points of the fixed level-four component over smooth Legendre parameters -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaPrincipalMass

namespace IgusaLevelFour
noncomputable section

variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]

private abbrev fieldFamily (W : WeierstrassCurve K) [W.IsElliptic] : EllObj (Spec (.of K)) :=
  EllObj.mk (Spec (.of K)) (𝟙 _) W.toEllipticCurveGeom

private abbrev marking (W : WeierstrassCurve K) [W.IsElliptic] :=
  (ModuliProblem.gamma (Spec (.of K)) 4).obj (op (fieldFamily K W))

omit [IsAlgClosed K] [NeZero (2 : K)] in
private theorem exists_marking_of_equation_eq {W V : WeierstrassCurve K} [W.IsElliptic]
    [V.IsElliptic] (h : W = V) (α : marking K W) :
    ∃ β : marking K V, classifyFullLevel β = classifyFullLevel α := by
  subst V
  exact ⟨α, rfl⟩

/-- Each smooth Legendre equation acquires an actual marking by specializing the fixed
global marking on the conic chart. -/
theorem exists_conicOpenSpecialMark_of_smooth (l : K) [(scaledLegendre 1 l).IsElliptic] :
    ∃ (t : SmoothConicParameter K) (α : marking K (scaledLegendre 1 l)),
      conicLegendreValue t.val = l ∧
        classifyFullLevel α = conicOpenPoint K t ≫ conicOpenClassifyingMap K := by
  obtain ⟨_, h0, h1⟩ := (isElliptic_scaledLegendre_iff_ne_zero 1 l (NeZero.ne (2 : K))).mp
    (inferInstance : (scaledLegendre 1 l).IsElliptic)
  let a := (conicFibreEquivBoolPair (NeZero.ne (2 : K)) h0 h1).symm (false, false)
  let t : SmoothConicParameter K := ⟨a.val, a.property.1,
    by rw [a.property.2]; exact h0, by rw [a.property.2]; exact h1⟩
  let f := conicOpenEvaluation K t
  have ht : conicLegendreValue t.val = l := a.property.2
  have hw : conicOpenSpecialEquation K f = scaledLegendre 1 l :=
    congrArg (scaledLegendre 1) ((conicOpenEvaluation_parameter K t).trans ht)
  obtain ⟨α, hα⟩ := exists_marking_of_equation_eq K hw (conicOpenSpecialMark K f)
  exact ⟨t, α, ht, hα.trans (conicOpenSpecialMark_classifies K f)⟩

/-- The selected component has a marked supersingular point from every smooth
supersingular Legendre parameter. -/
theorem exists_conicMark_of_supersingular {p : ℕ} [Fact p.Prime] [CharP K p]
    (l : K) [(scaledLegendre 1 l).IsElliptic] (hs : (scaledLegendre 1 l).IsSupersingular p) :
    ∃ T : IgusaMarkedTower.Mark K p 4,
      T.model.equation = scaledLegendre 1 l ∧
      T.point ∈ connectedComponent (conicClassifyingMap K (closedPoint (RatFunc K))) := by
  obtain ⟨t, α, _, hα⟩ := exists_conicOpenSpecialMark_of_smooth K l
  let s : SupersingularModel K p := ⟨scaledLegendre 1 l, inferInstance, hs⟩
  have h4 : (4 : K) ≠ 0 := by
    simpa only [show (2 : K)^2 = 4 by norm_num] using pow_ne_zero 2 (NeZero.ne (2 : K))
  let T : IgusaMarkedTower.Mark K p 4 := ⟨by simpa using h4, by decide, ⟨s, α⟩⟩
  refine ⟨T, rfl, ?_⟩
  have hpoint : T.point = conicOpenClassifyingMap K (conicOpenPoint K t (closedPoint K)) :=
    congrArg (fun g : Spec (.of K) ⟶ fullLevelScheme K 4 ↦ g (closedPoint K)) hα
  rw [hpoint]
  exact conicOpenClassifyingMap_mem_component K _

/-- The conic component has a marked supersingular point in every odd prime characteristic. -/
theorem exists_conicMark {p : ℕ} [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2) :
    ∃ T : IgusaMarkedTower.Mark K p 4,
      T.point ∈ connectedComponent (conicClassifyingMap K (closedPoint (RatFunc K))) := by
  have hpos : 0 < Nat.card (SupersingularConicParameter K p) := by
    rw [card_supersingularConicParameter_of_ne_two hp2]
    have hp := (Fact.out : p.Prime).two_le
    omega
  have hn : Nonempty (SupersingularConicParameter K p) := by
    by_contra he
    have : IsEmpty (SupersingularConicParameter K p) := not_nonempty_iff.mp he
    exact hpos.ne' (by simp)
  obtain ⟨z⟩ := hn
  let l := conicLegendreValue z.val.val
  have h : (scaledLegendre 1 l).IsElliptic :=
    (isElliptic_scaledLegendre_iff_ne_zero _ _ (NeZero.ne (2 : K))).mpr
      ⟨one_ne_zero, z.val.property.2.1, z.val.property.2.2⟩
  have hs : (scaledLegendre 1 l).IsSupersingular p := by
    simpa only [scaledLegendre_one] using z.property
  obtain ⟨T, _, hT⟩ := exists_conicMark_of_supersingular K l hs
  exact ⟨T, hT⟩

#print axioms exists_conicOpenSpecialMark_of_smooth
#print axioms exists_conicMark_of_supersingular
#print axioms exists_conicMark

end
end IgusaLevelFour
