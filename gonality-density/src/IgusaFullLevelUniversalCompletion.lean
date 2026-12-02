import IgusaFullLevelUniversal
import IgusaHasseLocalCompletion
import IgusaPrimitiveChartBaseChange

/-!
# Pullback of the universal elliptic curve to a completed supersingular stalk
-/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry
open IgusaPrincipalMass IgusaPrimitiveChart IgusaHasseLocal IsLocalRing

namespace IgusaFullLevelUniversal

noncomputable section

universe u

variable {K : Type u} [Field K]
  (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)

/-- Every family carrying full level is the pointed pullback of the universal elliptic
curve along its classifying map. -/
def classifyFamilyPullback {X : EllObj (Spec (.of K))}
    (α : (ModuliProblem.gamma (Spec (.of K)) N).obj (op X))
    {g : X.base ⟶ fullLevelScheme K N} (hg : classifyFullLevel α = g) :
    FamilyPullback X.curve (universalFamily K N hN hlevel).curve g := by
  let e := (existsUnique_universalFamily K N hN hlevel α).exists.choose
  have he : e.base = g :=
    (existsUnique_universalFamily K N hN hlevel α).exists.choose_spec.1.trans hg
  refine ⟨e.total, ?_, ?_⟩
  · exact he ▸ e.isPullback
  · exact he ▸ e.zero_total

variable [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- At a marked supersingular point the Weierstrass equation with simple Hasse zero
is a pointed pullback of the universal elliptic family over the completed stalk. -/
theorem exists_completedSupersingularPullback
    (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
    (β : (ModuliProblem.gamma (Spec (.of K)) N).obj
      (op (EllObj.mk (Spec (.of K)) (𝟙 _) V.toEllipticCurveGeom))) :
    let x := (classifyFullLevel β) (closedPoint K)
    let A := (fullLevelScheme K N).presheaf.stalk x
    let D := AdicCompletion (maximalIdeal A) A
    let y : Spec (.of D) ⟶ fullLevelScheme K N :=
      Spec.map (CommRingCat.ofHom (algebraMap A D)) ≫ (fullLevelScheme K N).fromSpecStalk x
    ∃ (W : WeierstrassCurve D) (hW : W.IsElliptic),
      let _ : W.IsElliptic := hW
      Nonempty (FamilyPullback W.toEllipticCurveGeom
        (universalFamily K N hN hlevel).curve y) ∧ Irreducible (hasseCoeff p W) := by
  dsimp only
  obtain ⟨W, hW, α, hα, hHasse⟩ :=
    exists_hasse_uniformizer_at_supersingular_point p N hN hlevel V hss β
  let : W.IsElliptic := hW
  exact ⟨W, hW, ⟨classifyFamilyPullback N hN hlevel α hα⟩, hHasse⟩

#print axioms exists_completedSupersingularPullback

end

end IgusaFullLevelUniversal
