import Paper63Standalone71Quotient
import IgusaAllTameDescent
import IgusaPrescribedPairing

/-! # The prescribed geometric component in Lemma 7.1 -/

open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry ModuliProblem IgusaFullLevelUniversal
open IgusaMarkedTower IgusaPrincipalMass NajmanSupersingular

namespace Paper63
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 850000
attribute [local instance] Classical.decEq

variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N]
  [Fact p.Prime] [CharP K p]

/-- Every prescribed primitive Weil pairing selects a unique tame component,
represented by a supersingular marking from which the proper tower is constructed. -/
theorem lemma71_prescribed_component
    (hN : (N : K) ≠ 0) (h3 : 3 ≤ N)
    (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    ∃ T : Mark K p N, fullLevelWeilPairing T.model.equation N hN T.marking = ζ ∧
      ∀ (V : WeierstrassCurve K) [V.IsElliptic]
        (β : (gamma (Spec (.of K)) N).obj (op (weierstrassEllObj V))),
        fullLevelWeilPairing V N hN β = ζ ↔
          classifyFullLevel β (closedPoint K) ∈ connectedComponent T.point := by
  obtain ⟨Q, hQ, _⟩ :=
    IgusaPrescribedPairing.existsUnique_component_of_prescribed_weilPairing (p := p) hN h3 ζ hζ
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe Q
  obtain ⟨T, he⟩ := IgusaAllTame.exists_mark_on_component (p := p) hN h3 x
  have hm : x ∈ connectedComponent T.point := he.symm ▸ mem_connectedComponent
  have hcomp : ConnectedComponents.mk T.point = Q :=
    ((ConnectedComponents.coe_eq_coe').mpr hm).symm.trans hx
  refine ⟨T, (hQ T.model.equation T.marking).mpr hcomp, ?_⟩
  intro V _ β
  rw [hQ V β, ← hcomp]
  exact ConnectedComponents.coe_eq_coe'

#print axioms lemma71_prescribed_component

end
end Paper63
