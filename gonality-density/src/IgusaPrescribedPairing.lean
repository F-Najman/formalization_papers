import IgusaPrescribedGoodReduction
import IgusaPrescribedAllComponents

/-! # The prescribed Weil-pairing components of the full tame modular curve -/
open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry ModuliProblem IgusaFullLevelUniversal
open IgusaMarkedTower IgusaPrincipalMass NajmanSupersingular
namespace IgusaPrescribedPairing
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq

variable {K : Type} [Field K] [IsAlgClosed K] {p N : ℕ} [Fact p.Prime] [CharP K p] [NeZero N]
private abbrev Marks (W : WeierstrassCurve K) [W.IsElliptic] := (gamma (Spec (.of K)) N).obj (op (weierstrassEllObj W))
variable (hn : (N : K) ≠ 0) (h3 : 3 ≤ N)

include p h3 in
/-- Two full tame markings have the same Weil value exactly when their
classifying points belong to the same geometric component. -/
theorem fullLevelWeilPairing_eq_iff_component_all_tame
    (W V : WeierstrassCurve K) [W.IsElliptic] [V.IsElliptic] (α : Marks (N := N) W) (β : Marks (N := N) V) :
    fullLevelWeilPairing W N hn α = fullLevelWeilPairing V N hn β ↔
      ConnectedComponents.mk (classifyFullLevel α (closedPoint K)) =
        ConnectedComponents.mk (classifyFullLevel β (closedPoint K)) :=
  pairing_eq_iff_component_all_tame_of_goodReduction (p := p) hn h3
    (hasGoodReductionWeilSpecialization hn h3) W V α β

include p h3 in
/-- A prescribed primitive Weil root cuts out a unique component, at
every fine level prime to the characteristic. -/
theorem existsUnique_component_of_prescribed_weilPairing
    (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    ∃! C : ConnectedComponents (fullLevelScheme K N),
      ∀ (V : WeierstrassCurve K) [V.IsElliptic] (β : Marks (N := N) V),
        fullLevelWeilPairing V N hn β = ζ ↔ ConnectedComponents.mk (classifyFullLevel β (closedPoint K)) = C :=
  existsUnique_component_of_root_of_goodReduction (p := p) hn h3 (hasGoodReductionWeilSpecialization hn h3) ζ hζ

/-- On the marked component the fixed-pairing supersingular set identifies
with the actual supersingular centers by evaluation at the ground-field point. -/
def prescribedSupersingularCentersEquiv (T : Mark K p N) :
    SupersingularPoints K p N T.tame (fullLevelWeilPairing T.model.equation N T.tame T.marking) ≃
      T.SupersingularPointsOn :=
  supersingularCentersEquiv_of_goodReduction T (hasGoodReductionWeilSpecialization T.tame T.fine)

#print axioms hasGoodReductionWeilSpecialization
#print axioms fullLevelWeilPairing_eq_iff_component_all_tame
#print axioms existsUnique_component_of_prescribed_weilPairing
#print axioms prescribedSupersingularCentersEquiv
end
end IgusaPrescribedPairing

