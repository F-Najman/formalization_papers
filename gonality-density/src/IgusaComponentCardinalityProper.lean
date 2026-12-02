import IgusaAllTameExactMass
import IgusaFourCompactifiedMass

/-! # Exact supersingular counts on every affine and proper full-level component -/

open AlgebraicGeometry CategoryTheory IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open IgusaPrincipalMass IgusaMarkedTower IgusaFullLevelUniversal NajmanSupersingular

namespace IgusaAllTame
noncomputable section

variable {K : Type} [Field K] {N : ℕ} [NeZero N]
private abbrev Y := fullLevelScheme K N
variable (hN : (N : K) ≠ 0) (h3 : 3 ≤ N)
private abbrev C := fullLevelNormalCompactification K N hN h3

/-- A scheme-theoretic center of a (K)-valued supersingular full-level point. -/
def IsSupersingularCenter (p : ℕ) (y : Y (K := K) (N := N)) : Prop :=
  ∃ (s : SupersingularModel K p) (α : MarkingOf N s),
    classifyFullLevel (X := weierstrassEllObj s.equation) α (closedPoint K) = y

/-- All supersingular centers on the affine component through an arbitrary point. -/
def affineSupersingularCenters (p : ℕ) (x : Y (K := K) (N := N)) :=
  {y : Y (K := K) (N := N) // y ∈ connectedComponent x ∧ IsSupersingularCenter p y}

/-- All supersingular centers on the proper component through an arbitrary point,
defined as images of the marked supersingular interior. -/
def properSupersingularCenters (p : ℕ) (z : (C hN h3).Xbar) :=
  {w : (C hN h3).Xbar // w ∈ connectedComponent z ∧
    w ∈ Set.range (fun y : {y : Y (K := K) (N := N) // IsSupersingularCenter p y} ↦
      (C hN h3).j y.val)}

private theorem compactification_component_preimage (z : (C hN h3).Xbar) :
    ∃ x : Y (K := K) (N := N),
      (C hN h3).j ⁻¹' connectedComponent z = connectedComponent x := by
  let c := C hN h3
  have : IsLocallyNoetherian c.Xbar := LocallyOfFiniteType.isLocallyNoetherian c.p
  have : IsNormalScheme c.Xbar := fullLevelNormalCompactification_normal K N hN h3
  have : IsDominant c.j := fullLevelNormalCompactification_dominant K N hN h3
  obtain ⟨x, _, hx⟩ := IgusaLevelFour.denseOpen_preimage_connectedComponent c.j z
  exact ⟨x, hx⟩

private def properSupersingularCentersEquiv (p : ℕ)
    {x : Y (K := K) (N := N)} {z : (C hN h3).Xbar}
    (hx : (C hN h3).j ⁻¹' connectedComponent z = connectedComponent x) :
    affineSupersingularCenters p x ≃ properSupersingularCenters hN h3 p z := by
  let j := (C hN h3).j
  let f : affineSupersingularCenters p x → properSupersingularCenters hN h3 p z :=
    fun y ↦ ⟨j y.val, by
      change y.val ∈ j ⁻¹' connectedComponent z
      rw [hx]
      exact y.property.1,
      ⟨⟨y.val, y.property.2⟩, rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    exact Subtype.ext (j.isOpenEmbedding.injective (congrArg Subtype.val hab))
  · rintro ⟨_, hz, ⟨⟨y, hy⟩, rfl⟩⟩
    refine ⟨⟨y, ?_, hy⟩, rfl⟩
    change y ∈ j ⁻¹' connectedComponent z at hz
    rwa [hx] at hz

variable [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

include hN h3 in
/-- Every component of the smooth full-level scheme has the exact principal-level
supersingular mass. The point specifying the component can be arbitrary. -/
theorem affine_component_mass (x : Y (K := K) (N := N)) :
    12 * Nat.card (affineSupersingularCenters p x) = (p - 1) * IgusaGonality.principalIndex N := by
  obtain ⟨T, hT⟩ := exists_mark_on_component (p := p) hN h3 x
  let e : affineSupersingularCenters p x ≃ T.SupersingularPointsOn :=
    Equiv.subtypeEquivRight fun y ↦ by
      change (y ∈ connectedComponent x ∧ IsSupersingularCenter p y) ↔
        (y ∈ componentOpen K N T.tame T.fine T.point ∧ IsSupersingularCenter p y)
      rw [← SetLike.mem_coe, componentOpen_coe, hT]
  rw [Nat.card_congr e]
  exact exact_component_mass T

include hN h3 in
theorem card_affineSupersingularCenters (x : Y (K := K) (N := N)) :
    Nat.card (affineSupersingularCenters p x) = (p - 1) * IgusaGonality.principalIndex N / 12 := by
  rw [← affine_component_mass (p := p) hN h3 x, Nat.mul_comm, Nat.mul_div_cancel _ (by decide)]

/-- Every component of the proper normal compactification has the exact principal-level
supersingular mass. This applies when the point specifying the component is a cusp. -/
theorem proper_component_mass (z : (C hN h3).Xbar) :
    12 * Nat.card (properSupersingularCenters hN h3 p z) = (p - 1) * IgusaGonality.principalIndex N := by
  obtain ⟨x, hx⟩ := compactification_component_preimage hN h3 z
  rw [← Nat.card_congr (properSupersingularCentersEquiv hN h3 p hx)]
  exact affine_component_mass (p := p) hN h3 x

theorem card_properSupersingularCenters (z : (C hN h3).Xbar) :
    Nat.card (properSupersingularCenters hN h3 p z) =
      (p - 1) * IgusaGonality.principalIndex N / 12 := by
  rw [← proper_component_mass (p := p) hN h3 z, Nat.mul_comm, Nat.mul_div_cancel _ (by decide)]

#print axioms card_affineSupersingularCenters
#print axioms card_properSupersingularCenters

end
end IgusaAllTame
