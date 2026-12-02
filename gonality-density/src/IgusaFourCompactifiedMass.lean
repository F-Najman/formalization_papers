import IgusaLevelFourMass
import IgusaPrincipalMassCompactification
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk

/-! # Supersingular centers on the proper full level-four curve -/

open AlgebraicGeometry CategoryTheory Set Topology
open TauCeti TauCeti.AlgebraicGeometry IgusaPrincipalMass

namespace IgusaLevelFour

noncomputable section

/-- A dense open immersion into a locally Noetherian normal scheme meets each
connected component in a single nonempty connected component. -/
theorem denseOpen_preimage_connectedComponent {X Y : Scheme}
    [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (j : X ⟶ Y) [IsOpenImmersion j] [IsDominant j] (z : Y) :
    ∃ x : X, j x ∈ connectedComponent z ∧ j ⁻¹' connectedComponent z = connectedComponent x := by
  let c := irreducibleComponent z
  have hc : c ∈ irreducibleComponents Y := irreducibleComponent_mem_irreducibleComponents z
  have hz : z ∈ c := mem_irreducibleComponent
  have ho : IsOpen c :=
    isOpen_of_mem_irreducibleComponents_of_unique_minimalPrime_stalk (fun _ ↦ inferInstance) hc
  have hclosed : IsClosed c := isClosed_of_mem_irreducibleComponents c hc
  have hclopen : IsClopen c := ⟨hclosed, ho⟩
  have hzc : connectedComponent z = c :=
    (hclopen.connectedComponent_subset hz).antisymm (hc.1.isConnected.subset_connectedComponent hz)
  obtain ⟨x, hx⟩ := j.denseRange.exists_mem_open ho hc.1.nonempty
  have hpre := preimage_mem_irreducibleComponents hc j.isOpenEmbedding
    ⟨j x, hx, ⟨x, rfl⟩⟩
  have hpreClopen : IsClopen (j ⁻¹' c) :=
    ⟨hclosed.preimage j.continuous, ho.preimage j.continuous⟩
  rw [hzc]
  exact ⟨x, hx, (hpre.1.isConnected.subset_connectedComponent hx).antisymm
    (hpreClopen.connectedComponent_subset hx)⟩

/-- A dense open immersion into a locally Noetherian normal scheme gives a bijection
on connected components. -/
theorem denseOpen_bijective_connectedComponentsMap {X Y : Scheme}
    [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (j : X ⟶ Y) [IsOpenImmersion j] [IsDominant j] :
    Function.Bijective j.continuous.connectedComponentsMap := by
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    change ConnectedComponents.mk (j x) = ConnectedComponents.mk (j y) at hab
    obtain ⟨v, _, hpre⟩ := denseOpen_preimage_connectedComponent j (j y)
    have hx : x ∈ connectedComponent v :=
      hpre ▸ (ConnectedComponents.coe_eq_coe'.mp hab :
        x ∈ j ⁻¹' connectedComponent (j y))
    have hy : y ∈ connectedComponent v :=
      hpre ▸ (mem_connectedComponent : y ∈ j ⁻¹' connectedComponent (j y))
    exact ConnectedComponents.coe_eq_coe.mpr ((connectedComponent_eq hx).symm.trans
      (connectedComponent_eq hy))
  · intro a
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨x, hx, _⟩ := denseOpen_preimage_connectedComponent j z
    exact ⟨ConnectedComponents.mk x, ConnectedComponents.coe_eq_coe'.mpr hx⟩

variable (K : Type) [Field K] (h4 : (4 : K) ≠ 0)

/-- The proper normal compactification of the smooth full level-four scheme. -/
abbrev levelFourCompactification := fullLevelNormalCompactification K 4 h4 (by decide)

/-- The smooth interior of the proper full level-four curve induces a bijection on
connected components. -/
theorem compactification_bijective_connectedComponentsMap :
    Function.Bijective (levelFourCompactification K h4).j.continuous.connectedComponentsMap := by
  let C := levelFourCompactification K h4
  have : IsLocallyNoetherian C.Xbar := LocallyOfFiniteType.isLocallyNoetherian C.p
  have : IsNormalScheme C.Xbar := fullLevelNormalCompactification_normal K 4 h4 (by decide)
  have : IsDominant C.j := fullLevelNormalCompactification_dominant K 4 h4 (by decide)
  exact denseOpen_bijective_connectedComponentsMap C.j

private theorem compactification_component_preimage (z : (levelFourCompactification K h4).Xbar) :
    ∃ x : fullLevelScheme K 4,
      (levelFourCompactification K h4).j ⁻¹' connectedComponent z = connectedComponent x := by
  let C := levelFourCompactification K h4
  have : IsLocallyNoetherian C.Xbar := LocallyOfFiniteType.isLocallyNoetherian C.p
  have : IsNormalScheme C.Xbar := fullLevelNormalCompactification_normal K 4 h4 (by decide)
  have : IsDominant C.j := fullLevelNormalCompactification_dominant K 4 h4 (by decide)
  obtain ⟨x, _, hx⟩ := denseOpen_preimage_connectedComponent C.j z
  exact ⟨x, hx⟩

/-- Every proper level-four component meets the open modular curve in exactly the image
of one affine connected component. -/
theorem compactification_component_intersection (z : (levelFourCompactification K h4).Xbar) :
    ∃ x : fullLevelScheme K 4,
      (levelFourCompactification K h4).j '' connectedComponent x =
        connectedComponent z ∩ Set.range (levelFourCompactification K h4).j := by
  obtain ⟨x, hx⟩ := compactification_component_preimage K h4 z
  exact ⟨x, by rw [← hx, image_preimage_eq_inter_range]⟩

variable [IsAlgClosed K] [NeZero (2 : K)] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The images of interior supersingular centers on the proper component through `z`. -/
def CompactifiedLevelFourSupersingularCenters (z : (levelFourCompactification K h4).Xbar) :=
  {w : (levelFourCompactification K h4).Xbar // w ∈ connectedComponent z ∧
    w ∈ Set.range (fun y : {y : fullLevelScheme K 4 // IsLevelFourSupersingularCenter K p y} ↦
      (levelFourCompactification K h4).j y.val)}

/-- Every component of the proper full level-four curve has exactly `2 * (p - 1)`
supersingular centers. -/
theorem card_compactifiedSupersingularCenters (z : (levelFourCompactification K h4).Xbar) :
    Nat.card (CompactifiedLevelFourSupersingularCenters K h4 p z) = 2 * (p - 1) := by
  let C := levelFourCompactification K h4
  obtain ⟨x, hx⟩ := compactification_component_preimage K h4 z
  let f : LevelFourSupersingularCenters K p x → CompactifiedLevelFourSupersingularCenters K h4 p z :=
    fun y ↦ ⟨C.j y.val, by
      change y.val ∈ C.j ⁻¹' connectedComponent z
      rw [hx]
      exact y.property.1,
      ⟨⟨y.val, y.property.2⟩, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      exact Subtype.ext (C.j.isOpenEmbedding.injective (congrArg Subtype.val hab))
    · rintro ⟨_, hz, ⟨⟨y, hy⟩, rfl⟩⟩
      refine ⟨⟨y, ?_, hy⟩, rfl⟩
      change y ∈ C.j ⁻¹' connectedComponent z at hz
      rwa [hx] at hz
  exact (Nat.card_congr (Equiv.ofBijective f hf).symm).trans (card_supersingularCenters K p x)

#print axioms denseOpen_bijective_connectedComponentsMap
#print axioms compactification_bijective_connectedComponentsMap
#print axioms compactification_component_intersection
#print axioms card_compactifiedSupersingularCenters

end

end IgusaLevelFour
