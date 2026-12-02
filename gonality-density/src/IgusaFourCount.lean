import IgusaFourCountPoints
import IgusaFourSpecialization

/-! # Supersingular centers on the conic component of full level four -/

open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry IgusaFullLevelUniversal IgusaPrincipalMass
open IgusaMarkedTower

namespace IgusaLevelFour

noncomputable section

variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] (p : ℕ)

omit [IsAlgClosed K] in
private theorem four_ne_zero_count : (4 : K) ≠ 0 := by
  simpa only [show (2 : K)^2 = 4 by norm_num] using pow_ne_zero 2 (NeZero.ne (2 : K))

private abbrev fullLevelStructureMap : fullLevelScheme K 4 ⟶ Spec (.of K) :=
  (fullLevelSchemeOver K 4 (four_ne_zero_count K) (by decide)).hom

/-- The selected component is the one through the generic conic classifying point. -/
abbrev conicGenericImage : fullLevelScheme K 4 :=
  conicClassifyingMap K (closedPoint (RatFunc K))

/-- A center of an actual supersingular full level-four K-point. -/
def IsLevelFourSupersingularCenter (y : fullLevelScheme K 4) : Prop :=
  ∃ (s : SupersingularModel K p) (α : MarkingOf 4 s),
    classifyFullLevel α (closedPoint K) = y

/-- All supersingular centers on the connected component through a chosen point. -/
abbrev LevelFourSupersingularCenters (x : fullLevelScheme K 4) :=
  {y : fullLevelScheme K 4 // y ∈ connectedComponent x ∧ IsLevelFourSupersingularCenter K p y}

/-- The center in the full level scheme of the conic parameter. -/
def conicClassifyingCenter (t : SmoothConicParameter K) : fullLevelScheme K 4 :=
  conicOpenClassifyingMap K (conicOpenPoint K t (closedPoint K))

private theorem conicClassifyingPoint_over (t : SmoothConicParameter K) :
    (conicOpenPoint K t ≫ conicOpenClassifyingMap K) ≫ fullLevelStructureMap K = 𝟙 _ := by
  rw [Category.assoc, fullLevelStructureMap, conicOpenClassifyingMap_over]
  exact conicOpenPoint_over K t

private theorem conicClassifyingCenter_supersingular_iff (hp : p ≠ 0)
    (t : SmoothConicParameter K) :
    IsLevelFourSupersingularCenter K p (conicClassifyingCenter K t) ↔
      (legendre (conicLegendreValue t.val)).IsSupersingular p := by
  simpa only [IsLevelFourSupersingularCenter, conicClassifyingCenter, conicOpenPoint,
    conicOpenSpecialEquation, conicOpenEvaluation_parameter, scaledLegendre_one] using
    conicOpenClassifyingMap_supersingular_iff K hp (conicOpenEvaluation K t)

variable
  (himm : IsOpenImmersion (conicOpenClassifyingMap K))
  (hrange : Set.range (conicOpenClassifyingMap K) = connectedComponent (conicGenericImage K))

include himm hrange

/-- The chart's supersingular parameters correspond exactly to the scheme-theoretic
supersingular centers on the selected component. -/
def supersingularConicCentersEquiv (hp : p ≠ 0) (x : fullLevelScheme K 4)
    (hx : x ∈ connectedComponent (conicGenericImage K)) :
    SupersingularConicParameter K p ≃ LevelFourSupersingularCenters K p x := by
  letI := himm
  have hr : Set.range (conicOpenClassifyingMap K) = connectedComponent x :=
    hrange.trans (connectedComponent_eq hx)
  let center (t : SupersingularConicParameter K p) : LevelFourSupersingularCenters K p x :=
    ⟨conicClassifyingCenter K t.val, ⟨by
      rw [← hr]
      exact ⟨conicOpenPoint K t.val (closedPoint K), rfl⟩,
      (conicClassifyingCenter_supersingular_iff K p hp t.val).mpr t.property⟩⟩
  refine Equiv.ofBijective center ⟨?_, ?_⟩
  · intro t u he
    have htu : conicClassifyingCenter K t.val = conicClassifyingCenter K u.val :=
      congrArg Subtype.val he
    have heq := (comp_eq_comp_iff_of_section
      (conicClassifyingPoint_over K t.val) (conicClassifyingPoint_over K u.val) (𝟙 _)
      (closedPoint K)).mpr (by
        rw [Subsingleton.elim ((𝟙 (Spec (.of K))) (closedPoint K)) (closedPoint K)]
        exact htu)
    simp only [Category.id_comp] at heq
    have htu' : conicOpenPoint K t.val = conicOpenPoint K u.val :=
      (cancel_mono (conicOpenClassifyingMap K)).mp heq
    exact Subtype.ext (conicOpenPoint_injective K htu')
  · intro y
    obtain ⟨s, α, hα⟩ := y.property.2
    have hsub : Set.range (classifyFullLevel α) ⊆ Set.range (conicOpenClassifyingMap K) := by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z (closedPoint K), hα, hr]
      exact y.property.1
    let g : Spec (.of K) ⟶ Spec (.of (ConicOpenRing K)) :=
      IsOpenImmersion.lift (conicOpenClassifyingMap K) (classifyFullLevel α) hsub
    have hg : g ≫ conicOpenClassifyingMap K = classifyFullLevel α :=
      IsOpenImmersion.lift_fac _ _ _
    have hgK : g ≫ conicChartStructureMap K = 𝟙 _ := by
      have hstructure : conicOpenClassifyingMap K ≫ fullLevelStructureMap K =
          conicChartStructureMap K := conicOpenClassifyingMap_over K
      rw [← hstructure, ← Category.assoc, hg]
      exact classifyFullLevel_comp_structure (K := K) (N := 4) (four_ne_zero_count K) (by decide) α
    obtain ⟨t, ht⟩ := exists_conicOpenPoint K g hgK
    have he : conicClassifyingCenter K t = y.val := by
      have ht' := (congrArg (· ≫ conicOpenClassifyingMap K) ht).trans hg
      exact (congrArg (fun f : Spec (.of K) ⟶ fullLevelScheme K 4 ↦
        f (closedPoint K)) ht').trans hα
    exact ⟨⟨t, (conicClassifyingCenter_supersingular_iff K p hp t).mp
      ⟨s, α, hα.trans he.symm⟩⟩, Subtype.ext he⟩

variable [Fact p.Prime] [CharP K p]

/-- The exact number of supersingular centers on the selected tame level-four component. -/
theorem card_levelFourSupersingularCenters (x : fullLevelScheme K 4)
    (hx : x ∈ connectedComponent (conicGenericImage K)) :
    Nat.card (LevelFourSupersingularCenters K p x) = 2 * (p - 1) := by
  have hp : p.Prime := Fact.out
  rw [← Nat.card_congr (supersingularConicCentersEquiv K p himm hrange hp.ne_zero x hx)]
  apply card_supersingularConicParameter_of_ne_two (K := K)
  intro h
  have hh : (p : K) = 0 := CharP.cast_eq_zero K p
  rw [h, Nat.cast_ofNat] at hh
  exact NeZero.ne (2 : K) hh

/-- The supersingular center count for every marked tower on the selected component. -/
theorem supersingularCount_levelFour (T : Mark K p 4)
    (hT : T.point ∈ connectedComponent (conicGenericImage K)) :
    T.supersingularCount = 2 * (p - 1) := by
  let e : T.SupersingularPointsOn ≃ LevelFourSupersingularCenters K p T.point :=
    Equiv.subtypeEquivRight fun y ↦ by
      change (_ ∈ componentOpen K 4 T.tame T.fine T.point ∧ _) ↔ _
      rw [← SetLike.mem_coe, componentOpen_coe]
      rfl
  exact (Nat.card_congr e).trans
    (card_levelFourSupersingularCenters K p himm hrange T.point hT)

/-- A supersingular mark exists on the tame component through any specified point of
the selected component. -/
theorem exists_mark_on_levelFour_component (x : fullLevelScheme K 4)
    (hx : x ∈ connectedComponent (conicGenericImage K)) :
    ∃ T : Mark K p 4, connectedComponent T.point = connectedComponent x := by
  have hc := card_levelFourSupersingularCenters K p himm hrange x hx
  have hp := (Fact.out : p.Prime).one_lt
  have hn : Nonempty (LevelFourSupersingularCenters K p x) :=
    (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (LevelFourSupersingularCenters K p x))).1
  obtain ⟨y, hy, s, α, hα⟩ := hn
  let T : Mark K p 4 := ⟨four_ne_zero_count K, by decide, ⟨s, α⟩⟩
  have hm : T.point = y := hα
  exact ⟨T, hm ▸ (connectedComponent_eq hy).symm⟩

/-- The positive Igusa levels on the selected component have gonality equal to their
degree over its rational tame base. -/
theorem levelFour_gonality (T : Mark K p 4)
    (hT : T.point ∈ connectedComponent (conicGenericImage K)) (n : ℕ) :
    gonality K (T.positive n).functionField = (p ^ (n + 1)).totient :=
  levelFour_gonality_of_count K T hT
    (supersingularCount_levelFour K p himm hrange T hT).ge n

/-- The selected component through any of its points admits a marked Igusa tower
with the exact gonality at every positive level. -/
theorem exists_levelFour_tower_gonality (x : fullLevelScheme K 4)
    (hx : x ∈ connectedComponent (conicGenericImage K)) :
    ∃ T : Mark K p 4, connectedComponent T.point = connectedComponent x ∧
      ∀ n : ℕ, gonality K (T.positive n).functionField = (p ^ (n + 1)).totient := by
  obtain ⟨T, hT⟩ := exists_mark_on_levelFour_component K p himm hrange x hx
  have ht : T.point ∈ connectedComponent (conicGenericImage K) := by
    rw [connectedComponent_eq hx, ← hT]
    exact mem_connectedComponent
  exact ⟨T, hT, levelFour_gonality K p himm hrange T ht⟩

#print axioms supersingularConicCentersEquiv
#print axioms supersingularCount_levelFour
#print axioms exists_mark_on_levelFour_component
#print axioms levelFour_gonality
#print axioms exists_levelFour_tower_gonality

end

end IgusaLevelFour
