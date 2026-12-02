import IgusaFourComponentIso
import IgusaFourCountTransport
import IgusaFourMarkOrbit
import IgusaFourClosedModel
import IgusaFourBaseTransport

/-! # Supersingular mass and Igusa gonality on every component at tame level four -/
open AlgebraicGeometry CategoryTheory IsLocalRing TauCeti TauCeti.AlgebraicGeometry
open IgusaTameAction IgusaFullLevelUniversal IgusaPrincipalMass IgusaMarkedTower
open scoped MatrixGroups
namespace IgusaLevelFour
noncomputable section
variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] (p : ℕ) [Fact p.Prime] [CharP K p]

omit [IsAlgClosed K] in
private theorem four_ne : (4 : K) ≠ 0 := by
  simpa only [show (2 : K)^2 = 4 by norm_num] using pow_ne_zero 2 (NeZero.ne (2 : K))

/-- The exact number of geometric supersingular centers on every connected component
of the smooth full level-four scheme in odd prime characteristic. -/
theorem card_supersingularCenters (x : fullLevelScheme K 4) :
    Nat.card (LevelFourSupersingularCenters K p x) = 2 * (p - 1) := by
  obtain ⟨W, hW, α, hα⟩ := exists_closedModel_mark_on K x
  obtain ⟨y, g, hy, hg⟩ := exists_conicChart_orbit_of_marking K (W := W) α
  let e := schemeIso (N := 4) (four_ne K) (by decide) g
  have hm : e.hom y ∈ connectedComponent x := hg ▸ hα
  have hcomp := connectedComponent_eq hm
  let eqCenters : LevelFourSupersingularCenters K p x ≃ LevelFourSupersingularCenters K p (e.hom y) :=
    Equiv.subtypeEquivRight fun z => and_congr_left fun _ => by rw [hcomp]
  exact (Nat.card_congr eqCenters).trans ((Nat.card_congr (centersEquivChangeMark K p (four_ne K) g y)).symm.trans
    (card_levelFourSupersingularCenters K p (conicOpenClassifyingMap_isOpenImmersion K)
      (conicOpenClassifyingMap_range K) y hy))

/-- The center count in the hypotheses of the Igusa descent lemmas. -/
theorem supersingularCount (T : Mark K p 4) : T.supersingularCount = 2 * (p - 1) := by
  let e : T.SupersingularPointsOn ≃ LevelFourSupersingularCenters K p T.point :=
    Equiv.subtypeEquivRight fun y ↦ by
      change (_ ∈ componentOpen K 4 T.tame T.fine T.point ∧ _) ↔ _
      rw [← SetLike.mem_coe, componentOpen_coe]
      rfl
  exact (Nat.card_congr e).trans (card_supersingularCenters K p T.point)

/-- The component mass in the principal-index normalization used by Lemma 7.3
and Corollary 7.4. At level four the index is 24. -/
theorem componentMass (T : Mark K p 4) :
    12 * T.supersingularCount = (p - 1) * IgusaGonality.principalIndex 4 := by
  rw [supersingularCount K p T, IgusaGonality.principalIndex_four]
  omega

/-- At every positive level the Igusa function field has gonality φ(pᵉ). -/
theorem gonality_positive (T : Mark K p 4) (n : ℕ) :
    gonality K (T.positive n).functionField = (p ^ (n + 1)).totient := by
  obtain ⟨S, g, hS, hg⟩ := exists_conicMark_orbit K T
  have hb := base_gonality_of_translate K T g hS (hg ▸ mem_connectedComponent)
  have he := T.gonality_eq_of_mass (by rw [hb, supersingularCount K p T]; simp) n
  simpa only [hb, mul_one] using he

/-- Every component admits a supersingular marking and the resulting tower
has the asserted gonality simultaneously at all positive levels. -/
theorem exists_tower_on_component (x : fullLevelScheme K 4) :
    ∃ T : Mark K p 4, connectedComponent T.point = connectedComponent x ∧
      ∀ n : ℕ, gonality K (T.positive n).functionField = (p ^ (n + 1)).totient := by
  have hc := card_supersingularCenters K p x
  have hp := (Fact.out : p.Prime).one_lt
  have hn := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (LevelFourSupersingularCenters K p x))).1
  obtain ⟨y, hy, s, α, hα⟩ := hn
  let T : Mark K p 4 := ⟨four_ne K, by decide, ⟨s, α⟩⟩
  have hm : T.point = y := hα
  exact ⟨T, hm ▸ (connectedComponent_eq hy).symm, gonality_positive K p T⟩

#print axioms card_supersingularCenters
#print axioms supersingularCount
#print axioms componentMass
#print axioms gonality_positive
#print axioms exists_tower_on_component
end
end IgusaLevelFour
