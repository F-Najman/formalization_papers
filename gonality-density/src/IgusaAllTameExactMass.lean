import IgusaGenericOrientationDiagonal
import IgusaComponentCardinalityGenericMark
import IgusaComponentCardinality
import IgusaAllTameDescent

/-! # Exact supersingular counts on the geometric full-level components -/
open AlgebraicGeometry CategoryTheory IsLocalRing TauCeti TauCeti.AlgebraicGeometry
open IgusaTameComponents IgusaTameForgetOne IgusaPrincipalMass IgusaFullLevelUniversal
open IgusaGenericOrientation IgusaGenericComponent IgusaTameAction IgusaMarkedTower IgusaGonality
namespace IgusaAllTame
noncomputable section
variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N] [Fact p.Prime] [CharP K p]
local notation "Y₁" => NajmanSupersingular.YOneModel.geometricCurve N K
local notation "X" => fullLevelScheme K N
local notation "D" => (ZMod N)ˣ

omit [IsAlgClosed K] in
private theorem card_le_of_generic_fibre (hN : (N : K) ≠ 0) (h4 : 4 ≤ N)
    [IrreducibleSpace Y₁] (y : Y₁) (hy : y = genericPoint Y₁)
    {c : X} (hc : DiagonalOrbit hN (by omega) c)
    {L : Type} [Field L] [Algebra ((Y₁).residueField y) L] [Normal ((Y₁).residueField y) L]
    (a : D → (Spec (.of L) ⟶ X))
    (hbase : ∀ d, a d ≫ forgetOne K N hN h4 = Spec.map (CommRingCat.ofHom
      (algebraMap ((Y₁).residueField y) L)) ≫ (Y₁).fromSpecResidueField y)
    (hsep : ∀ u v (σ : L ≃ₐ[(Y₁).residueField y] L),
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a u = a v → u = v) :
    N.totient ≤ Nat.card (ConnectedComponents X) := by
  let center (d : D) : X := a d (closedPoint L)
  let orbit (d : D) : ConnectedComponents X := ConnectedComponents.mk ((diagIso hN (by omega) d).hom c)
  have horbit : Function.Surjective orbit := by
    intro q
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe q
    obtain ⟨d,hd⟩ := hc x
    exact ⟨d,ConnectedComponents.coe_eq_coe'.mpr hd⟩
  let : Finite (ConnectedComponents X) := Finite.of_surjective orbit horbit
  have above (d : D) : forgetOne K N hN h4 (center d) = genericPoint Y₁ :=
    (congrArg (fun m : Spec (.of L) ⟶ Y₁ => m (closedPoint L)) (hbase d)).trans
      (((Y₁).fromSpecResidueField_apply y _).trans hy)
  have hi : Function.Injective (fun d : D => ConnectedComponents.mk (center d)) := by
    intro u v he
    have H := eq_of_generic_component hN h4 (above u) (above v) he
    obtain ⟨σ,hσ⟩ := IgusaGeometricFibre.exists_conjugate (forgetOne K N hN h4) y
      (a u) (a v) (hbase u) ((hbase v).trans (hbase u).symm) H
    exact hsep u v σ hσ
  simpa only [Nat.card_eq_fintype_card (α := D), ZMod.card_units_eq_totient] using
    (Nat.card_le_card_of_injective (fun d : D => ConnectedComponents.mk (center d)) hi)

include p in
/-- There are exactly φ(N) geometric components. Rescaling the second basis vector
enumerates them, and distinct determinants have distinct generic points. -/
theorem card_geometric_components (hN : (N : K) ≠ 0) (h4 : 4 ≤ N) :
    Nat.card (ConnectedComponents X) = N.totient := by
  let : IsIntegral Y₁ := IgusaTameConnected.yOne_integral K p N h4
    ((not_congr (CharP.cast_eq_zero_iff K p N)).mp hN)
  obtain ⟨c,hc⟩ := exists_diagonalOrbit (p := p) hN h4
  let y := genericPoint Y₁
  let L := AlgebraicClosure (firstMarkResidue y)
  obtain ⟨W,hW,β,α,hbase,hfirst,_⟩ := exists_weierstrassMark_on_component hN h4 y c
  let a (d : D) : Spec (.of L) ⟶ X := classifyFullLevel (changeMark (secondDiagonal N d) α)
  have hover (d : D) : a d ≫ forgetOne K N hN h4 =
      Spec.map (CommRingCat.ofHom (algebraMap (firstMarkResidue y) L)) ≫ (Y₁).fromSpecResidueField y :=
    (forget_diagonal hN h4 α d).trans hbase
  have hlo : N.totient ≤ Nat.card (ConnectedComponents X) := by
    apply card_le_of_generic_fibre hN h4 y rfl hc a hover
    intro u v σ he
    exact secondDiagonal_eq_of_classifying_conjugacy hN h4 W (firstMarkResidueBase y)
      σ α β hfirst u v he
  let orbit (d : D) : ConnectedComponents X := ConnectedComponents.mk ((diagIso hN (by omega) d).hom c)
  exact (Nat.card_congr (Equiv.ofBijective orbit (diagonal_componentOrbit_bijective hN (by omega) hc hlo c))).symm.trans
    ((Nat.card_eq_fintype_card (α := D)).trans (ZMod.card_units_eq_totient N))

/-- The denominator-cleared componentwise mass formula, including every tame level N ≥ 3. -/
theorem exact_component_mass (T : Mark K p N) :
    12 * T.supersingularCount = (p-1) * principalIndex N := by
  classical
  by_cases h : N = 3
  · subst N
    rw [IgusaLevelThreeGonality.supersingularCount, IgusaLevelThreeBinary.principalIndex_three, mul_comm]
  have h4 : 4 ≤ N := by have := T.fine; omega
  obtain ⟨c,hc⟩ := exists_diagonalOrbit (p := p) T.tame h4
  exact count_eq_of_diagonalOrbit T hc (card_geometric_components (p := p) T.tame h4).ge

/-- All supersingular centers on the selected geometric component, with every full
tame marking allowed, counted exactly once. -/
theorem exact_supersingularCount (T : Mark K p N) :
    T.supersingularCount = (p-1) * principalIndex N / 12 := by
  rw [← exact_component_mass T, Nat.mul_comm, Nat.mul_div_cancel _ (by decide)]

#print axioms card_geometric_components
#print axioms exact_component_mass
#print axioms exact_supersingularCount
end
end IgusaAllTame
