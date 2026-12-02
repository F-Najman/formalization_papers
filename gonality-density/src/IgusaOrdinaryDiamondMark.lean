import IgusaOrdinaryDiamondBound
import IgusaAuxiliaryOrdinaryCoarsePoints

/-! # Placing an ordinary elliptic curve on a marked fine component -/
open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry ModuliProblem WeierstrassCurve
open IgusaGonality IgusaMarkedTower IgusaPrincipalMass IgusaTameComponents IgusaTameAction
open IgusaFullLevelUniversal IgusaAuxiliaryModuli IgusaAuxiliaryOrdinary NajmanSupersingular
open scoped MatrixGroups
namespace IgusaMarkedTower.Mark
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [IsAlgClosed K] {p M : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero M] (T : Mark K p M)
local notation "S" => Spec (CommRingCat.of K)
private abbrev Marks (W : WeierstrassCurve K) [W.IsElliptic] (M : ℕ) [NeZero M] :=
  (gamma (Spec (.of K)) M).obj (op (weierstrassEllObj W))

theorem exists_equation_mark_on_component (h4 : 4 ≤ M) (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ α : Marks W M, classifyFullLevel (X := weierstrassEllObj W) α (closedPoint K) ∈ connectedComponent T.point := by
  classical
  obtain ⟨φ,hφ⟩ := W.toEllipticCurveGeom.exists_isFiberwiseInjective T.tame
  let α : Marks W M := (gammaNaiveToGamma S M).app _
    ((naiveLevelEquiv (weierstrassEllObj W)).symm ⟨φ,hφ⟩)
  obtain ⟨c,hc⟩ := IgusaAllTame.exists_diagonalOrbit (p := p) T.tame h4
  obtain ⟨d,hd⟩ := diagonal_moves_into T.tame T.fine hc (classifyFullLevel α (closedPoint K)) T.point
  exact ⟨changeMark (secondDiagonal M d) α, by rwa [classify_changeMark T.tame T.fine]⟩

omit [Fact p.Prime] [CharP K p] in
theorem ordinary_mark_avoids_supersingular (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : W.IsOrdinary p) (α : Marks W M) (z : T.SupersingularPointsOn) :
    classifyFullLevel (X := weierstrassEllObj W) α (closedPoint K) ≠ z.val := by
  rintro h
  obtain ⟨s,β,hβ⟩ := z.property.2
  have H := (comp_eq_comp_iff_of_section
    (classifyFullLevel_comp_structure T.tame T.fine α) (classifyFullLevel_comp_structure T.tame T.fine β)
    (𝟙 _) (closedPoint K)).mpr (by
      exact h.trans hβ.symm)
  have he : classifyFullLevel (X := weierstrassEllObj W) α = classifyFullLevel (X := weierstrassEllObj s.equation) β := by
    simpa only [Category.id_comp] using H
  have hj := j_eq_of_classifyFullLevel_eq (hN := T.tame) T.fine α β he
  obtain ⟨C,hC⟩ := s.equation.exists_variableChange_of_j_eq W hj.symm
  have hs : W.IsSupersingular p := hC ▸ ((isSupersingular_variableChange_iff C).mpr s.supersingular)
  exact (not_isSupersingular.mpr hW) hs

theorem ordinary_markedPositivePoint_avoids_supersingular (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : W.IsOrdinary p) (hO : IgusaOrdinaryScheme.IsGeometricallyOrdinary W.toEllipticCurveGeom p)
    (n : ℕ) (α : Marks W M) (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point)
    (g : FullGenerator W.toEllipticCurveGeom p (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of K)) n)
    (z : T.SupersingularPointsOn) :
    T.inclusion (T.projection n (markedPositivePoint T n hO α hα g (closedPoint K))) ≠ z.val := by
  change ((markedPositivePoint T n hO α hα g ≫ T.projection n) ≫ T.inclusion) (closedPoint K) ≠ z.val
  rw [markedPositivePoint_projection,componentSection_inclusion]
  exact T.ordinary_mark_avoids_supersingular W hW α z

theorem hasOrdinaryDiamond_of_square_neg (hp : 2 < p)
    (W : WeierstrassCurve K) [W.IsElliptic] (hW : W.IsOrdinary p)
    (α : Marks W M) (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point)
    (u : (ZMod (p^1))ˣ) (hu : u^2 = -1) (t : SL(2,ZMod M)) (a : S ⟶ T.positive 0)
    (ha : a ≫ T.jointMap T.stable 0 (u,t) = a)
    (hb : a ≫ T.projection 0 = componentSection T α hα)
    [IsDiscreteValuationRing ((T.positive 0).presheaf.stalk (a (closedPoint K)))] :
    T.HasOrdinaryDiamond := by
  have hn : (-1 : (ZMod (p^1))ˣ) ≠ 1 := by
    intro he
    have H := congrArg (fun v : (ZMod (p^1))ˣ => (v : ZMod (p^1))) he
    change (-1 : ZMod (p^1)) = 1 at H
    rcases ZMod.neg_one_eq_one_iff.mp H with h | h <;> simp_all
  refine ⟨u,t,a (closedPoint K),inferInstance,?_,?_,?_,?_⟩
  · intro he
    exact hn (by simpa [he] using hu.symm)
  · intro he
    exact hn (by simpa [he] using hu.symm)
  · intro z
    change ((a ≫ T.projection 0) ≫ T.inclusion) (closedPoint K) ≠ z.val
    rw [hb, componentSection_inclusion]
    exact T.ordinary_mark_avoids_supersingular W hW α z
  · exact T.joint_place_fixed_of_point_fixed 0 (u,t) _ (congrArg (fun f : S ⟶ T.positive 0 => f (closedPoint K)) ha)

#print axioms hasOrdinaryDiamond_of_square_neg
#print axioms exists_equation_mark_on_component
#print axioms ordinary_markedPositivePoint_avoids_supersingular
end
end IgusaMarkedTower.Mark
