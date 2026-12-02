import IgusaChartActionTransition
import IgusaFormalDisplacementScheme

/-! # Faithfulness from a geometric point of the generator scheme -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory MonObj IgusaOrdinaryScheme IgusaPrimitiveChart IgusaPrimitiveDivisor
open IgusaOrdinaryCongruence

namespace IgusaChartAction

noncomputable section

universe u

variable {S : Scheme.{u}} (E : EllipticCurveGeom S)
  (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

private theorem frobeniusTail_injective (n : ℕ) :
    Function.Injective (IgusaFormalDisplacement.frobeniusTail E p hS n).hom.hom.hom.left := by
  induction n with
  | zero =>
    change Function.Injective (𝟙 ((twist E p hS 1).carrier))
    exact Scheme.Hom.injective _
  | succ n ih =>
    let T := twist E p hS (n + 1)
    let F := (T.relativeFrobenius p hS).hom.hom.hom.left
    have hF : Function.Injective F := by
      change Function.Injective (T.relativeFrobenius p hS).hom.hom.hom.left
      rw [T.relativeFrobenius_left]
      exact Scheme.Hom.injective _
    change Function.Injective (fun x ↦ F ((IgusaFormalDisplacement.frobeniusTail E p hS n).hom.hom.hom.left x))
    exact hF.comp ih

/-- A point of a kernel that belongs to the generator open has full order. Only
the indicated geometric point is used, so this also applies to a base containing
supersingular fibres. -/
theorem orderOf_generatorPoint (n : ℕ) {k : Type u} [Field k]
    (a : Spec (.of k) ⟶ S)
    (x : Over.mk a ⟶ Over.mk (generatorStructureMap E p hS n)) :
    orderOf (x ≫ generatorIncl E p hS n) = p ^ (n + 1) := by
  let z := x ≫ generatorIncl E p hS n
  let i := (kernel.ι (iterate E p hS (n + 1)).hom).hom.hom
  let point := IsLocalRing.closedPoint k
  let T := twist E p hS 1
  let U := twist E p hS (n + 1)
  let F : Over.mk T.structureMap ⟶ Over.mk U.structureMap :=
    (IgusaFormalDisplacement.frobeniusTail E p hS n).hom.hom.hom
  let q : Over.mk a ⟶ Over.mk U.structureMap := z ≫ i
  let y : Over.mk a ⟶ Over.mk T.structureMap := q ≫ (tail E p hS n).hom.hom.hom
  have hd := orderOf_dvd_iff_pow_eq_one.mpr (kernel_point_pow_eq_one E p hS (n + 1) z)
  obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
  change orderOf z = p ^ (n + 1)
  by_contra hn
  have hjn : j ≤ n := by
    have hne : j ≠ n + 1 := fun h ↦ hn (hj'.trans (congrArg (p ^ ·) h))
    omega
  have hz : z ^ (p ^ n) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (hj' ▸ pow_dvd_pow p hjn)
  have hq : q ^ (p ^ n) = 1 := by
    dsimp only [q]
    rw [← MonObj.pow_comp, hz, MonObj.one_comp]
  have hF : y ≫ F = 1 ≫ F := by
    rw [MonObj.one_comp]
    exact (IgusaFormalDisplacement.point_comp_tail_comp_frobeniusTail E p hS n q).trans hq
  have hypt : y.left point = (1 : Over.mk a ⟶ Over.mk T.structureMap).left point :=
    frobeniusTail_injective E p hS n <| congrArg (fun t ↦ t.left point) hF
  have hy : y = 1 := by
    apply Over.OverMorphism.ext
    have hyw : y.left ≫ T.structureMap = a := Over.w y
    rw [EllipticCurveGeom.hom_one_left]
    change y.left = a ≫ T.zero
    have hpt : y.left point = T.zero (T.structureMap (y.left point)) := by
      refine hypt.trans ?_
      rw [EllipticCurveGeom.hom_one_left]
      exact (congrArg (fun b : Spec (.of k) ⟶ S ↦ (b ≫ T.zero) point) hyw.symm).trans
        (by rfl)
    exact ((eq_comp_comp_iff_of_section T.zero_comp y.left point).mpr hpt).trans
      (congrArg (· ≫ T.zero) hyw)
  obtain ⟨w, hw⟩ :=
    (GroupScheme.exists_comp_kernel_ι_hom_iff (f := (tail E p hS n).hom) q).mpr hy
  have hz' : w ≫ (smallerInclusion E p hS n).hom.hom = z := by
    apply GroupScheme.kernel_hom_ext (f := (iterate E p hS (n + 1)).hom)
    have hi : (smallerInclusion E p hS n).hom.hom ≫ i =
        (kernel.ι (tail E p hS n).hom).hom.hom := by
      have h : smallerInclusion E p hS n ≫ kernel.ι (iterate E p hS (n + 1)).hom =
          kernel.ι (tail E p hS n).hom := by simp [smallerInclusion]
      exact congrArg (fun t ↦ t.hom.hom) h
    change (w ≫ (smallerInclusion E p hS n).hom.hom) ≫ i = q
    rw [Category.assoc, hi]
    exact hw
  have hp := congrArg (fun t ↦ t.left point) hz'
  exact (x.left point).property ⟨w.left point, hp⟩

private theorem existsFullOrder_of_nonempty (n : ℕ) [Nonempty (generators E p hS n)] :
    ∃ (Z : Over S) (x : Z ⟶ residualOver E p hS n),
      orderOf (x ≫ residualIncl E p hS n) = p ^ (n + 1) := by
  let z : generators E p hS n := Classical.choice inferInstance
  let s := (generators E p hS n).fromSpecAlgebraicClosure z
  let a := s ≫ generatorStructureMap E p hS n
  let x : Over.mk a ⟶ Over.mk (generatorStructureMap E p hS n) := Over.homMk s rfl
  refine ⟨Over.mk a, x ≫ generatorToResidual E p hS n, ?_⟩
  rw [Category.assoc, generatorToResidual_comp]
  exact orderOf_generatorPoint E p hS n a x

/-- A nonempty generator open suffices for faithfulness on the primitive divisor. -/
theorem residualUnits_injective_of_nonempty (n : ℕ)
    [IsSchemeTheoreticallyDominant (fromGeneratorOpen E p hS n)] [Nonempty (generators E p hS n)] :
    Function.Injective (residualUnits E p hS n) := by
  obtain ⟨Z, x, hx⟩ := existsFullOrder_of_nonempty E p hS n
  exact residualUnits_injective E p hS n x hx

/-- A nonempty upper generator open suffices for faithfulness over the lower level. -/
theorem residualTransitionUnits_injective_of_nonempty (n : ℕ)
    [IsSchemeTheoreticallyDominant (fromGeneratorOpen E p hS (n + 1))]
    [Nonempty (generators E p hS (n + 1))] :
    Function.Injective (residualTransitionUnits E p hS n) := by
  obtain ⟨Z, x, hx⟩ := existsFullOrder_of_nonempty E p hS (n + 1)
  exact residualTransitionUnits_injective E p hS n x hx

end
end IgusaChartAction
