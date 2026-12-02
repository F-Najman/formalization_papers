import IgusaGenericOrientationFibre
import IgusaTameConnectedLift

/-! # A marked Weierstrass equation over the residue field of the first-marked curve -/

open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry ModuliProblem
open NajmanSupersingular.YOneModel IgusaPrincipalMass IgusaFullLevelUniversal
open IgusaTameForgetOne IgusaTameConnected IgusaTameCuspInertia IgusaGenericOrientation

namespace IgusaTameComponents
noncomputable section

universe u

variable {K : Type u} [Field K] {N : ℕ} [NeZero N]
  (hN : (N : K) ≠ 0) (h4 : 4 ≤ N)

private abbrev Y := geometricCurve N K
private abbrev YN := fullLevelScheme K N
abbrev firstMarkResidue (y : Y (K := K) (N := N)) := (Y (K := K) (N := N)).residueField y
private abbrev L (y : Y (K := K) (N := N)) := AlgebraicClosure (firstMarkResidue y)

abbrev firstMarkResidueBase (y : Y (K := K) (N := N)) :
    Spec (.of (firstMarkResidue y)) ⟶ Spec (.of K) :=
  (Y (K := K) (N := N)).fromSpecResidueField y ≫ structureMap N K

/-- On every connected component there is a geometric lift of the given point of
`Y₁(N)` with a Weierstrass equation and its first marking defined over the residue field.
The second generator may require the algebraic closure of the residue field. -/
theorem exists_weierstrassMark_on_component [ConnectedSpace (Y (K := K) (N := N))]
    (y : Y (K := K) (N := N)) (x : YN (K := K) (N := N)) :
    ∃ (W : WeierstrassCurve (firstMarkResidue y)) (_ : W.IsElliptic)
      (β : (gammaOneNaive (Spec (.of K)) N).obj (op (fieldModel W (firstMarkResidueBase y))))
      (α : affineMarkingType (L := L y) (N := N) W (firstMarkResidueBase y)),
      classifyFullLevel α ≫ forgetOne K N hN h4 =
        extBase (F := firstMarkResidue y) (L := L y) ≫ (Y (K := K) (N := N)).fromSpecResidueField y ∧
      firstMark hN α = (gammaOneNaive (Spec (.of K)) N).map
        (modelProjection (L := L y) (firstMarkResidueBase y)).op β ∧
      classifyFullLevel α (closedPoint (L y)) ∈ connectedComponent x := by
  let c : Spec (.of (firstMarkResidue y)) ⟶ Y := (Y (K := K) (N := N)).fromSpecResidueField y
  let b := firstMarkResidueBase y
  let t : Spec (.of (L y)) ⟶ Y := extBase (F := firstMarkResidue y) (L := L y) ≫ c
  let m : YN ⟶ Spec (.of K) := (fullLevelSchemeOver K N hN ((by decide : 3 ≤ 4).trans h4)).hom
  have : SmoothOfRelativeDimension 1 m :=
    fullLevelScheme_smooth K N hN ((by decide : 3 ≤ 4).trans h4)
  have : Smooth m := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian (YN (K := K) (N := N)) := LocallyOfFiniteType.isLocallyNoetherian m
  have : LocallyConnectedSpace (YN (K := K) (N := N)) := locallyConnectedSpace_of_isLocallyNoetherian _
  let f := forgetOne K N hN h4
  have : IsFinite f := (finiteEtale_forgetOne hN h4).1
  have : Etale f := (finiteEtale_forgetOne hN h4).2
  obtain ⟨a, ha, hx⟩ := exists_geomPoint_lift_on_component f x t
  obtain ⟨W, hW, s, hs⟩ := exists_model_at_firstMark (F := firstMarkResidue y) c
  let : W.IsElliptic := hW
  let q := modelProjection (F := firstMarkResidue y) (L := L y) (W := W) b
  let S := gammaOneNaiveRepresentableBy (B := Spec (.of K)) h4
  have hbase : (q ≫ s).base = t := by
    change extBase (F := firstMarkResidue y) (L := L y) ≫ s.base = t
    exact congrArg (extBase (F := firstMarkResidue y) (L := L y) ≫ ·) hs
  obtain ⟨α, hα, hfirst⟩ :=
    exists_mark_of_forgetOne_fibre_family hN h4 (q ≫ s) a (ha.trans hbase.symm)
  refine ⟨W, hW, S.homEquiv s, α, ?_, ?_, ?_⟩
  · exact (congrArg (· ≫ f) hα).trans ha
  · exact hfirst.trans (S.homEquiv_comp q s)
  · exact (congrArg (fun g : Spec (.of (L y)) ⟶ YN => g (closedPoint (L y))) hα).symm ▸
      hx ⟨closedPoint _, rfl⟩

#print axioms exists_weierstrassMark_on_component

end
end IgusaTameComponents
