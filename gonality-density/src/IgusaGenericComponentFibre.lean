import IgusaGeometricFibreConjugacy
import IgusaAllTameDescent

/-! # The points above the generic single-vector marking distinguish connected components -/

open AlgebraicGeometry CategoryTheory IsLocalRing Opposite TauCeti TauCeti.AlgebraicGeometry
open IgusaTameAction IgusaTameComponents IgusaTameForgetOne IgusaPrincipalMass IgusaFullLevelUniversal
open ModuliProblem MonoidalCategory MonObj
namespace IgusaGenericComponent
noncomputable section
variable {K : Type} [Field K] {N : ℕ} [NeZero N] (hN : (N : K) ≠ 0) (h4 : 4 ≤ N)
private abbrev Y := NajmanSupersingular.YOneModel.geometricCurve N K
private abbrev X := fullLevelScheme K N
private abbrev f := forgetOne K N hN h4
private abbrev hl := (by decide : 3 ≤ 4).trans h4

/-- A component of the smooth full-level curve has just one point over the generic
point of the single-vector curve, because the finite fibre is discrete. -/
theorem eq_of_generic_component [IrreducibleSpace (Y (N := N) (K := K))]
    {x z : X (K := K) (N := N)} (hx : f hN h4 x = genericPoint Y)
    (hz : f hN h4 z = genericPoint Y)
    (hc : ConnectedComponents.mk x = ConnectedComponents.mk z) : x = z := by
  let C := component K N hN (hl h4) z
  let i := componentInclusion K N hN (hl h4) z
  let f' := f hN h4
  let g := i (genericPoint C)
  have to_x : g ⤳ x := (genericPoint_specializes (α := ↥C) (⟨x,ConnectedComponents.coe_eq_coe'.mp hc⟩ : C)).map i.continuous
  have to_z : g ⤳ z := (genericPoint_specializes (α := ↥C) (⟨z,mem_connectedComponent⟩ : C)).map i.continuous
  have to_y : f' g ⤳ genericPoint Y := hx ▸ to_x.map f'.continuous
  have hg : f' g = genericPoint Y := (to_y.antisymm (genericPoint_specializes _)).eq
  let S : Set X := f' ⁻¹' {genericPoint Y}
  have : IsFinite f' := (finiteEtale_forgetOne hN h4).1
  let : DiscreteTopology S := isDiscrete_iff_discreteTopology.mp (f'.isDiscrete_preimage_singleton _)
  have same {w : X} (hw : f' w = genericPoint Y) (h : g ⤳ w) : g = w := by
    have H : (⟨g,hg⟩ : S) ⤳ ⟨w,hw⟩ := (subtype_specializes_iff _ _).mpr h
    exact congrArg Subtype.val (specializes_iff_eq.mp H)
  exact (same hx to_x).symm.trans (same hz to_z)

section MatrixAction
universe u
variable {K : Type u} [Field K] (hN : (N : K) ≠ 0)

/-- Rescaling the second basis vector leaves the single-vector marking unchanged. -/
theorem firstMark_secondDiagonal {E : EllObj (Spec (.of K))}
    (α : (gamma (Spec (.of K)) N).obj (op E)) (d : (ZMod N)ˣ) :
    firstMark hN (changeMark (secondDiagonal N d) α) = firstMark hN α := by
  apply (naiveLevelEquiv E).injective
  apply Subtype.ext
  apply DFunLike.ext
  intro z
  rw [firstMark_apply, firstMark_apply, changeMark, gammaEquiv_gammaAction_hom_app]
  change (gammaEquiv E α).val (zmodProdMulAutEquiv N (secondDiagonal N d) (.ofAdd (z.toAdd,0))) = _
  congr 1
  rw [zmodProdMulAutEquiv_apply]
  change Multiplicative.ofAdd
    (diagGL ![(1 : (ZMod N)ˣ), d] 0 0 * z.toAdd + diagGL ![(1 : (ZMod N)ˣ), d] 0 1 * 0,
     diagGL ![(1 : (ZMod N)ˣ), d] 1 0 * z.toAdd + diagGL ![(1 : (ZMod N)ˣ), d] 1 1 * 0) = _
  simp [diagGL_apply, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]

end MatrixAction

theorem forget_diagonal {E : EllObj (Spec (.of K))}
    (α : (gamma (Spec (.of K)) N).obj (op E)) (d : (ZMod N)ˣ) :
    classifyFullLevel (changeMark (secondDiagonal N d) α) ≫ f hN h4 =
      classifyFullLevel α ≫ f hN h4 := by
  rw [classifyFullLevel_forgetOne, classifyFullLevel_forgetOne]
  unfold classifyFirstMark
  rw [firstMark_secondDiagonal]

end
end IgusaGenericComponent
