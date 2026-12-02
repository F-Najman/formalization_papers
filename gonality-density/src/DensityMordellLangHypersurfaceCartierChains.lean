import DensityMordellLangProjectiveCartierChains
import DensityMordellLangClosedComponentDegree

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace GonalityDensity
universe u
noncomputable section

variable {k : Type u} [Field k] [Infinite k] {N : ℕ}
local notation "S" => Spec (CommRingCat.of k)
local notation "P" => Proj (homogeneousSubmodule k (Fin (N + 1) → k))

set_option backward.isDefEq.respectTransparency false in
/-- Each projective component chosen in a degree-b Cartier step admits a fresh
chain of linear sections whose terminal length is at most b times the old
factor budget. -/
theorem projective_cartierCutChain_of_hypersurface_component
    (X : Over S) [Nonempty X.left]
    (e : X.left ⟶ P) [IsClosedImmersion e]
    (he : e ≫ projToSpec k (Fin (N + 1) → k) = X.hom)
    (d b cap : ℕ) (hDim : topologicalKrullDim X.left ≤ ((d + 1 : ℕ) : WithBot ℕ∞))
    (I : X.left.IdealSheafData) (hI : I.IsEffectiveCartier) (J : I.subscheme.IdealSheafData)
    (hClass : LineBundleClass.mk hI.toInvertibleSheaf =
      ((LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))) ^ b)⁻¹)
    (hCap : CartierCutChainDegreeBound (d + 1) X
      (LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))) cap) :
    let Y := Over.mk (J.subschemeι ≫ I.subschemeι ≫ X.hom)
    let L := LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))
    CartierCutChainDegreeBound d Y
      (LineBundleClass.pullback J.subschemeι (LineBundleClass.pullback I.subschemeι L))
      (b * cap) := by
  let : X.left.Over S := ⟨X.hom⟩
  have : e.IsOver S := by
    constructor
    rw [over_eq_projToSpec]
    exact he
  have : IsProper X.hom := he ▸ inferInstanceAs (IsProper (e ≫ projToSpec k _))
  have : IsNoetherian X.left := isNoetherian_of_finiteType X.hom
  have hNt : ((d + 1 : ℕ) : WithBot ℕ∞) ≠ ⊤ :=
    fun h => ENat.natCast_ne_top _ (WithBot.coe_inj.mp h)
  have hlt := topologicalKrullDim_cartier_lt I hI (ne_top_of_le_ne_top hNt hDim)
  have hDimI : topologicalKrullDim I.subscheme ≤ (d : WithBot ℕ∞) := by
    apply ENat.WithBot.lt_add_one_iff (m := d).mp
    simpa using hlt.trans_le hDim
  have hDimJ : topologicalKrullDim J.subscheme ≤ (d : WithBot ℕ∞) := by
    rw [← topologicalKrullDim_range_of_isPreimmersion J.subschemeι]
    exact (topologicalKrullDim_subspace_le _ _).trans hDimI
  let L := LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))
  let Y := Over.mk (J.subschemeι ≫ I.subschemeι ≫ X.hom)
  have hG : globallyGeneratedClass L :=
    globallyGeneratedClass_pullback e ⟨_, projectiveTwistingLine_globallyGenerated k N 1, rfl⟩
  have hd := topEulerDegree_component_of_hypersurface_le e d b hDim I hI hDimI J hClass
  have hTop := mixedEulerDifference_le_of_cartierCutChain N (d + 1) cap X e he L hCap 1
  apply projective_cartierCutChain_of_topEuler_bound N d (b * cap) Y
    (J.subschemeι ≫ I.subschemeι ≫ e)
    (by simp only [Category.assoc, he]; rfl)
    (LineBundleClass.pullback J.subschemeι (LineBundleClass.pullback I.subschemeι L))
    (globallyGeneratedClass_pullback _ (globallyGeneratedClass_pullback _ hG)) hDimJ 1
  rw [Nat.cast_mul]
  exact hd.trans (mul_le_mul_of_nonneg_left hTop (by positivity))

end
end GonalityDensity

#print axioms GonalityDensity.projective_cartierCutChain_of_hypersurface_component
