import DensityMordellLangAbelianPolarization
import DensityCubeProjectiveEmbedding
import DensityMordellLangProjectiveHilbert
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.TensorProduct

/-!
# A globally generated symmetric cubical polarization

Tensor the pulled-back ample hyperplane line with its pullback by
inversion. The involution swaps the tensor factors. The actual
theorem of the cube supplies cubicality from projectivity.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] (A : AbelianVariety k)
local notation "S" => Spec (CommRingCat.of k)
local notation "G" => A.toOver
set_option quotPrecheck false
local notation "iInv" => (ι[G]).left
local instance : A.toScheme.Over S := ⟨(G).hom⟩

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- Every projective abelian variety admits an actual ample, globally
generated, symmetric line bundle with the cubical identity. -/
theorem exists_ample_symmetric_cubical_line [A.toScheme.IsProjectiveOver k] :
    ∃ L : InvertibleSheaf A.toScheme, (LineBundleClass.mk L).IsAmple ∧ L.IsGloballyGenerated ∧
      LineBundleClass.pullback iInv (LineBundleClass.mk L) = LineBundleClass.mk L ∧
      CubicalLineBundleClass A (LineBundleClass.mk L) := by
  obtain ⟨N, j, hj, hjO⟩ := Scheme.IsProjectiveOver.exists_isClosedImmersion_pi (R := k) (X := A.toScheme)
  let M := (InvertibleSheaf.pullback j).obj (projectiveTwistingLine k (N + 1) 1)
  have hM : M.IsGloballyGenerated := (projectiveTwistingLine_globallyGenerated k (N + 1) 1).pullback j
  have hMA : (LineBundleClass.mk M).IsAmple := by
    rw [← LineBundleClass.pullback_mk]
    have h : (LineBundleClass.mk (projectiveTwistingLine k (N + 1) 1)).IsAmple :=
      TauCeti.SymmetricAlgebra.isAmple_twistingSheaf k (Fin (N + 2) → k) Nat.one_pos
    exact h.pullback j
  let M' := (InvertibleSheaf.pullback iInv).obj M
  have hM' : M'.IsGloballyGenerated := hM.pullback iInv
  let L := M.tensorProduct M'
  have hLC : LineBundleClass.mk L = LineBundleClass.mk M * LineBundleClass.pullback iInv (LineBundleClass.mk M) := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mk]
  have hSym : LineBundleClass.pullback iInv (LineBundleClass.mk L) = LineBundleClass.mk L := by
    have hId : iInv ≫ iInv = 𝟙 A.toScheme :=
      congrArg (fun m : G ⟶ G => m.left) (GrpObj.inv_comp_inv G)
    rw [hLC, LineBundleClass.pullback_mul, LineBundleClass.pullback_comp, hId,
      LineBundleClass.pullback_id, mul_comm]
  obtain ⟨m, i, hi, hiO⟩ :=
    exists_polynomialClosedEmbedding_of_isProjectiveOver (R := k) (X := A.toScheme)
  refine ⟨L, ?_, hM.tensorProduct hM', hSym, cubicalLineBundleClass_of_projectiveEmbedding A i hiO _⟩
  rw [LineBundleClass.mk_tensorProduct]
  exact hMA.mul_mk_of_isGloballyGenerated hM'

end
end GonalityDensity

#print axioms GonalityDensity.exists_ample_symmetric_cubical_line
