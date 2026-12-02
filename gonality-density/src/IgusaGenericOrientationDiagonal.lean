import IgusaGenericOrientation
import IgusaGenericOrientationFibre
import IgusaGenericComponentFibre
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Distinct geometric orientations above the same generic first marking -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry ModuliProblem
open WeierstrassCurve IgusaPrincipalMass IgusaTameAction IgusaTameComponents
open IgusaTameCuspInertia IgusaTameForgetOne
open scoped MatrixGroups

namespace IgusaGenericOrientation
noncomputable section

universe u

variable {K F L : Type u} [Field K] [IsAlgClosed K] [Field F] [Field L] [IsSepClosed L]
    [Algebra F L] {N : ℕ} [NeZero N] (hN : (N : K) ≠ 0) (h4 : 4 ≤ N)
variable (W : WeierstrassCurve F) [W.IsElliptic] (b : Spec (.of F) ⟶ Spec (.of K))

private abbrev P := gamma (Spec (.of K)) N
private abbrev Q := gammaOneNaive (Spec (.of K)) N

include h4 in
/-- Conjugate classifying points obtained by scaling the second generator of a single
basis have the same scaling. The first marking is defined on the model over `F`. -/
theorem secondDiagonal_eq_of_classifying_conjugacy
    (σ : L ≃ₐ[F] L) (α : affineMarkingType (L := L) (N := N) W b)
    (β : (Q (K := K) (N := N)).obj (op (fieldModel W b)))
    (hfirst : firstMark hN α = (Q (K := K) (N := N)).map (modelProjection b).op β)
    (d e : (ZMod N)ˣ)
    (h : autBase σ.toAlgHom ≫ classifyFullLevel (changeMark (secondDiagonal N d) α) =
      classifyFullLevel (changeMark (secondDiagonal N e) α)) : d = e := by
  let E := extensionModel (L := L) W b
  let k := extensionAut W b σ.toAlgHom
  let a := changeMark (secondDiagonal N d) α
  let a' := changeMark (secondDiagonal N e) α
  let aσ := (P (K := K) (N := N)).map k.op a
  have ha : classifyFullLevel aσ = classifyFullLevel a' := by
    change classifyFullLevel ((P (K := K) (N := N)).map k.op a) = _
    rw [classifyFullLevel_map]
    exact h
  have hσ : firstMark hN aσ = firstMark hN a' := by
    dsimp only [aσ, a, a']
    rw [firstMark_map, IgusaGenericComponent.firstMark_secondDiagonal,
      IgusaGenericComponent.firstMark_secondDiagonal,
      hfirst, ← Functor.map_comp_apply, ← op_comp, extensionAut_comp_modelProjection]
  have heq : aσ = a' := mark_eq_of_classify_of_firstMark_eq hN h4 ha hσ
  let g := secondDiagonal N d⁻¹ * secondDiagonal N e
  have hg : aσ = changeMark g a := by
    dsimp only [a, g]
    rw [← changeMark_mul, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    exact heq
  let ι := (Spec.preimage b).hom
  have hF : (N : F) ≠ 0 := by simpa only [map_natCast] using (_root_.map_ne_zero ι).mpr hN
  have hL : (N : L) ≠ 0 := by
    simpa only [map_natCast] using (_root_.map_ne_zero (algebraMap F L)).mpr hF
  have : NeZero (N : K) := ⟨hN⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  have hd := det_eq_one_of_conjugate_changeMark W b hL σ (hζ.map_of_injective ι.injective) g a hg
  change Matrix.GeneralLinearGroup.det (secondDiagonal N d⁻¹ * secondDiagonal N e) = 1 at hd
  rw [map_mul, det_secondDiagonal, det_secondDiagonal] at hd
  exact inv_mul_eq_one.mp hd

#print axioms secondDiagonal_eq_of_classifying_conjugacy

end
end IgusaGenericOrientation
