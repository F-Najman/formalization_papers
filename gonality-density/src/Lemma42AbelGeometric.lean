import DensityAbelActualFibres
import Theorem12ConstantField

/-! # The Abel immersion below geometric gonality over an arbitrary field -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity GonalitySpecialization

namespace Lemma42

noncomputable section

universe u

variable {k : Type u} [Field k] {C : Scheme.{u}} (p : C ⟶ Spec (.of k))
  [IsProper p] [SmoothOfRelativeDimension 1 p] [GeometricallyIntegral p]

/-- The gonality of the curve over an algebraic closure of its coefficient field. -/
abbrev geometricGonality : ℕ :=
  fieldMorphismGonality (pullback.fst (Spec.algebraMap k (AlgebraicClosure k)) p)

set_option backward.isDefEq.respectTransparency false in
/-- Base change to any algebraically closed extension computes this same geometric gonality. -/
theorem fieldMorphismGonality_eq_geometricGonality {K : Type u} [Field K] [IsAlgClosed K]
    (g : Spec (.of K) ⟶ Spec (.of k)) :
    fieldMorphismGonality (pullback.fst g p) = geometricGonality p := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  let : Algebra k K := φ.hom.toAlgebra
  let e : AlgebraicClosure k →ₐ[k] K := IsAlgClosed.lift
  let s := Spec.algebraMap k (AlgebraicClosure k)
  let t := Spec.map (CommRingCat.ofHom e.toRingHom)
  have he : t ≫ s = Spec.map φ := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext x
    exact e.commutes x
  let Y := pullback s p
  let q := pullback.fst s p
  let : Y.Over (Spec (.of (AlgebraicClosure k))) := ⟨q⟩
  have : IsProper (Y ↘ Spec (.of (AlgebraicClosure k))) := inferInstanceAs (IsProper q)
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of (AlgebraicClosure k))) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 q)
  have : GeometricallyIntegral (Y ↘ Spec (.of (AlgebraicClosure k))) :=
    inferInstanceAs (GeometricallyIntegral q)
  rw [← he, ← fieldMorphismGonality_eq_of_isoOver (pullbackRightPullbackFstIso s p t)
    (pullbackRightPullbackFstIso_hom_fst s p t)]
  exact Theorem12.gonality_constant_extension_of_smoothProper (C := Y) t

set_option backward.isDefEq.respectTransparency false in
/-- The effective degree-`d` Abel map is a closed immersion when `d` is below the
curve's gonality over the algebraic closure of the coefficient field. -/
theorem isClosedImmersion_abel_of_lt_geometricGonality [HasPicardScheme p]
    [IsSeparated (picardScheme p).hom] {d : ℕ} {H : Over (Spec (.of k))} [IsProper H.hom]
    (e : (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.RepresentableBy H)
    (hd : d < geometricGonality p) :
    IsClosedImmersion (effectiveDivisorAbelMorphism p e).left := by
  apply isClosedImmersion_effectiveDivisorAbelMorphism_of_degree_lt_gonality
  intro y
  let g := residueFieldExtension y ≫ (picardScheme p).left.fromSpecResidueField y ≫
    (picardScheme p).hom
  have h := fieldMorphismGonality_eq_geometricGonality p g
  have hs : fieldMorphismGonality (pullback.snd p g) =
      fieldMorphismGonality (pullback.fst g p) :=
    (fieldMorphismGonality_eq_of_isoOver (pullbackSymmetry g p)
      (pullbackSymmetry_hom_comp_snd g p)).symm
  change d < fieldMorphismGonality (pullback.snd p g)
  rwa [hs, h]

#print axioms fieldMorphismGonality_eq_geometricGonality
#print axioms isClosedImmersion_abel_of_lt_geometricGonality

end
end Lemma42
