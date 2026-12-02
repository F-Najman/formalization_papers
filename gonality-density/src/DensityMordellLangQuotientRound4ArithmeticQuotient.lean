import DensityMordellLangQuotientRound4ArithmeticProjection

/-!
# Arithmetic abelian quotients from a finite-stage model
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k L : Type u} [Field k] [PerfectField k]
  [Field L] [Algebra k L] [Module.Finite k L]

local notation "B" => Spec (CommRingCat.of k)
local notation "B'" => Spec (CommRingCat.of L)
local notation "g" => Spec.algebraMap k L

set_option maxHeartbeats 5500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The representing scheme of an fppf coset classifier is the underlying
scheme of an abelian scheme over the field. -/
theorem exists_abelianScheme_structure_of_fppf_abelianCosetClassifier
    {J C : AbelianVariety k} (i : C.toOver ⟶ J.toOver) [IsMonHom i] [IsClosedImmersion i.left]
    {P : Over B} (q : J.toOver ⟶ P)
    [Flat q.left] [Surjective q.left] [LocallyOfFinitePresentation q.left]
    (h : ∀ {T : Over B} (a b : T ⟶ J.toOver),
      a ≫ q = b ≫ q ↔ ∃ d : T ⟶ C.toOver, b = (d ≫ i) * a) :
    ∃ A : AbelianScheme B, A.toOver = P := by
  have hProper := isProper_of_fppf_abelianCosetClassifier i q h
  let U := 𝟙_ (Over B)
  let idU : U ⟶ U := 𝟙 U
  have : Flat idU.left := by change Flat (𝟙 B); infer_instance
  have : Surjective idU.left := by change Surjective (𝟙 B); infer_instance
  have : LocallyOfFinitePresentation idU.left := by
    change LocallyOfFinitePresentation (𝟙 B)
    infer_instance
  let q₂ := q ⊗ₘ q
  have : Flat q₂.left := morphismProperty_tensorHom_left @Flat q q inferInstance inferInstance
  have : Surjective q₂.left := morphismProperty_tensorHom_left @Surjective q q inferInstance inferInstance
  have : LocallyOfFinitePresentation q₂.left :=
    morphismProperty_tensorHom_left @LocallyOfFinitePresentation q q inferInstance inferInstance
  have : EffectiveEpi q₂ := effectiveEpi_tensor_of_fppf q q
  have : EffectiveEpi (q₂ ⊗ₘ q) := effectiveEpi_tensor_of_fppf q₂ q
  have : EffectiveEpi (𝟙 U ⊗ₘ q) := effectiveEpi_tensor_of_fppf idU q
  have : EffectiveEpi (q ⊗ₘ 𝟙 U) := effectiveEpi_tensor_of_fppf q idU
  obtain ⟨G, _⟩ := exists_grpObj_of_coset_classifier i q (fun a b ↦ ((h b a).symm.trans eq_comm).symm)
  have hSmoothComp : Smooth (q.left ≫ P.hom) := by rw [q.w]; infer_instance
  have hSmooth : Smooth P.hom := Smooth.of_comp_surjective q.left P.hom
  have hGeomIrrComp : GeometricallyIrreducible (q.left ≫ P.hom) := by rw [q.w]; infer_instance
  have hGeomIrr : GeometricallyIrreducible P.hom :=
    GeometricallyIrreducible.of_comp_of_surjective q.left P.hom
  exact ⟨⟨P, G, hProper, hSmooth, inferInstance⟩, rfl⟩

set_option maxHeartbeats 9500000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- A finite-stage abelian scheme representing the base-changed quotient
with a flat projection locally of finite presentation supplies the abelian
quotient over the original field with its scheme-theoretic identity fibre. -/
theorem exists_abelianSubvarietySchemeQuotient_of_finiteExtension
    {J C : AbelianVariety k} (i : C.toOver ⟶ J.toOver) [IsMonHom i]
    [IsClosedImmersion i.left]
    (A : AbelianScheme B')
    (r' : (relationQuotientPresheaf
      ((Over.pullback g).map (cosetSliceFst i (𝟙 J.toOver)))
      ((Over.pullback g).map (cosetSliceSnd i (𝟙 J.toOver)))).RepresentableBy A.toOver)
    (hf : Flat (relationQuotientProjection _ _ r').left)
    (hp : LocallyOfFinitePresentation (relationQuotientProjection _ _ r').left) :
    ∃ (D : AbelianVariety k) (q : J.toOver ⟶ D.toOver) (_ : IsMonHom q),
      Surjective q.left ∧ IsPullback i (toUnit C.toOver) q η[D.toOver] := by
  let p₁ := cosetSliceFst i (𝟙 J.toOver)
  let p₂ := cosetSliceSnd i (𝟙 J.toOver)
  let b := Spec.algebraMap k L
  have : IsFinite b := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite k L))
  have : Surjective b := inferInstanceAs (Surjective (Spec.algebraMap k L))
  have : Flat b := inferInstanceAs (Flat (Spec.algebraMap k L))
  have : QuasiCompact b := inferInstance
  letI := isRepresentable_relationQuotient_of_finiteExtension_abelianScheme p₁ p₂ A r'
  let r := (relationQuotientPresheaf p₁ p₂).representableBy
  let q := relationQuotientProjection p₁ p₂ r
  have hFlat : Flat q.left := relationQuotientProjection_mem_of_baseChange b p₁ p₂ r r' @Flat hf
  have hLFP : LocallyOfFinitePresentation q.left :=
    relationQuotientProjection_mem_of_baseChange b p₁ p₂ r r' @LocallyOfFinitePresentation hp
  have hSurj : Surjective q.left := surjective_relationQuotientProjection p₁ p₂ r
  have : Mono i := Over.mono_of_mono_left i
  have hR := isEquivalenceRelation_cosetSlice i (𝟙 J.toOver)
  have he : ∀ {T : Over B} (a b : T ⟶ J.toOver),
      a ≫ q = b ≫ q ↔ ∃ d : T ⟶ C.toOver, b = (d ≫ i) * a :=
    fun a b ↦ (relationQuotientProjection_eq_iff p₁ p₂ r hR a b).trans (abelianCosetRelation_iff i a b)
  have : IsProper _ := isProper_of_fppf_abelianCosetClassifier i q he
  exact exists_abelianQuotient_of_fppf_coset_classifier i _ q (fun a b ↦
    ((he b a).symm.trans eq_comm).symm)

#print axioms exists_abelianSubvarietySchemeQuotient_of_finiteExtension
#print axioms exists_abelianScheme_structure_of_fppf_abelianCosetClassifier

end
end GonalityDensity
