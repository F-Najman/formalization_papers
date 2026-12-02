import DensityMordellLangQuotientRound4GeometricQuotient
import DensityMordellLangAbelianQuotient
import TauCeti.AlgebraicGeometry.Descent.Proper

/-!
# Proper abelian-subvariety quotients over algebraically closed fields
-/

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u v

section Categorical

variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D]
  {R J P : D} {p₁ p₂ : R ⟶ J} (q : J ⟶ P)

omit [CartesianMonoidalCategory D] in
set_option backward.isDefEq.respectTransparency false in
/-- A morphism classifying an internal relation on every test has that
relation for its actual kernel pair. -/
theorem isKernelPair_of_relationClassifier [IsEquivalenceRelation p₁ p₂]
    (h : ∀ {T : D} (a b : T ⟶ J), a ≫ q = b ≫ q ↔ Rel.ofPairHom p₁ p₂ T a b) :
    IsKernelPair q p₁ p₂ := by
  have hComm : p₁ ≫ q = p₂ ≫ q := (h p₁ p₂).mpr
    ⟨𝟙 R, Category.id_comp _, Category.id_comp _⟩
  refine IsPullback.of_isLimit' ⟨hComm⟩ ?_
  have hLift (s : PullbackCone q q) : ∃ w : s.pt ⟶ R, w ≫ p₁ = s.fst ∧ w ≫ p₂ = s.snd :=
    (h s.fst s.snd).mp s.condition
  choose l h₁ h₂ using hLift
  exact PullbackCone.IsLimit.mk _ l h₁ h₂ (fun s m hm₁ hm₂ ↦
    (inferInstance : IsEquivalenceRelation p₁ p₂).hom_ext
      (hm₁.trans (h₁ s).symm) (hm₂.trans (h₂ s).symm))

set_option backward.isDefEq.respectTransparency false in
/-- A kernel pair is also the inverse image of the target diagonal under
the square of the quotient projection. -/
theorem isPullback_kernelPair_product_diagonal (h : IsKernelPair q p₁ p₂) :
    IsPullback (lift p₁ p₂) (p₁ ≫ q) (q ⊗ₘ q) (lift (𝟙 P) (𝟙 P)) := by
  have hComm : lift p₁ p₂ ≫ (q ⊗ₘ q) = (p₁ ≫ q) ≫ lift (𝟙 P) (𝟙 P) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simpa only [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd, Category.comp_id] using h.w.symm
  refine IsPullback.of_isLimit' ⟨hComm⟩ ?_
  have h₁ (s : PullbackCone (q ⊗ₘ q) (lift (𝟙 P) (𝟙 P))) : (s.fst ≫ fst J J) ≫ q = s.snd := by
    simpa only [Category.assoc, tensorHom_fst, lift_fst, Category.comp_id] using
      congrArg (· ≫ fst P P) s.condition
  have h₂ (s : PullbackCone (q ⊗ₘ q) (lift (𝟙 P) (𝟙 P))) : (s.fst ≫ snd J J) ≫ q = s.snd := by
    simpa only [Category.assoc, tensorHom_snd, lift_snd, Category.comp_id] using
      congrArg (· ≫ snd P P) s.condition
  let l (s : PullbackCone (q ⊗ₘ q) (lift (𝟙 P) (𝟙 P))) :=
    h.lift (s.fst ≫ fst J J) (s.fst ≫ snd J J) ((h₁ s).trans (h₂ s).symm)
  have hl₁ (s) : l s ≫ p₁ = s.fst ≫ fst J J := h.lift_fst _ _ _
  have hl₂ (s) : l s ≫ p₂ = s.fst ≫ snd J J := h.lift_snd _ _ _
  refine PullbackCone.IsLimit.mk _ l ?_ ?_ ?_
  · intro s
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, lift_fst] using hl₁ s
    · simpa only [Category.assoc, lift_snd] using hl₂ s
  · intro s
    rw [← Category.assoc, hl₁, h₁]
  · intro s m hm _
    apply h.hom_ext
    · simpa only [Category.assoc, lift_fst, hl₁] using congrArg (· ≫ fst J J) hm
    · simpa only [Category.assoc, lift_snd, hl₂] using congrArg (· ≫ snd J J) hm

end Categorical

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)

set_option maxHeartbeats 8500000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- A represented fppf quotient of a proper abelian variety by a closed
abelian subvariety is proper over the ground field. -/
theorem isProper_of_fppf_abelianCosetClassifier {J C : AbelianVariety k} {P : Over B}
    (i : C.toOver ⟶ J.toOver) [IsMonHom i] [IsClosedImmersion i.left] (q : J.toOver ⟶ P)
    [Flat q.left] [Surjective q.left] [LocallyOfFinitePresentation q.left]
    (h : ∀ {T : Over B} (a b : T ⟶ J.toOver), a ≫ q = b ≫ q ↔ ∃ d : T ⟶ C.toOver, b = (d ≫ i) * a) :
    IsProper P.hom := by
  let J₀ := J.toOver
  let C₀ := C.toOver
  let p₁ := cosetSliceFst i (𝟙 J₀)
  let p₂ := cosetSliceSnd i (𝟙 J₀)
  have : Mono i := Over.mono_of_mono_left i
  have hR : IsEquivalenceRelation p₁ p₂ := isEquivalenceRelation_cosetSlice i (𝟙 J₀)
  have hK := isKernelPair_of_relationClassifier (p₁ := p₁) (p₂ := p₂) q
    (fun a b ↦ (h a b).trans (abelianCosetRelation_iff i a b).symm)
  have : IsNoetherian J.toScheme := ⟨⟩
  have : QuasiCompact q.left := inferInstance
  let FPQC : MorphismProperty Scheme.{u} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have hQ : FPQC q.left := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hA : Smooth (cosetSliceAction i (𝟙 J₀)).left := by
    rw [cosetSliceAction_eq_shear C₀ J₀ J₀ i (𝟙 J₀), Over.comp_left, Over.comp_left]
    have : IsIso (cosetActionShear i).hom.left := by
      change IsIso ((Over.forget B).map (cosetActionShear i).hom)
      infer_instance
    have : Smooth (snd C₀ J₀).left := inferInstanceAs (Smooth (pullback.snd C₀.hom J₀.hom))
    infer_instance
  have h₂ : Smooth p₂.left := MorphismProperty.of_isPullback (P := @Smooth)
    ((isPullback_cosetSliceSnd i (𝟙 J₀)).map (Over.forget B)) hA
  have hKLeft : IsPullback p₁.left p₂.left q.left q.left := hK.map (Over.forget B)
  have hSm : Smooth q.left := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hKLeft.flip hQ h₂
  have : LocallyOfFinitePresentation (q.left ≫ P.hom) := by rw [q.w]; infer_instance
  have : LocallyOfFinitePresentation P.hom := LocallyOfFinitePresentation.of_comp_surjective q.left P.hom
  have : UniversallyClosed (q.left ≫ P.hom) := by rw [q.w]; infer_instance
  have hUC : UniversallyClosed P.hom := UniversallyClosed.of_comp_surjective q.left P.hom
  let qSq := q ⊗ₘ q
  have hSq : FPQC qSq.left := ⟨⟨morphismProperty_tensorHom_left @Surjective q q inferInstance inferInstance,
    morphismProperty_tensorHom_left @Flat q q inferInstance inferInstance⟩,
    morphismProperty_tensorHom_left @QuasiCompact q q inferInstance inferInstance⟩
  have hL : lift p₁ p₂ = pullback.fst (TauCeti.GrpObj.difference (𝟙 J₀)) i := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [p₁, p₂]
  have hClosed : IsClosedImmersion (lift p₁ p₂).left := by
    rw [hL]
    exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (((IsPullback.of_hasPullback (TauCeti.GrpObj.difference (𝟙 J₀)) i).map (Over.forget B)).flip)
      (show IsClosedImmersion i.left from inferInstance)
  have hSep : IsSeparated P.hom := by
    constructor
    have hDiag := (isPullback_kernelPair_product_diagonal q hK).map (Over.forget B)
    exact MorphismProperty.of_isPullback_of_descendsAlong
      (P := @IsClosedImmersion) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hDiag hSq hClosed
  exact ⟨⟩

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary abelian-subvariety quotient theorem over an algebraically
closed field of characteristic zero, including the scheme-theoretic kernel. -/
theorem abelianSubvarietySchemeQuotients_of_isAlgClosed [CharZero k] [IsAlgClosed k] :
    AbelianSubvarietySchemeQuotients k := by
  intro J C i hi hClosed
  obtain ⟨P, r, hFlat, hSurj, hLFP⟩ := exists_fppf_abelianCosetQuotient_of_isAlgClosed i
  let p₁ := cosetSliceFst i (𝟙 J.toOver)
  let p₂ := cosetSliceSnd i (𝟙 J.toOver)
  let q := relationQuotientProjection p₁ p₂ r
  have : Mono i := Over.mono_of_mono_left i
  have hR := isEquivalenceRelation_cosetSlice i (𝟙 J.toOver)
  have h : ∀ {T : Over B} (a b : T ⟶ J.toOver),
      a ≫ q = b ≫ q ↔ ∃ d : T ⟶ C.toOver, b = (d ≫ i) * a :=
    fun a b ↦ (relationQuotientProjection_eq_iff p₁ p₂ r hR a b).trans (abelianCosetRelation_iff i a b)
  have : IsProper P.hom := isProper_of_fppf_abelianCosetClassifier i q h
  exact exists_abelianQuotient_of_fppf_coset_classifier i P q (fun a b ↦ ((h b a).symm.trans eq_comm).symm)

#print axioms isKernelPair_of_relationClassifier
#print axioms isPullback_kernelPair_product_diagonal
#print axioms isProper_of_fppf_abelianCosetClassifier
#print axioms abelianSubvarietySchemeQuotients_of_isAlgClosed

end
end GonalityDensity
