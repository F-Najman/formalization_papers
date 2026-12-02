import DensityDivisorRepresentability
import DensityAbelSpecialization
import TauCeti.AlgebraicGeometry.Descent.Proper

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry CartesianMonoidalCategory

namespace GonalityDensity

noncomputable section

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  (s : S ⟶ X) (hs : s ≫ f = 𝟙 S) {d : ℕ} {H : Over S}

private abbrev DD (n : ℕ) := (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor

variable (e : (DD f (d + 1)).RepresentableBy H)

private abbrev sectionIncidenceIdeal :=
  e.effectiveCartierUniversalIdeal.comap (baseChangeSection f s hs H)

private abbrev sectionIncidenceOver : Over S :=
  Over.mk ((sectionIncidenceIdeal f s hs e).subschemeι ≫ H.hom)

private abbrev incidenceProjection : sectionIncidenceOver f s hs e ⟶ H :=
  Over.homMk (sectionIncidenceIdeal f s hs e).subschemeι rfl

private theorem incidence_le_ker_iff {T : Over S} (a : T ⟶ H) :
    sectionIncidenceIdeal f s hs e ≤ a.left.ker ↔
      (e.homEquiv a).val.val ≤ (relativeEffectiveCartierDegreeOneSection f s hs (op T)).val.val := by
  rw [sectionIncidenceIdeal, ← Scheme.IdealSheafData.le_map_iff_comap_le,
    Scheme.IdealSheafData.map_ker, ← baseChangeSection_comp_pullback_map f s hs a,
    ← Scheme.IdealSheafData.map_ker, Scheme.IdealSheafData.le_map_iff_comap_le,
    e.effectiveCartierUniversalIdeal_comap, relativeEffectiveCartierDegreeOneSection_val]

private theorem contains_section {T : Over S} (a : T ⟶ sectionIncidenceOver f s hs e) :
    (e.homEquiv (a ≫ incidenceProjection f s hs e)).val.val ≤
      (relativeEffectiveCartierDegreeOneSection f s hs (op T)).val.val := by
  apply (incidence_le_ker_iff f s hs e _).mp
  rw [← (sectionIncidenceIdeal f s hs e).ker_subschemeι]
  exact a.left.le_ker_comp _

private def divisorOfIncidence {T : Over S} (a : T ⟶ sectionIncidenceOver f s hs e) :
    (DD f d).obj (op T) :=
  relativeEffectiveCartierDegreeResidual f (e.homEquiv (a ≫ incidenceProjection f s hs e))
    (relativeEffectiveCartierDegreeOneSection f s hs (op T)) (contains_section f s hs e a)

private def addSection {T : Over S} (C : (DD f d).obj (op T)) : (DD f (d + 1)).obj (op T) :=
  let E := relativeEffectiveCartierDegreeOneSection f s hs (op T)
  ⟨C.val * E.val, mul_mem_relativeEffectiveCartierDegreeSubfunctor_obj f C.property E.property⟩

private theorem addSection_le {T : Over S} (C : (DD f d).obj (op T)) :
    (addSection f s hs C).val.val ≤ (relativeEffectiveCartierDegreeOneSection f s hs (op T)).val.val := by
  change (C.val * (relativeEffectiveCartierDegreeOneSection f s hs (op T)).val).val ≤ _
  rw [relativeEffectiveCartier_val_mul]
  exact fun _ ↦ Ideal.mul_le_right

private def incidenceOfDivisor {T : Over S} (C : (DD f d).obj (op T)) :
    T ⟶ sectionIncidenceOver f s hs e := by
  let a := e.homEquiv.symm (addSection f s hs C)
  let I := sectionIncidenceIdeal f s hs e
  have h : I ≤ a.left.ker := (incidence_le_ker_iff f s hs e a).mpr (by
    change (e.homEquiv (e.homEquiv.symm (addSection f s hs C))).val.val ≤ _
    rw [Equiv.apply_symm_apply]
    exact addSection_le f s hs C)
  let b := IsClosedImmersion.lift I.subschemeι a.left (I.ker_subschemeι.symm ▸ h)
  refine Over.homMk b ?_
  change b ≫ I.subschemeι ≫ H.hom = T.hom
  rw [← Category.assoc, IsClosedImmersion.lift_fac]
  exact Over.w a

private theorem incidenceOfDivisor_projection {T : Over S} (C : (DD f d).obj (op T)) :
    incidenceOfDivisor f s hs e C ≫ incidenceProjection f s hs e =
      e.homEquiv.symm (addSection f s hs C) :=
  Over.OverMorphism.ext (IsClosedImmersion.lift_fac _ _ _)

private def pointedDivisorEquiv (T : Over S) :
    (T ⟶ sectionIncidenceOver f s hs e) ≃ (DD f d).obj (op T) where
  toFun := divisorOfIncidence f s hs e
  invFun := incidenceOfDivisor f s hs e
  left_inv a := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (sectionIncidenceIdeal f s hs e).subschemeι).mp
    change (incidenceOfDivisor f s hs e (divisorOfIncidence f s hs e a) ≫ incidenceProjection f s hs e).left =
      (a ≫ incidenceProjection f s hs e).left
    rw [incidenceOfDivisor_projection]
    apply congrArg Over.Hom.left
    apply e.homEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (relativeEffectiveCartierDegreeResidual_mul f _ _ (contains_section f s hs e a))
  right_inv C := by
    unfold divisorOfIncidence
    simp only [incidenceOfDivisor_projection, Equiv.apply_symm_apply]
    exact relativeEffectiveCartierDegreeResidual_mul_right f C
      (relativeEffectiveCartierDegreeOneSection f s hs (op T))

/-- For a pointed relative curve, a representative in degree `d + 1` yields one in degree
`d`. The representing scheme is the closed locus of divisors containing the chosen section. -/
def degreeDivisorPredecessorRepresentableBy :
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy
      (sectionIncidenceOver f s hs e) where
  homEquiv := pointedDivisorEquiv f s hs e _
  homEquiv_comp b a := by
    change divisorOfIncidence f s hs e (b ≫ a) = (DD f d).map b.op (divisorOfIncidence f s hs e a)
    unfold divisorOfIncidence
    simp only [relativeEffectiveCartierDegreeResidual_map, ← e.homEquiv_comp, Category.assoc,
      relativeEffectiveCartierDegreeOneSection_map]

#print axioms degreeDivisorPredecessorRepresentableBy

include hs in
/-- A representative of a single degree on a pointed smooth proper curve over a locally
noetherian base is proper. Lower degrees are represented by successive incidence loci. -/
theorem isProper_degreeDivisorRepresentative_of_section [IsLocallyNoetherian S]
    (n : ℕ) {K : Over S}
    (r : (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy K) : IsProper K.hom := by
  induction n generalizing K with
  | zero =>
    have hT : IsTerminal K := IsTerminal.ofUniqueHom (fun _ ↦ r.homEquiv.symm default)
      fun _ _ ↦ r.homEquiv.injective (Subsingleton.elim _ _)
    let eK := hT.uniqueUpToIso (Over.mkIdTerminal (X := S))
    have : IsIso eK.hom.left := inferInstanceAs (IsIso ((Over.forget S).mapIso eK).hom)
    have he : eK.hom.left = K.hom := (Category.comp_id _).symm.trans (Over.w eK.hom)
    rw [← he]
    infer_instance
  | succ n ih =>
    let L := sectionIncidenceOver f s hs r
    let r₀ := degreeDivisorPredecessorRepresentableBy f s hs r
    have : IsProper L.hom := ih r₀
    let A := CartesianMonoidalCategory.fst L (Over.mk f)
    let q := r₀.effectiveCartierAddition r
    have : IsProper A.left := inferInstanceAs (IsProper (pullback.fst L.hom f))
    have : IsProper (q.left ≫ K.hom) := by
      rw [Over.w q, ← Over.w A]
      infer_instance
    exact isProper_of_finite_flat_surjective_cover q.left _

/-- Properness of any single degree-divisor representative of a smooth proper surjective
curve over a locally noetherian base follows from the representation itself. The curve becomes
pointed after the faithfully flat base change along its own structure map. -/
theorem isProper_singleDegreeDivisorRepresentative [IsLocallyNoetherian S] [Surjective f]
    (n : ℕ) {K : Over S}
    (r : (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy K) : IsProper K.hom := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let Δ := pullback.lift (𝟙 X) (𝟙 X) (by simp : 𝟙 X ≫ f = 𝟙 X ≫ f)
  have hΔ : Δ ≫ pullback.fst f f = 𝟙 X := pullback.lift_fst _ _ _
  have h : IsProper (((Over.pullback f).obj K).hom) :=
    isProper_degreeDivisorRepresentative_of_section (pullback.fst f f) Δ hΔ n
      (relativeDivisorBaseChangeRepresentableBy f f r)
  exact MorphismProperty.of_pullback_snd_of_descendsAlong (P := @IsProper)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (g := f)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ h

#print axioms isProper_degreeDivisorRepresentative_of_section
#print axioms isProper_singleDegreeDivisorRepresentative

end

end GonalityDensity
