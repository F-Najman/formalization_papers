import Lemma42AbelGeometric
import DensityAbelSpecialization
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity

/-! # Specializing the Abel image on a specified flat model -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

/-- The Abel morphism of the divisor functor on the actual base-changed curve. -/
def baseChangedAbel {S U C : Scheme.{u}} (f : C ⟶ S)
    [IsProper f] [RelativeDimensionLE 1 f] [HasPicardScheme f] (g : U ⟶ S)
    {d : ℕ} {H : Over S}
    (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H) :
    (Over.pullback g).obj H ⟶ picardScheme (pullback.fst g f) :=
  effectiveDivisorAbelMorphism (pullback.fst g f)
    (relativeDivisorBaseChangeRepresentableBy f g (d := d) (H := H) r)

section FieldBaseChange

variable {S C : Scheme.{u}} (f : C ⟶ S)
  [IsProper f] [RelativeDimensionLE 1 f] [HasPicardScheme f] [IsSeparated (picardScheme f).hom]
  {k : Type u} [Field k] (g : Spec (.of k) ⟶ S)
  [SmoothOfRelativeDimension 1 (pullback.fst g f)] [GeometricallyIntegral (pullback.fst g f)]
  {d : ℕ} {H : Over S} [IsProper H.hom]
  (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)

set_option backward.isDefEq.respectTransparency false in
/-- The Abel map on the specified fibre is a closed immersion under the geometric gonality bound. -/
theorem isClosedImmersion_baseChangedAbel (hd : d < geometricGonality (pullback.fst g f)) :
    IsClosedImmersion (baseChangedAbel f g (d := d) (H := H) r).left := by
  have : IsProper ((Over.pullback g).obj H).hom :=
    inferInstanceAs (IsProper (pullback.snd H.hom g))
  have : IsSeparated (picardScheme (pullback.fst g f)).hom := by
    let μ := picardSchemeBaseChangeIso f g
    rw [← Over.w μ.hom]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsSeparated) μ.hom.left _).mpr
      (inferInstanceAs (IsSeparated (pullback.snd (picardScheme f).hom g)))
  exact isClosedImmersion_abel_of_lt_geometricGonality (pullback.fst g f)
    (relativeDivisorBaseChangeRepresentableBy f g (d := d) (H := H) r) hd

end FieldBaseChange

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

variable {C : Scheme.{u}} (f : C ⟶ Spec (.of R))
  [IsProper f] [RelativeDimensionLE 1 f] [HasPicardScheme f] [IsSeparated (picardScheme f).hom]
  [SmoothOfRelativeDimension 1 (pullback.fst (Spec.algebraMap R (IsLocalRing.ResidueField R)) f)]
  [GeometricallyIntegral (pullback.fst (Spec.algebraMap R (IsLocalRing.ResidueField R)) f)]
  {d : ℕ} {H : Over (Spec (.of R))} [IsProper H.hom]
  (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)

local notation "κ" => IsLocalRing.ResidueField R
local notation "s₀" => (Spec.algebraMap R (IsLocalRing.ResidueField R))
local notation "sη" => (Spec.algebraMap R K)
local notation "f₀" => pullback.fst s₀ f
local notation "r₀" => relativeDivisorBaseChangeRepresentableBy f s₀ (d := d) (H := H) r
local notation "β₀" => baseChangedAbel f s₀ (d := d) (H := H) r

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- If the generic map of a flat model lands in the generic Abel image, the map
of its specified reduced special fibre factors through `W_d`. The representing
map gives a relative effective Cartier divisor, finite and flat of degree `d`.
Every pullback, in particular every geometric fibre, is the unique effective
divisor of its prescribed Picard class. -/
theorem exists_divisor_family_specializing_abel_image {T : Over (Spec (.of R))} [Flat T.hom]
    [IsReduced ((Over.pullback s₀).obj T).left] (a : T ⟶ picardScheme f)
    (hd : d < geometricGonality f₀)
    (hgen : Set.range (baseChangedPicardMorphism f sη a).left ⊆
      Set.range (baseChangedAbel f sη (d := d) (H := H) r).left) :
    let B := (Over.pullback s₀).obj T
    let a₀ := baseChangedPicardMorphism f s₀ a
    ∃ w : B ⟶ (Over.pullback s₀).obj H, w ≫ β₀ = a₀ ∧
      let D := (r₀).homEquiv w
      let p := D.val.val.subschemeι ≫ pullback.fst B.hom f₀
      IsFinite p ∧ Flat p ∧ (∀ x, p.finrank x = d) ∧
      effectiveDivisorPicardClass f₀ D = (picardSchemeRepresentableBy f₀).homEquiv a₀ ∧
      ∀ {U : Over (Spec (.of κ))} (y : U ⟶ B)
        (E : (relativeEffectiveCartierDegreeSubfunctor f₀ d).toFunctor.obj (op U)),
        E = (relativeEffectiveCartierDegreeSubfunctor f₀ d).toFunctor.map y.op D ↔
          effectiveDivisorPicardClass f₀ E = (picardSchemeRepresentableBy f₀).homEquiv (y ≫ a₀) := by
  let B := (Over.pullback s₀).obj T
  let a₀ := baseChangedPicardMorphism f s₀ a
  have : IsClosedImmersion (β₀).left := isClosedImmersion_baseChangedAbel f s₀ r hd
  let j := genericFiberι R K T.hom
  have : IsSchemeTheoreticallyDominant j :=
    isSchemeTheoreticallyDominant_genericFiberι R K (IsFractionRing.injective R K) T.hom
  have hj : DenseRange j := (isDominant_iff _).mp inferInstance
  have h := range_comp_baseChange_projection_subset_abel_image f sη r a hgen
  have hRange : Set.range a₀.left ⊆ Set.range (β₀).left :=
    range_baseChangedPicardMorphism_subset_abel_image f s₀ r a j hj h
  obtain ⟨w, hw, _⟩ := existsUnique_lift_closedImmersion_of_range_subset a₀.left (β₀).left hRange
  let v : B ⟶ (Over.pullback s₀).obj H := Over.homMk w (by
    rw [← Over.w (β₀), ← Category.assoc, hw, Over.w a₀])
  have hv : v ≫ β₀ = a₀ := Over.OverMorphism.ext hw
  let D := (r₀).homEquiv v
  have hD := (mem_relativeEffectiveCartierSubfunctor_obj_iff f₀).mp D.val.property
  have hclass : effectiveDivisorPicardClass f₀ D = (picardSchemeRepresentableBy f₀).homEquiv a₀ :=
    (homEquiv_comp_effectiveDivisorAbelMorphism f₀ r₀ v).symm.trans
      (congrArg (picardSchemeRepresentableBy f₀).homEquiv hv)
  refine ⟨v, hv, hD.isFinite, hD.flat, congrFun D.property, hclass, ?_⟩
  have : IsClosedImmersion (effectiveDivisorAbelMorphism f₀ r₀).left :=
    isClosedImmersion_baseChangedAbel f s₀ r hd
  intro U y E
  exact eq_pullback_divisor_iff_abelClass_eq f₀ r₀ a₀ y D hclass E

#print axioms isClosedImmersion_baseChangedAbel
#print axioms exists_divisor_family_specializing_abel_image

end
end Lemma42
