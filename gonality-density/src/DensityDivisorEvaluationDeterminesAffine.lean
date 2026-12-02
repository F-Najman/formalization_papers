import DensityTwistedRestrictionComparison
import DensityUniversalTwistGeneration
import DensityDivisorPushforwardEvaluationEpi

/-!
# Universal divisor restriction and its faithful section kernels
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private theorem epi_pushforward_restriction_of_iso
    {X D T : Scheme.{u}} (q : X ⟶ T) (i : D ⟶ X) {A B : X.Modules} (e : A ≅ B)
    (hB : Epi ((pushforward q).map ((pullbackPushforwardAdjunction i).unit.app B))) :
    Epi ((pushforward q).map ((pullbackPushforwardAdjunction i).unit.app A)) := by
  let adj := pullbackPushforwardAdjunction i
  let β := ((pushforward i).mapIso ((Scheme.Modules.pullback i).mapIso e))
  have h := congrArg (pushforward q).map (adj.unit.naturality e.hom)
  change (pushforward q).map (e.hom ≫ adj.unit.app B) =
    (pushforward q).map (adj.unit.app A ≫ β.hom) at h
  rw [Functor.map_comp, Functor.map_comp] at h
  have he : Epi ((pushforward q).map e.hom ≫ (pushforward q).map (adj.unit.app B)) :=
    epi_comp' (IsIso.epi_of_iso _) hB
  let β' := (pushforward q).mapIso β
  have h' : (pushforward q).map (adj.unit.app A) =
    ((pushforward q).map e.hom ≫ (pushforward q).map (adj.unit.app B)) ≫ β'.inv := by
    apply (cancel_mono β'.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact h.symm
  rw [h']
  exact epi_comp' he (IsIso.epi_of_iso β'.inv)


section Universal

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  (j : C ⟶ projectiveLine R) [IsFinite j] [j.IsOver (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [RelativeDimensionLE 1 (C ↘ Spec (.of R))]
  {H : Over (Spec (.of R))} [IsProper H.hom] {d : ℕ}

local notation "f" => (C ↘ Spec (CommRingCat.of R))
local notation "q" => pullback.fst H.hom f

/-- The actual restriction of the high twist to the universal divisor is relatively surjective,
with the line bundle first taken on the curve and then pulled back to the universal family. -/
theorem eventually_epi_universalDegreeDivisor_actualRestriction
    (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H) :
    ∀ᶠ m : ℕ in Filter.atTop,
      let L := (InvertibleSheaf.pullback j).obj (projectiveLineTwist R m)
      let Lₕ := (InvertibleSheaf.pullback (pullback.snd H.hom f)).obj L
      Epi ((pushforward q).map
        ((pullbackPushforwardAdjunction (universalDegreeDivisorIdeal r).subschemeι).unit.app Lₕ.obj)) := by
  filter_upwards [eventually_epi_universalDegreeDivisor_pushforwardEvaluation j r] with m hm
  let I := universalDegreeDivisorIdeal r
  let L := (InvertibleSheaf.pullback j).obj (projectiveLineTwist R m)
  let Lₕ := (InvertibleSheaf.pullback (pullback.snd H.hom f)).obj L
  let L' := (InvertibleSheaf.pullback (pullback.snd H.hom f ≫ j)).obj (projectiveLineTwist R m)
  let e : Lₕ.obj ≅ L'.obj :=
    (Scheme.Modules.pullbackComp (pullback.snd H.hom f) j).app (projectiveLineTwist R m).obj
  exact epi_pushforward_restriction_of_iso q I.subschemeι e
    (epi_pushforward_restriction_of_twistedEvaluation I L' q hm)

/-- On an arbitrary affine test, a divisor is determined by the kernel of the map on global
sections of the actual pulled-back line bundle into its restriction to the divisor. -/
theorem eventually_actualRestriction_kernel_determines_affineDegreeDivisorPoint
    (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ {T : Over (Spec (.of R))} [IsAffine T.left]
      (a b : T ⟶ H),
      let L := (InvertibleSheaf.pullback j).obj (projectiveLineTwist R m)
      let Lₜ := (InvertibleSheaf.pullback (pullback.snd T.hom f)).obj L
      let I := (r.homEquiv a).val.val
      let J := (r.homEquiv b).val.val
      (⇑(((pullbackPushforwardAdjunction I.subschemeι).unit.app Lₜ.obj).app ⊤)) ⁻¹' {0} =
        (⇑(((pullbackPushforwardAdjunction J.subschemeι).unit.app Lₜ.obj).app ⊤)) ⁻¹' {0} → a = b := by
  filter_upwards [eventually_degreeDivisorHighTwist_globallyGenerated_overAffine j r]
    with m hm
  intro T _ a b
  dsimp only
  intro h
  let L := (InvertibleSheaf.pullback j).obj (projectiveLineTwist R m)
  let Lₜ := (InvertibleSheaf.pullback (pullback.snd T.hom f)).obj L
  let L' := (InvertibleSheaf.pullback (pullback.snd T.hom f ≫ j)).obj (projectiveLineTwist R m)
  let e : L'.obj ≅ Lₜ.obj :=
    ((Scheme.Modules.pullbackComp (pullback.snd T.hom f) j).app (projectiveLineTwist R m).obj).symm
  obtain ⟨σ⟩ := hm (r.homEquiv a)
  obtain ⟨τ⟩ := hm (r.homEquiv b)
  have he := ideal_eq_of_actualRestriction_kernel_eq Lₜ _ _
    (SheafOfModules.GeneratingSections.equivOfIso (whiskerLeftIso _ e) σ)
    (SheafOfModules.GeneratingSections.equivOfIso (whiskerLeftIso _ e) τ) h
  exact r.homEquiv.injective (Subtype.ext (Subtype.ext he))

end Universal

#print axioms eventually_epi_universalDegreeDivisor_actualRestriction
#print axioms eventually_actualRestriction_kernel_determines_affineDegreeDivisorPoint

end
end GonalityDensity
