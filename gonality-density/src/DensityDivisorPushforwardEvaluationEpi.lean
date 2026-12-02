import DensityDivisorUniformTwist
import DensityTwistedEvaluationKernel
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GeneratingSections
import DensityPicardPushforwardBaseChange

/-!
# Relative surjectivity of the universal high-twist divisor evaluation
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory Limits Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

/-- Vanishing on an open chart makes the last map in a short exact sequence surjective over
the chart's image. -/
theorem surjective_sections_of_subsingleton_cohomology_one_of_openImmersion
    {X Y : Scheme.{u}} (i : Y ⟶ X) [IsOpenImmersion i]
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h : Subsingleton (Cohomology ((Scheme.Modules.pullback i).obj S.X₁) 1)) :
    Function.Surjective (S.g.app i.opensRange) := by
  let F := restrictFunctor i
  let e := restrictFunctorIsoPullback i
  have hF : F.IsLeftAdjoint := Functor.isLeftAdjoint_of_iso e.symm
  have hS' := hS.map_of_exact F
  have h' : Subsingleton (Cohomology (F.obj S.X₁) 1) :=
    (Scheme.Modules.subsingleton_cohomology_congr (e.app S.X₁) 1).mpr h
  have hs := sections_surjective hS' h'
  have hsur : Function.Surjective (S.g.app (i ''ᵁ (⊤ : Y.Opens))) := by
    intro x
    let e₂ := S.X₂.restrictAppIso i (⊤ : Y.Opens)
    let e₃ := S.X₃.restrictAppIso i (⊤ : Y.Opens)
    obtain ⟨y, hy⟩ := hs (e₃.inv x)
    refine ⟨e₂.hom y, ?_⟩
    have hcomp := congrArg (fun h ↦ h y)
      (restrictFunctor_map_app_restrictAppIso_hom i S.g ⊤)
    change e₃.hom (((F.map S.g).app ⊤) y) = (S.g.app (i ''ᵁ ⊤)) (e₂.hom y) at hcomp
    exact hcomp.symm.trans ((congrArg e₃.hom hy).trans
      (ConcreteCategory.congr_hom e₃.inv_hom_id x))
  exact i.image_top_eq_opensRange ▸ hsur

/-- High-twist vanishing on all charts of an affine cover makes direct-image evaluation onto the
closed member an epimorphism of module sheaves on the base. -/
theorem epi_pushforward_map_of_affineCover_vanishing
    {X T : Scheme.{u}} (q : X ⟶ T) [QuasiCompact q] [QuasiSeparated q]
    {S : ShortComplex X.Modules} (hS : S.ShortExact) [S.X₃.IsQuasicoherent]
    {ι : Type*} (U : ι → T.affineOpens) (hU : ⨆ v, (U v).val = ⊤)
    (h : ∀ v, let i := pullback.fst q (U v).property.fromSpec
      Subsingleton (Cohomology ((Scheme.Modules.pullback i).obj S.X₁) 1)) :
    Epi ((pushforward q).map S.g) := by
  apply Scheme.Modules.Hom.epi_of_forall_surjective_app _ (fun v ↦ (U v).property) hU
  intro v
  have hv : IsAffineOpen (U v).val := (U v).property
  have hvimm : IsOpenImmersion hv.fromSpec := inferInstance
  let i := pullback.fst q hv.fromSpec
  have hi₀ : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (pullback.fst q (U v).property.fromSpec))
  have hi : i.opensRange = q ⁻¹ᵁ (U v).val := by
    change (pullback.fst q hv.fromSpec).opensRange = _
    rw [Scheme.Hom.opensRange_pullbackFst, IsAffineOpen.opensRange_fromSpec]
  have hs := surjective_sections_of_subsingleton_cohomology_one_of_openImmersion i hS (h v)
  rw [hi] at hs
  exact hs

section Universal

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  (j : C ⟶ projectiveLine R) [IsFinite j] [j.IsOver (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [RelativeDimensionLE 1 (C ↘ Spec (.of R))]
  {H : Over (Spec (.of R))} [IsProper H.hom] {d : ℕ}

local notation "f" => (C ↘ Spec (CommRingCat.of R))

local notation "q" => pullback.fst H.hom f

/-- For any sufficiently high twist, the evaluation of global sections onto the universal divisor
is surjective as a morphism of module sheaves on the whole parameter scheme. -/
theorem eventually_epi_universalDegreeDivisor_pushforwardEvaluation
    (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H) :
    ∀ᶠ m : ℕ in Filter.atTop,
      let L := (InvertibleSheaf.pullback (pullback.snd H.hom f ≫ j)).obj (projectiveLineTwist R m)
      Epi ((pushforward q).map (twistedIdealSequence L (universalDegreeDivisorIdeal r)).g) := by
  obtain ⟨U, hU, hTw⟩ := exists_affineCover_eventually_vanishes_and_generated_universalDegreeDivisor j r
  filter_upwards [hTw] with m hm
  let L := (InvertibleSheaf.pullback (pullback.snd H.hom f ≫ j)).obj (projectiveLineTwist R m)
  let I := universalDegreeDivisorIdeal r
  let S := twistedIdealSequence L I
  have : IsProper q := MorphismProperty.of_isPullback (IsPullback.of_hasPullback H.hom f).flip inferInstance
  have : S.X₃.IsQuasicoherent := by
    change (I.pushforwardSubscheme ⊗ L.obj).IsQuasicoherent
    infer_instance
  exact epi_pushforward_map_of_affineCover_vanishing q (twistedIdealSequence_shortExact L I)
    (fun v : U ↦ v.val) hU (fun v ↦ (hm v).1 1 (by decide))

end Universal

#print axioms surjective_sections_of_subsingleton_cohomology_one_of_openImmersion
#print axioms epi_pushforward_map_of_affineCover_vanishing
#print axioms eventually_epi_universalDegreeDivisor_pushforwardEvaluation

end
end GonalityDensity
