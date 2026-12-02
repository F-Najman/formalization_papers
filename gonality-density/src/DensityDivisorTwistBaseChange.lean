import DensityDivisorUniformTwist
import DensityPicardFiniteCurve
import DensityTwistedEvaluationKernel

/-!
# Base change of acyclicity and generation for a high divisor twist
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- A finite family of generating sections gives a finite generating family after any pullback. -/
theorem exists_generatingSections_pullback_of_generatingSections (g : Y ⟶ X) {M : X.Modules}
    (σ : M.GeneratingSections) [σ.IsFiniteType] :
    ∃ τ : ((Scheme.Modules.pullback g).obj M).GeneratingSections, τ.IsFiniteType := by
  let N := (Scheme.Modules.pullback g).obj M
  let e := SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom σ.I
  let p : (SheafOfModules.free σ.I : Y.Modules) ⟶ N :=
    e.inv ≫ (Scheme.Modules.pullback g).map σ.π
  have hσ : Epi (C := X.Modules) σ.π := σ.epi
  have hpb : Epi ((Scheme.Modules.pullback g).map σ.π) :=
    (Scheme.Modules.pullback g).map_epi σ.π
  have hp : Epi p := epi_comp' (IsIso.epi_of_iso e.inv) hpb
  have he : N.freeHomEquiv.symm (N.freeHomEquiv p) = p := Equiv.symm_apply_apply _ _
  let τ : N.GeneratingSections := ⟨σ.I, N.freeHomEquiv p, he.symm ▸ hp⟩
  exact ⟨τ, ⟨show Finite σ.I from inferInstance⟩⟩

/-- Vanishing of first cohomology for the given twist on an affine coefficient chart persists
under arbitrary affine base changes, and its generating family stays finite. -/
theorem subsingleton_cohomology_one_and_generated_affineBaseChange
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of A))]
    (j : X ⟶ projectiveLine R) [IsAffineHom j] [j.IsOver (Spec (.of R))]
    {g : Y ⟶ X} (h : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A))
    (M : X.Modules) [M.IsQuasicoherent] [Subsingleton (Cohomology M 1)]
    (σ : M.GeneratingSections) [σ.IsFiniteType] :
    Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj M) 1) ∧
      ∃ τ : ((Scheme.Modules.pullback g).obj M).GeneratingSections, τ.IsFiniteType := by
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of R)), ← comp_over j (Spec (.of R))]
    infer_instance
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_two_affine_opens_of_affine_to_projectiveLine j
  exact ⟨subsingleton_cohomology_one_pullback h M hU hV (hU.inf hV) hUV,
    exists_generatingSections_pullback_of_generatingSections g σ⟩

/-- If a Cartier divisor remains Cartier on the test curve, pulling back its twisted ideal
agrees with twisting its actual inverse-image ideal. This applies to arbitrary base change of
a relative effective Cartier divisor. -/
def twistedIdealPullbackIso (g : Y ⟶ X) (I : X.IdealSheafData) (L : InvertibleSheaf X)
    (hI : I.IsEffectiveCartier) (hJ : (I.comap g).IsEffectiveCartier) :
    (Scheme.Modules.pullback g).obj (I.sheaf ⊗ L.obj) ≅
      (I.comap g).sheaf ⊗ ((InvertibleSheaf.pullback g).obj L).obj := by
  have := Scheme.IdealSheafData.isIso_pullbackSheafHom I g hI hJ
  exact (Functor.Monoidal.μIso (Scheme.Modules.pullback g) I.sheaf L.obj).symm ≪≫
    whiskerRightIso (asIso (I.pullbackSheafHom g)) ((Scheme.Modules.pullback g).obj L.obj)

/-- The high-twist evaluation and ideal generation on a test curve follow from vanishing and
generation of the pullback of the twisted ideal. -/
theorem surjective_twistedIdealEvaluation_and_generated_of_pullback
    (g : Y ⟶ X) (I : X.IdealSheafData) (L : InvertibleSheaf X)
    (hI : I.IsEffectiveCartier) (hJ : (I.comap g).IsEffectiveCartier)
    (h₁ : Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj (I.sheaf ⊗ L.obj)) 1))
    (hgen : ∃ σ : ((Scheme.Modules.pullback g).obj (I.sheaf ⊗ L.obj)).GeneratingSections,
      σ.IsFiniteType) :
    let L' := (InvertibleSheaf.pullback g).obj L
    Function.Surjective ⇑((twistedIdealSequence L' (I.comap g)).g.app ⊤) ∧
      ∃ τ : ((I.comap g).sheaf ⊗ L'.obj).GeneratingSections, τ.IsFiniteType := by
  let e := twistedIdealPullbackIso g I L hI hJ
  obtain ⟨σ, _⟩ := hgen
  exact ⟨surjective_twistedIdealEvaluation _ _ ((Scheme.Modules.subsingleton_cohomology_congr e 1).mp h₁),
    ⟨_, SheafOfModules.GeneratingSections.isFiniteType_equivOfIso e σ⟩⟩

#print axioms exists_generatingSections_pullback_of_generatingSections
#print axioms subsingleton_cohomology_one_and_generated_affineBaseChange
#print axioms twistedIdealPullbackIso
#print axioms surjective_twistedIdealEvaluation_and_generated_of_pullback

end
end GonalityDensity
