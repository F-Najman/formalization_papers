import DensityTwistedEvaluationKernel
import TauCeti.AlgebraicGeometry.IdealSheaf.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport

/-!
# Canonical restriction after twisting the closed immersion sequence
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory BraidedCategory Limits
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Adjunction

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- Closed pushforward detects isomorphisms of module sheaves. -/
private theorem isIso_of_isIso_closedPushforward {M N : Z.Modules} (φ : M ⟶ N)
    [IsIso ((pushforward i).map φ)] : IsIso φ := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  obtain ⟨W, hW, hVW⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
  let U : X.Opens := ⟨W, hW⟩
  have hU : i ⁻¹ᵁ U = V := TopologicalSpace.Opens.ext hVW
  have hB : Function.Bijective (((pushforward i).map φ).app U) :=
    ConcreteCategory.bijective_of_isIso _
  change Function.Bijective (φ.app (i ⁻¹ᵁ U)) at hB
  exact (ConcreteCategory.isIso_iff_bijective _).mpr (hU ▸ hB)

private theorem isIso_unit_of_iso_closedPushforward {M : X.Modules} [M.IsQuasicoherent]
    {N : Z.Modules} (e : M ≅ (pushforward i).obj N) :
    IsIso ((pullbackPushforwardAdjunction i).unit.app M) := by
  refine Scheme.Modules.isIso_unit_app_of_ker_ideal_le_annihilator i M fun U ↦ ?_
  rw [(Scheme.Modules.sectionsLinearEquiv e U).annihilator_eq]
  exact i.ker_ideal_le_annihilator_pushforward N U

/-- The counit for restriction of a pushed-forward structure sheaf along a closed immersion
is an isomorphism. -/
private theorem isIso_closedCounit_unit :
    IsIso ((pullbackPushforwardAdjunction i).counit.app (𝟙_ Z.Modules)) := by
  let adj := pullbackPushforwardAdjunction i
  let U := 𝟙_ Z.Modules
  have : IsIso (adj.unit.app ((pushforward i).obj U)) :=
    isIso_unit_of_iso_closedPushforward i (Iso.refl _)
  have : IsIso ((pushforward i).map (adj.counit.app U)) :=
    isIso_of_hom_comp_eq_id (adj.unit.app ((pushforward i).obj U)) (adj.right_triangle_components U)
  exact isIso_of_isIso_closedPushforward i (adj.counit.app U)

end Adjunction

section Twist

variable {X : Scheme.{u}} (I : X.IdealSheafData) (L : InvertibleSheaf X)

local notation "i" => I.subschemeι
local notation "U" => pushforward i
local notation "F" => Scheme.Modules.pullback i
local notation "adj" => pullbackPushforwardAdjunction i
local notation "O" => (𝟙_ I.subscheme.Modules)

private def restrictionTwistAdjoint :
    (F).obj (I.pushforwardSubscheme ⊗ L.obj) ⟶ (F).obj L.obj :=
  Functor.OplaxMonoidal.δ F ((U).obj O) L.obj ≫
    (adj).counit.app O ▷ (F).obj L.obj ≫ (λ_ ((F).obj L.obj)).hom

private theorem isIso_restrictionTwistAdjoint :
    IsIso (restrictionTwistAdjoint I L) := by
  have h : IsIso ((adj).counit.app O) := isIso_closedCounit_unit i
  unfold restrictionTwistAdjoint
  infer_instance

/-- The canonical quotient comparison takes the tensor model for restriction to the actual
pushforward of the restricted line bundle. -/
def twistedIdealRestrictionComparison :
    I.pushforwardSubscheme ⊗ L.obj ≅ (U).obj ((F).obj L.obj) := by
  let M := I.pushforwardSubscheme ⊗ L.obj
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let e : M ≅ (U).obj ((F).obj L.obj) :=
    β_ I.pushforwardSubscheme L.obj ≪≫
      I.tensorPushforwardSubschemeIso E ≪≫
      (U).mapIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i E))
  have : IsIso ((adj).unit.app M) := isIso_unit_of_iso_closedPushforward i e
  have : IsIso (restrictionTwistAdjoint I L) := isIso_restrictionTwistAdjoint I L
  exact asIso ((adj).unit.app M ≫ (U).map (restrictionTwistAdjoint I L))

/-- The quotient arrow of the twisted ideal sequence is the actual adjunction restriction,
under the canonical comparison. -/
theorem twistedIdealRestrictionComparison_comp :
    (λ_ L.obj).inv ≫ (twistedIdealSequence L I).g ≫
      (twistedIdealRestrictionComparison I L).hom = (adj).unit.app L.obj := by
  let M := I.pushforwardSubscheme ⊗ L.obj
  have hhom : (twistedIdealRestrictionComparison I L).hom =
      ((adj).homEquiv M ((F).obj L.obj)) (restrictionTwistAdjoint I L) := by
    rw [Adjunction.homEquiv_unit]
    rfl
  have hmap : (twistedIdealSequence L I).g =
      Functor.LaxMonoidal.ε U ▷ L.obj := by
    exact congrArg (· ▷ L.obj) (Scheme.Modules.pushforward_ε i).symm
  rw [hhom, hmap]
  apply ((adj).homEquiv L.obj ((F).obj L.obj)).symm.injective
  rw [← Category.assoc, Adjunction.homEquiv_naturality_left_symm]
  change (F).map ((λ_ L.obj).inv ≫ Functor.LaxMonoidal.ε U ▷ L.obj) ≫
      ((adj).homEquiv M ((F).obj L.obj)).symm
        (((adj).homEquiv M ((F).obj L.obj)) (restrictionTwistAdjoint I L)) = _
  rw [Equiv.symm_apply_apply]
  have hunit : ((adj).homEquiv L.obj ((F).obj L.obj)).symm ((adj).unit.app L.obj) = 𝟙 _ := by
    apply ((adj).homEquiv L.obj ((F).obj L.obj)).injective
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
    exact (Category.comp_id ((adj).unit.app L.obj)).symm
  rw [hunit]
  simp only [restrictionTwistAdjoint, Functor.map_comp, Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_left_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, (adj).map_ε_comp_counit_app_unit,
    Functor.OplaxMonoidal.left_unitality_hom, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

/-- Relative surjectivity for the twisted ideal quotient is equivalent to surjectivity for
the actual restriction of the line bundle to the closed member. -/
theorem epi_pushforward_restriction_of_twistedEvaluation
    {T : Scheme.{u}} (p : X ⟶ T)
    (h : Epi ((pushforward p).map (twistedIdealSequence L I).g)) :
    Epi ((pushforward p).map ((adj).unit.app L.obj)) := by
  rw [← twistedIdealRestrictionComparison_comp I L, Functor.map_comp, Functor.map_comp]
  exact epi_comp' (IsIso.epi_of_iso ((pushforward p).map (λ_ L.obj).inv))
    (epi_comp' h (IsIso.epi_of_iso ((pushforward p).map (twistedIdealRestrictionComparison I L).hom)))

/-- The quotient comparisons identify the section kernels of the ideal sequence and of
the actual unit restriction. -/
theorem twistedIdealEvaluation_zero_iff_restriction_zero (z : Γ((twistedIdealSequence L I).X₂, ⊤)) :
    ((twistedIdealSequence L I).g.app ⊤) z = 0 ↔
      (((adj).unit.app L.obj).app ⊤) ((λ_ L.obj).hom.app ⊤ z) = 0 := by
  let e := twistedIdealRestrictionComparison I L
  have hcomp : (twistedIdealSequence L I).g ≫ e.hom = (λ_ L.obj).hom ≫ (adj).unit.app L.obj := by
    apply (cancel_epi (λ_ L.obj).inv).mp
    exact (twistedIdealRestrictionComparison_comp I L).trans
      (Iso.inv_hom_id_assoc (λ_ L.obj) ((adj).unit.app L.obj)).symm
  have hz := congrArg (fun φ ↦ φ.app ⊤ z) hcomp
  change ((twistedIdealSequence L I).g ≫ e.hom).app ⊤ z =
    (((λ_ L.obj).hom ≫ (adj).unit.app L.obj).app ⊤) z at hz
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at hz
  constructor
  · intro h
    exact hz.symm.trans ((congrArg (e.hom.app ⊤) h).trans (map_zero _))
  · intro h
    exact (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).injective
      ((hz.trans h).trans (map_zero _).symm)

omit I in
/-- A generated high twist recovers the ideal from the kernel of the actual restriction map
on sections of the line bundle. -/
theorem ideal_eq_of_actualRestriction_kernel_eq (I J : X.IdealSheafData)
    (σ : (I.sheaf ⊗ L.obj).GeneratingSections) (τ : (J.sheaf ⊗ L.obj).GeneratingSections)
    (h :
      (⇑(((pullbackPushforwardAdjunction I.subschemeι).unit.app L.obj).app ⊤)) ⁻¹' {0} =
      (⇑(((pullbackPushforwardAdjunction J.subschemeι).unit.app L.obj).app ⊤)) ⁻¹' {0}) :
    I = J := by
  apply ideal_eq_of_twistedIdealEvaluation_kernel_eq L I J σ τ
  ext z
  exact (twistedIdealEvaluation_zero_iff_restriction_zero I L z).trans
    ((Set.ext_iff.mp h ((λ_ L.obj).hom.app ⊤ z)).trans
      (twistedIdealEvaluation_zero_iff_restriction_zero J L z).symm)

#print axioms twistedIdealRestrictionComparison
#print axioms twistedIdealRestrictionComparison_comp
#print axioms epi_pushforward_restriction_of_twistedEvaluation
#print axioms ideal_eq_of_actualRestriction_kernel_eq

end Twist
end
end GonalityDensity
