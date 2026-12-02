import IgusaFourComponentChart
import IgusaFourGenericMark
import IgusaFourAffineIso

/-! # The level-four conic chart is its entire connected modular component -/
open AlgebraicGeometry CategoryTheory IsLocalRing TauCeti TauCeti.AlgebraicGeometry
open IgusaFullLevelUniversal IgusaPrincipalMass
namespace IgusaLevelFour
noncomputable section
variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]

omit [IsAlgClosed K] in
private theorem four_ne : (4 : K) ≠ 0 := by
  simpa only [show (2 : K)^2 = 4 by norm_num] using pow_ne_zero 2 (NeZero.ne (2 : K))

/-- Normality and the full generic field of definition identify the smooth chart
with the component as a scheme over the ground field. -/
instance conicOpenComponentMap_isIso : IsIso (conicOpenComponentMap K) := by
  apply conicOpen_isIso_of_affine_generic K (conicComponent K ↘ Spec (.of K))
    (conicOpenComponentMap K) (conicOpenComponentMap_over K)
  · refine ⟨(conicComponentInclusion K).appTop (universalJ (four_ne K)), ?_⟩
    have H := congrArg (fun f : Spec (.of (ConicOpenRing K)) ⟶ fullLevelScheme K 4 =>
      (Scheme.ΓSpecIso (.of (ConicOpenRing K))).hom (f.appTop (universalJ (four_ne K))))
      (conicOpenComponentMap_comp K)
    exact H.trans (conicOpenClassifyingMap_appTop_j K)
  · intro J u hu
    apply generic_field_of_definition K (four_ne K) J (u ≫ conicComponentInclusion K)
    rw [← Category.assoc, hu, conicOpenComponentMap_generic]
    exact conicComponentMap_comp K

theorem conicOpenClassifyingMap_isOpenImmersion : IsOpenImmersion (conicOpenClassifyingMap K) := by
  rw [← conicOpenComponentMap_comp]
  infer_instance

theorem conicOpenClassifyingMap_range : Set.range (conicOpenClassifyingMap K) =
    connectedComponent (conicClassifyingMap K (closedPoint (RatFunc K))) := by
  rw [← conicOpenComponentMap_comp, Scheme.Hom.comp_base]
  change Set.range (conicComponentInclusion K ∘ conicOpenComponentMap K) = _
  rw [Function.Surjective.range_comp (f := conicOpenComponentMap K) (conicOpenComponentMap K).surjective]
  exact (Scheme.Opens.range_ι _).trans (componentOpen_coe ..)

#print axioms conicOpenComponentMap_isIso
end
end IgusaLevelFour
