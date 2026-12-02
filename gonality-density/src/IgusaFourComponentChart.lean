import IgusaFourSpecialization
import TauCeti.RingTheory.RegularLocalRing.Normal

/-! # The conic chart over its smooth normal modular component -/

open AlgebraicGeometry CategoryTheory IsLocalRing TauCeti TauCeti.AlgebraicGeometry
open IgusaFullLevelUniversal IgusaPrincipalMass

namespace IgusaLevelFour
noncomputable section

variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]

omit [IsAlgClosed K] in
private theorem four_ne_zero : (4 : K) ≠ 0 := by
  simpa only [show (2 : K)^2 = 4 by norm_num] using pow_ne_zero 2 (NeZero.ne (2 : K))

private abbrev genericImage : fullLevelScheme K 4 :=
  conicClassifyingMap K (closedPoint (RatFunc K))

/-- The open-and-closed inclusion of the component selected by the generic conic marking. -/
abbrev conicComponentInclusion : conicComponent K ⟶ fullLevelScheme K 4 :=
  componentInclusion K 4 (four_ne_zero K) (by decide) (genericImage K)

/-- The chart's classifying morphism with target the fixed conic component. -/
def conicOpenComponentMap : Spec (.of (ConicOpenRing K)) ⟶ conicComponent K :=
  IsOpenImmersion.lift (conicComponentInclusion K) (conicOpenClassifyingMap K) (by
    change Set.range (conicOpenClassifyingMap K) ⊆
      Set.range (componentOpen K 4 (four_ne_zero K) (by decide) (genericImage K)).ι
    rw [Scheme.Opens.range_ι, componentOpen_coe]
    rintro _ ⟨x, rfl⟩
    exact conicOpenClassifyingMap_mem_component K x)

@[reassoc]
theorem conicOpenComponentMap_comp :
    conicOpenComponentMap K ≫ conicComponentInclusion K = conicOpenClassifyingMap K :=
  IsOpenImmersion.lift_fac _ _ _

/-- On the generic point this is the previously constructed dominant map. -/
theorem conicOpenComponentMap_generic :
    Spec.map (CommRingCat.ofHom (conicOpenToRatFunc K)) ≫ conicOpenComponentMap K =
      conicComponentMap K := by
  apply (cancel_mono (conicComponentInclusion K)).mp
  rw [Category.assoc, conicOpenComponentMap_comp, conicOpenClassifyingMap_generic]
  exact (conicComponentMap_comp K).symm

instance conicOpenComponentMap_dominant : IsDominant (conicOpenComponentMap K) := by
  let η := Spec.map (CommRingCat.ofHom (conicOpenToRatFunc K))
  have : IsDominant (η ≫ conicOpenComponentMap K) :=
    (conicOpenComponentMap_generic K).symm ▸ conicComponentMap_dominant K
  exact IsDominant.of_comp η (conicOpenComponentMap K)

theorem conicOpenComponentMap_over :
    conicOpenComponentMap K ≫ (conicComponent K ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K (ConicOpenRing K))) := by
  let m : fullLevelScheme K 4 ⟶ Spec (.of K) :=
    (fullLevelSchemeOver K 4 (four_ne_zero K) (by decide)).hom
  change conicOpenComponentMap K ≫ conicComponentInclusion K ≫ m = _
  rw [← Category.assoc, conicOpenComponentMap_comp]
  exact conicOpenClassifyingMap_over K

/-- The coordinate ring is integrally closed since the component is an affine
smooth curve over the ground field. -/
instance conicComponent_coordRing_normal : IsIntegrallyClosed Γ(conicComponent K, ⊤) := by
  let Y := conicComponent K
  let m := conicComponentInclusion K ≫
    (fullLevelSchemeOver K 4 (four_ne_zero K) (by decide)).hom
  have : SmoothOfRelativeDimension 1 m := component_smooth K 4 (four_ne_zero K) (by decide) _
  have : Smooth m := SmoothOfRelativeDimension.smooth 1 m
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian m
  have hU : IsAffineOpen (⊤ : Y.Opens) := isAffineOpen_top Y
  have : IsNoetherianRing Γ(Y, ⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤, hU⟩
  have : IsRegularRing Γ(Y, ⊤) := (isRegularRing_iff_isRegularLocalRing_stalk hU).mpr
    fun y _ ↦ isRegularLocalRing_stalk_of_smooth m y
  exact TauCeti.IsRegularRing.isIntegrallyClosed Γ(Y, ⊤)

#print axioms conicOpenComponentMap_comp
#print axioms conicOpenComponentMap_generic
#print axioms conicOpenComponentMap_dominant
#print axioms conicOpenComponentMap_over
#print axioms conicComponent_coordRing_normal

end
end IgusaLevelFour
