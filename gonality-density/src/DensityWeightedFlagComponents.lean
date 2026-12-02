import DensityWeightedGeometricScaling
import DensityClopenIntersection
import DensityAtThreeIntersection

/-!
# Weighted intersection on the components of a polarized surface section

A single polarized flag may end in a disconnected smooth surface.
Its weighted intersection is still the sum of the genuine surface
intersection forms on the clopen components.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.AlgebraicGeometry
open scoped Function TensorProduct

namespace GonalityDensity

universe u v

noncomputable section

open Scheme

/-- A smooth polarized surface section together with a finite clopen partition
into integral components. Projectivity and local factoriality of the components
follow from the flag and the surface hypotheses. -/
structure PolarizedSurfaceComponents (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (H : LineBundleClass X) (n : ℕ) (ι : Type u) where
  surface : Scheme.{u}
  inclusion : surface ⟶ X
  flag : HasPolarizedCartierFlag H inclusion n
  dim_le : topologicalKrullDim surface ≤ 2
  smooth : Smooth (inclusion ≫ (X ↘ Spec (.of K)))
  opens : ι → surface.Opens
  cover : ⨆ i, opens i = ⊤
  disjoint : Pairwise (Disjoint on opens)
  integral : ∀ i, IsIntegral (opens i).toScheme

namespace PolarizedSurfaceComponents

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  {H : LineBundleClass X} {n : ℕ} {ι : Type u}
  (S : PolarizedSurfaceComponents K H n ι)

local notation "B" => (S.surface)
local notation "j" => (S.inclusion)
local notation "U" => (S.opens)

private theorem isClosedImmersion_inclusion : IsClosedImmersion j := by
  obtain ⟨T, f, e, he, ⟨flag⟩⟩ := S.flag
  have : IsClosedImmersion f := flag.isClosedImmersion
  rw [← e.inv_hom_id_assoc j, he]
  infer_instance

private theorem component_dim_le (i : ι) : topologicalKrullDim (U i).toScheme ≤ 2 :=
  (U i).ι.topologicalKrullDim_le.trans S.dim_le

private theorem component_factorial (i : ι) (y : (U i).toScheme) :
    UniqueFactorizationMonoid ((U i).toScheme.presheaf.stalk y) := by
  have : Smooth (j ≫ (X ↘ Spec (.of K))) := S.smooth
  have : Smooth ((U i).ι ≫ j ≫ (X ↘ Spec (.of K))) := inferInstance
  have : IsRegular (U i).toScheme := IsRegular.of_smooth ((U i).ι ≫ j ≫ (X ↘ Spec (.of K)))
  exact IsRegular.uniqueFactorizationMonoid_stalk y
    (WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim y).trans
      (S.component_dim_le i)))

/-- The actual integer intersection on one surface component. -/
def componentIntersection (i : ι) (L D : LineBundleClass X) : ℤ :=
  letI : (B).Over (Spec (.of K)) := ⟨j ≫ (X ↘ Spec (.of K))⟩
  Chow.classIntersectionNumber K (U i).toScheme
    (LineBundleClass.pullback ((U i).ι ≫ j) L) (LineBundleClass.pullback ((U i).ι ≫ j) D)

variable [X.IsProjectiveOver K]

private def componentPairingWithSymmetry (i : ι) :
    {D : LinearMap.BilinForm ℝ (RealPicard X) // D.IsSymm} :=
  letI : (B).Over (Spec (.of K)) := ⟨j ≫ (X ↘ Spec (.of K))⟩
  letI : (j).IsOver (Spec (.of K)) := ⟨rfl⟩
  letI : IsClosedImmersion j := S.isClosedImmersion_inclusion
  letI : (B).IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K j
  letI : IsClosedImmersion (U i).ι := isClosedImmersion_ι_of_pairwiseDisjoint_iSup_eq_top U S.cover S.disjoint i
  letI : (U i).toScheme.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K (U i).ι
  letI : IsIntegral (U i).toScheme := S.integral i
  letI : ∀ y : (U i).toScheme, UniqueFactorizationMonoid ((U i).toScheme.presheaf.stalk y) :=
    S.component_factorial i
  ⟨realSlicedIntersectionForm K ((U i).ι ≫ j) (S.component_dim_le i),
    realSlicedIntersectionForm_isSymm K ((U i).ι ≫ j) (S.component_dim_le i)⟩

/-- The real intersection form on one component acts on the ambient Picard space. -/
def componentPairing (i : ι) : LinearMap.BilinForm ℝ (RealPicard X) :=
  (S.componentPairingWithSymmetry i).val

theorem componentPairing_isSymm (i : ι) : (S.componentPairing i).IsSymm :=
  (S.componentPairingWithSymmetry i).property

theorem componentPairing_class (i : ι) (L D : LineBundleClass X) :
    S.componentPairing i (realPicardClass L) (realPicardClass D) =
      (S.componentIntersection i L D : ℝ) := by
  unfold componentPairing componentPairingWithSymmetry componentIntersection
  rw [realSlicedIntersectionForm_class, slicedIntersectionForm_apply]

variable [Fintype ι]

/-- All normalized flags on the same polarized scheme compute the same sum of
integer intersections on their actual surface components. -/
theorem sum_componentIntersection_eq_weightedEuler (L D : LineBundleClass X) :
    ∑ i, S.componentIntersection i L D = weightedEulerIntersectionNumber K H L D n := by
  let : (B).Over (Spec (.of K)) := ⟨j ≫ (X ↘ Spec (.of K))⟩
  let : (j).IsOver (Spec (.of K)) := ⟨rfl⟩
  have : IsClosedImmersion j := S.isClosedImmersion_inclusion
  have : (B).IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K j
  have h := classIntersectionNumber_eq_sum_clopen (K := K) U S.cover S.disjoint
    (LineBundleClass.pullback j L) (LineBundleClass.pullback j D)
  rw [← S.flag.classIntersectionNumber_eq_weightedEuler S.dim_le]
  simpa only [componentIntersection, ← LineBundleClass.pullback_comp] using h.symm

/-- The weighted Euler intersection is the sum of the real component
pairings on the images of integral classes. -/
theorem sum_componentPairing_class (L D : LineBundleClass X) :
    ∑ i, S.componentPairing i (realPicardClass L) (realPicardClass D) =
      (weightedEulerIntersectionNumber K H L D n : ℝ) := by
  simp only [S.componentPairing_class, ← Int.cast_sum, S.sum_componentIntersection_eq_weightedEuler]

/-- The total real pairing is the sum of the actual component forms. -/
def pairing : LinearMap.BilinForm ℝ (RealPicard X) :=
  ∑ i, S.componentPairing i

theorem pairing_apply (P Q : RealPicard X) : S.pairing P Q = ∑ i, S.componentPairing i P Q := by
  simp only [pairing, LinearMap.sum_apply]

theorem pairing_class (L D : LineBundleClass X) :
    S.pairing (realPicardClass L) (realPicardClass D) =
      (weightedEulerIntersectionNumber K H L D n : ℝ) := by
  rw [S.pairing_apply, S.sum_componentPairing_class]

theorem pairing_isSymm : S.pairing.IsSymm := by
  refine ⟨fun P Q ↦ ?_⟩
  simp only [S.pairing_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (S.componentPairing_isSymm i).eq P Q

/-- A componentwise projection formula with the same multiplier on each
component gives the weighted projection formula, even when the two flags
select different disconnected surfaces. -/
theorem weightedEulerIntersectionNumber_pullback_of_component_comparison
    (T : PolarizedSurfaceComponents K H n ι) (f : X ⟶ X) (q : ℤ)
    (h : ∀ i L D, S.componentIntersection i (LineBundleClass.pullback f L)
      (LineBundleClass.pullback f D) = q * T.componentIntersection i L D)
    (L D : LineBundleClass X) :
    weightedEulerIntersectionNumber K H (LineBundleClass.pullback f L)
      (LineBundleClass.pullback f D) n = q * weightedEulerIntersectionNumber K H L D n := by
  rw [← S.sum_componentIntersection_eq_weightedEuler, ← T.sum_componentIntersection_eq_weightedEuler]
  simp only [h, Finset.mul_sum]

/-- The componentwise mixed lower bound gives the weighted lower bound. -/
theorem card_mul_weightedIntersection_le_of_components
    (s : ℕ) (Z V D : LineBundleClass X)
    (h : ∀ i, (s : ℤ) * S.componentIntersection i Z V ≤ S.componentIntersection i Z D) :
    (s : ℤ) * weightedEulerIntersectionNumber K H Z V n ≤
      weightedEulerIntersectionNumber K H Z D n := by
  rw [← S.sum_componentIntersection_eq_weightedEuler, ← S.sum_componentIntersection_eq_weightedEuler,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ h i

end PolarizedSurfaceComponents

#print axioms PolarizedSurfaceComponents.componentPairing_class
#print axioms PolarizedSurfaceComponents.sum_componentIntersection_eq_weightedEuler
#print axioms PolarizedSurfaceComponents.sum_componentPairing_class
#print axioms PolarizedSurfaceComponents.weightedEulerIntersectionNumber_pullback_of_component_comparison
#print axioms PolarizedSurfaceComponents.card_mul_weightedIntersection_le_of_components

end
end GonalityDensity
