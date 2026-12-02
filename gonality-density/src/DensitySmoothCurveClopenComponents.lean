import DensityCommonPolarizedCurveFlag
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Restrict
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.Topology.NoetherianSpace.IrreducibleComponents
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# The actual clopen components of a smooth projective curve
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open TauCeti TauCeti.AlgebraicGeometry
open scoped Function

namespace GonalityDensity

universe u

noncomputable section

open Scheme

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The irreducible components of a smooth projective scheme over an
algebraically closed field are a finite clopen partition by integral
projective schemes, smooth of the same relative dimension and geometrically
connected over the field. -/
theorem exists_finite_clopen_smooth_geometric_components
    {K : Type u} [Field K] [IsAlgClosed K] {B : Scheme.{u}}
    (c : B ⟶ Spec (.of K))
    (hproj : letI : B.Over (Spec (.of K)) := ⟨c⟩; B.IsProjectiveOver K)
    (n : ℕ) [SmoothOfRelativeDimension n c] :
    ∃ (J : Type u) (_ : Fintype J) (U : J → B.Opens),
      (⨆ j, U j = ⊤) ∧ Pairwise (Disjoint on U) ∧
      ∀ j, IsIntegral (U j).toScheme ∧
        GeometricallyConnected ((U j).ι ≫ c) ∧
        SmoothOfRelativeDimension n ((U j).ι ≫ c) ∧
        letI : (U j).toScheme.Over (Spec (.of K)) := ⟨(U j).ι ≫ c⟩
        (U j).toScheme.IsProjectiveOver K := by
  classical
  let : B.Over (Spec (.of K)) := ⟨c⟩
  let : B.IsProjectiveOver K := hproj
  have hpr : IsProper (B ↘ Spec (.of K)) := inferInstance
  have hp : IsProper c := hpr
  have hC : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace c
  have hSm : Smooth c := SmoothOfRelativeDimension.smooth n c
  have hN : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian c
  have hB : IsNoetherian B := ⟨⟩
  have hReg (x : B) : IsRegularLocalRing (B.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth c x
  have hDom (x : B) : IsDomain (B.presheaf.stalk x) := by infer_instance
  have hRd : IsReduced B := isReduced_of_isReduced_stalk B
  let J := irreducibleComponents B
  let F : Fintype J := NoetherianSpace.finite_irreducibleComponents.fintype
  have hOpen (j : J) : IsOpen j.val :=
    TauCeti.AlgebraicGeometry.isOpen_of_mem_irreducibleComponents_of_unique_minimalPrime_stalk
      (fun x ↦ by infer_instance : ∀ x : B, Unique (minimalPrimes (B.presheaf.stalk x))) j.property
  let U (j : J) : B.Opens := ⟨j.val, hOpen j⟩
  have hcover : ⨆ j, U j = ⊤ := by
    apply top_unique
    intro x _
    have hx : x ∈ ⋃₀ irreducibleComponents B := by rw [sUnion_irreducibleComponents]; trivial
    obtain ⟨Z, hZ, hxZ⟩ := Set.mem_sUnion.mp hx
    exact Opens.mem_iSup.mpr ⟨⟨Z, hZ⟩, hxZ⟩
  have hdisj : Pairwise (Disjoint on U) := by
    intro j k hjk
    apply disjoint_iff_inf_le.mpr
    intro x hx
    have hk : k.val = j.val :=
      TauCeti.eq_of_mem_irreducibleComponents_of_nonempty_inter_open j.property k.property
        (hOpen j) (Set.Subset.rfl) ⟨x, hx.2, hx.1⟩
    exact (hjk (Subtype.ext hk.symm)).elim
  refine ⟨J, F, U, hcover, hdisj, fun j ↦ ?_⟩
  let r := (U j).ι ≫ c
  let : (U j).toScheme.Over (Spec (.of K)) := ⟨r⟩
  have hj : IsClosedImmersion (U j).ι :=
    isClosedImmersion_ι_of_pairwiseDisjoint_iSup_eq_top U hcover hdisj j
  have hio : (U j).ι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have hPr : (U j).toScheme.IsProjectiveOver K :=
    Scheme.IsProjectiveOver.of_isClosedImmersion K (U j).ι
  have hIrr : IrreducibleSpace (U j).toScheme := Subtype.irreducibleSpace j.property.1
  have hInt : IsIntegral (U j).toScheme :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  have hRel : SmoothOfRelativeDimension n r := inferInstanceAs
    (SmoothOfRelativeDimension n ((U j).ι ≫ c))
  have hs : Smooth r := SmoothOfRelativeDimension.smooth n r
  have hjac : JacobsonSpace (U j).toScheme := LocallyOfFiniteType.jacobsonSpace r
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty : (Set.univ : Set (U j).toScheme).Nonempty) isClosed_univ.isLocallyClosed
  have hGeo : GeometricallyConnected r :=
    geometricallyConnected_of_section (pointOfClosedPoint_comp r x hx)
  exact ⟨hInt, hGeo, hRel, hPr⟩

end

end GonalityDensity

#print axioms GonalityDensity.exists_finite_clopen_smooth_geometric_components
