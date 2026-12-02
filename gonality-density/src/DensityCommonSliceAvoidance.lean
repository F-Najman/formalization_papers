import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import Mathlib.Algebra.Module.Submodule.Union
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.Topology.KrullDimension.ClosedCover

/-!
# Simultaneous finite avoidance for linear systems

Over an infinite field, a globally generated line bundle has a section which
does not vanish at any point of a specified finite set. Generic points of a
finite family of closed subsets can all be included in that set.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace Topology
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

universe u v

noncomputable section

open Scheme

variable {K : Type u} [Field K] [infK : Infinite K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  (L : InvertibleSheaf X)

private def lineBundleResidueEvaluation (x : X) :
    Γ(L.obj, ⊤) →ₗ[K] X.residueField x := by
  let e := (Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible L.obj x).some
  let x' : (⊤ : X.Opens) := ⟨x, trivial⟩
  letI : Module Γ(X, (⊤ : X.Opens)) (L.obj.presheaf.stalk x) :=
    L.obj.moduleSectionStalk x'
  letI : Algebra K Γ(X, (⊤ : X.Opens)) :=
    ((X.baseRingToStructurePresheaf K).app (op ⊤)).hom.toAlgebra
  haveI : IsScalarTower K Γ(X, (⊤ : X.Opens)) Γ(L.obj, ⊤) :=
    IsScalarTower.of_algebraMap_smul fun r s ↦
      (Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul K X L.obj r s).symm
  haveI : IsScalarTower K Γ(X, (⊤ : X.Opens)) (L.obj.presheaf.stalk x) :=
    L.obj.isScalarTower_base_section_moduleStalk K x'
  let r : X.presheaf.stalk x →ₗ[K] X.residueField x :=
    ((Algebra.linearMap (X.presheaf.stalk x) (X.residueField x))).restrictScalars K
  exact r ∘ₗ e.symm.restrictScalars K ∘ₗ (L.obj.germₗ x').restrictScalars K

omit infK in
private theorem lineBundleResidueEvaluation_ne_zero_iff (x : X) (s : Γ(L.obj, ⊤)) :
    lineBundleResidueEvaluation (K := K) L x s ≠ 0 ↔ x ∈ L.obj.nonvanishingLocus s := by
  let e := (Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible L.obj x).some
  let v := L.obj.presheaf.germ ⊤ x trivial s
  change (algebraMap (X.presheaf.stalk x) (X.residueField x)) (e.symm v) ≠ 0 ↔ _
  change IsLocalRing.residue (X.presheaf.stalk x) (e.symm v) ≠ 0 ↔ _
  rw [IsLocalRing.residue_ne_zero_iff_isUnit,
    Scheme.Modules.mem_nonvanishingLocus_iff_of_mem (M := L.obj) (Opens.mem_top x)]
  change IsUnit (e.symm v) ↔ Submodule.span (X.presheaf.stalk x) {v} = ⊤
  have htop : Submodule.map e.symm.toLinearMap ⊤ = ⊤ :=
    (Submodule.map_top _).trans (LinearMap.range_eq_top_of_surjective _ e.symm.surjective)
  calc
    IsUnit (e.symm v) ↔ Submodule.span (X.presheaf.stalk x) {e.symm v} = ⊤ :=
      Ideal.span_singleton_eq_top.symm
    _ ↔ Submodule.span (X.presheaf.stalk x) {v} = ⊤ := by
      have h := (Submodule.map_injective_of_injective e.symm.injective).eq_iff
        (a := Submodule.span (X.presheaf.stalk x) {v}) (b := ⊤)
      simpa only [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, htop] using h

include infK in
/-- A section of a globally generated line bundle can avoid any finite set
of scheme points, including nonclosed generic points. -/
theorem exists_section_nonvanishing_at_finite_points
    (hL : L.IsGloballyGenerated) {ι : Type v} [Finite ι] (x : ι → X) :
    ∃ s : Γ(L.obj, ⊤), ∀ i, x i ∈ L.obj.nonvanishingLocus s := by
  let P (i : ι) := LinearMap.ker (lineBundleResidueEvaluation (K := K) L (x i))
  have hP (i : ι) : P i ≠ ⊤ := by
    obtain ⟨s, hs⟩ := hL (x i)
    have he := (lineBundleResidueEvaluation_ne_zero_iff (K := K) L (x i) s).mpr hs
    intro htop
    apply he
    exact (LinearMap.mem_ker).mp (show s ∈ P i by simp [htop])
  obtain ⟨s, hs⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hP
  exact ⟨s, fun i ↦ (lineBundleResidueEvaluation_ne_zero_iff (K := K) L (x i) s).mp (hs i)⟩


include infK in
/-- One cut lowers dimension on each nonempty member of a finite collection of
closed subsets. The subsets may be agreement loci, supports or intersections. -/
theorem exists_section_simultaneous_dimension_drop
    [NoetherianSpace X] (hL : L.IsGloballyGenerated)
    {ι : Type v} [Finite ι] (Z : ι → Set X) (hZ : ∀ i, IsClosed (Z i))
    (hdim : ∀ i, topologicalKrullDim (Z i) ≠ ⊤) :
    ∃ s : Γ(L.obj, ⊤), ∀ i, Nonempty (Z i) →
      topologicalKrullDim
        ↥(((Subtype.val : Z i → X) ⁻¹' (L.obj.nonvanishingLocus s : Set X))ᶜ) <
        topologicalKrullDim (Z i) := by
  classical
  let S : Set X := ⋃ i, Subtype.val '' genericPoints (Z i)
  have hS : S.Finite := Set.finite_iUnion fun i ↦ by
    have : QuasiSober (Z i) := (hZ i).isClosedEmbedding_subtypeVal.quasiSober
    exact (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).image _
  let := hS.fintype
  obtain ⟨s, hs⟩ :=
    exists_section_nonvanishing_at_finite_points (K := K) L hL (Subtype.val : S → X)
  refine ⟨s, fun i hne ↦ ?_⟩
  let := hne
  have : QuasiSober (Z i) := (hZ i).isClosedEmbedding_subtypeVal.quasiSober
  let U : Set (Z i) := Subtype.val ⁻¹' (L.obj.nonvanishingLocus s : Set X)
  have hU : IsOpen U := (L.obj.nonvanishingLocus s).isOpen.preimage continuous_subtypeVal
  have hDense : Dense U := (dense_iff_closure_eq.mpr genericPoints.closure).mono fun x hx ↦
    hs ⟨x.val, Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩⟩
  exact hU.topologicalKrullDim_compl_lt hDense (hdim i)

end

end GonalityDensity

#print axioms GonalityDensity.exists_section_nonvanishing_at_finite_points

#print axioms GonalityDensity.exists_section_simultaneous_dimension_drop
