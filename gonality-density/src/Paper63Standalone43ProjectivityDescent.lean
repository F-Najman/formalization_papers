import Paper63Standalone43Projectivity
import Paper63Standalone43ProjectivityCoordinates
import DensityCubeAffineOpenFieldDescent
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange

/-! # Descent of abelian projectivity from a geometrically ample line bundle -/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules GonalityDensity

namespace Paper63

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem isScalarTower_baseRing_sections_top
    (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))] (M : X.Modules) :
    let : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
    IsScalarTower R Γ(X, ⊤) Γ(M, ⊤) := by
  let : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  exact IsScalarTower.of_algebraMap_smul fun r s ↦
    (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul R X M r s).symm

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]

local notation "r" => Spec.algebraMap k K
local notation "Y" => pullback f r
local notation "p" => pullback.fst f r
local notation "g" => pullback.snd f r

/-- Ampleness of a line bundle on a proper scheme descends along extension
of the ground field. -/
theorem isAmple_of_isAmple_field_pullback (L : InvertibleSheaf X)
    (hL : (LineBundleClass.pullback p (LineBundleClass.mk L)).IsAmple) :
    (LineBundleClass.mk L).IsAmple := by
  let LK := (InvertibleSheaf.pullback p).obj L
  have hLK : (LineBundleClass.mk LK).IsAmple := by
    simpa only [LK, LineBundleClass.pullback_mk] using hL
  let : X.Over (Spec (.of k)) := ⟨f⟩
  let : (Y : Scheme).Over (Spec (.of K)) := ⟨g⟩
  have hH : IsPullback p ((Y : Scheme) ↘ Spec (.of K)) (X ↘ Spec (.of k)) r :=
    IsPullback.of_hasPullback f r
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨n, hn, hCover, hAffine⟩ := exists_tensorPower_affine_nonvanishing_cover g LK hLK
  let P := TauCeti.tensorPow L n
  let M := P.obj
  let N := (Scheme.Modules.pullback p).obj M
  let : SheafOfModules.isInvertible X M := P.property
  let : SheafOfModules.isInvertible Y N := ((InvertibleSheaf.pullback p).obj P).property
  let : M.IsQuasicoherent := P.isQuasicoherent_obj
  let E₁ := (InvertibleSheaf.nonempty_pullback_tensorPow_iso p L n).some
  let E : N ≅ TauCeti.tensorPow LK.obj n :=
    E₁ ≪≫ eqToIso (InvertibleSheaf.tensorPow_obj LK n)
  let W := p ⁻¹ᵁ (⊤ : X.Opens)
  let : Algebra k Γ(X, ⊤) :=
    ((X.baseRingToStructurePresheaf k).app (op ⊤)).hom.toAlgebra
  let : Algebra K Γ((Y : Scheme), W) :=
    (((Y : Scheme).baseRingToStructurePresheaf K).app (op W)).hom.toAlgebra
  let : Module K Γ(N, W) := by
    change Module K Γ(N, ⊤)
    infer_instance
  let : Module k Γ(N, W) := Module.compHom _ (algebraMap k K)
  have : IsScalarTower k K Γ(N, W) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower k Γ(X, ⊤) Γ(M, ⊤) := isScalarTower_baseRing_sections_top k X M
  have : IsScalarTower K Γ((Y : Scheme), W) Γ(N, W) :=
    isScalarTower_baseRing_sections_top K Y N
  let α : Γ(M, ⊤) →ₗ[k] Γ(N, W) := (p).pullbackSectionsBaseLinear (R := k) (S := K) M ⊤ hH.toCommSq
  have hα : IsBaseChange K α := by
    exact @Scheme.Hom.isBaseChange_pullbackSections_of_isQuasiSeparated
      k K _ _ _ X Y _ _ (p) M P.isQuasicoherent_obj hH _ ⊤
      (by simpa using (isCompact_univ : IsCompact (Set.univ : Set X)))
      (by simpa using (isQuasiSeparated_univ : IsQuasiSeparated (Set.univ : Set X)))
      _ _ _ _ _ _
  have hp : Surjective p := by
    have hr : Surjective r :=
      ⟨fun x ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
    exact MorphismProperty.pullback_fst f r hr
  refine ⟨inferInstance, fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := hp.surj x
  have hyW : y ∈ W := by change y ∈ p ⁻¹ᵁ ⊤; simp
  obtain ⟨t, ht⟩ := hCover y
  let t' : Γ(N, W) := E.symm.hom.app W t
  have ht' : y ∈ N.nonvanishingLocus t' := by
    change y ∈ N.nonvanishingLocus (E.symm.hom.app W t)
    rw [Scheme.Modules.nonvanishingLocus_hom_app E.symm]
    exact ht
  have hs : ∃ s : Γ(M, ⊤), y ∈ N.nonvanishingLocus (α s) := by
    by_contra! h
    let ev := ((Y : Scheme).fromSpecResidueField y).pullbackSectionsLE N W ⊤
      (Scheme.fromSpecResidueField_preimage_eq_top y hyW).ge
    let J : Submodule K Γ(N, W) :=
      { carrier := {s | ev s = 0}
        zero_mem' := map_zero ev
        add_mem' := fun {a b} ha hb ↦ (map_add ev a b).trans (by rw [ha, hb, add_zero])
        smul_mem' := fun a b hb ↦ by
          change ev (a • b) = 0
          rw [← IsScalarTower.algebraMap_smul Γ((Y : Scheme), W) a b, map_smulₛₗ, hb, smul_zero] }
    have hJ : Submodule.span K (Set.range α) ≤ J := Submodule.span_le.mpr (by
      rintro s ⟨z, rfl⟩
      change ev (α z) = 0
      by_contra hz
      exact h z ((mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ hyW).mpr hz))
    have hj : t' ∈ J := hJ (by rw [hα.span_range_eq_top]; trivial)
    exact ((mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ hyW).mp ht') hj
  obtain ⟨s, hs⟩ := hs
  have hpN (s : Γ(M, ⊤)) :
      N.nonvanishingLocus (α s) =
        p ⁻¹ᵁ (@Scheme.Modules.nonvanishingLocus X M P.property ⊤ s) :=
    @Scheme.Hom.nonvanishingLocus_pullbackSections X M P.property Y (p) ⊤ s
  refine ⟨n, hn, P, LineBundleClass.mk_tensorPow L n, s, ?_, ?_⟩
  · rw [hpN] at hs
    simpa only [Scheme.Hom.mem_preimage, hy] using hs
  · apply isAffineOpen_of_field_baseChange_preimage (K := K) f
    rw [← hpN s, ← Scheme.Modules.nonvanishingLocus_hom_app E (α s)]
    exact hAffine _

/-- Every abelian variety is projective for its original structure morphism.
The proof also applies in finite characteristic over finite fields. -/
theorem isProjectiveOver_abelianVariety (A : AbelianVariety k) :
    @Scheme.IsProjectiveOver k _ A.toScheme ⟨A.toOver.hom⟩ := by
  let K := AlgebraicClosure k
  obtain ⟨C, hC⟩ := exists_geometrically_ample_abelian_line (K := K) A
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective C
  have hL := isAmple_of_isAmple_field_pullback (K := K) A.toOver.hom L hC
  exact isProjectiveOver_of_proper_of_ample L hL

#print axioms isAmple_of_isAmple_field_pullback
#print axioms isProjectiveOver_abelianVariety

end
end Paper63
