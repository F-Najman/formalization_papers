import DensityCubeAbelianProjectivityNormSection
import DensityCubeAmpleProjectivity

/-! # Abelian projectivity from constancy of the line-bundle class on parameter slices -/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type u} [Field k] [IsAlgClosed k] (A : AbelianVariety k)
    (P : AbelianFiniteFlatParameter A)

local notation "B" => Spec (.of k)
local notation "V" => Spec (.of (Localization.Away P.denominator))
local notation "b" => Spec.algebraMap k (Localization.Away P.denominator)
local notation "f" => A.toOver.hom
local notation "T" => (pullback (b) (f) : Scheme)
local instance abelianProjectivityOver : A.toScheme.Over (Spec (.of k)) := ⟨A.toOver.hom⟩

/-- A sufficient condition for abelian projectivity is descent to the abelian variety of the
line-bundle class of a section defining the norm open for one nonempty affine open. -/
theorem isProjectiveOver_abelianVariety_of_normClass_descends
    {U : A.toScheme.Opens} (hU : IsAffineOpen U) (hne : (U : Set A.toScheme).Nonempty)
    (hDescent : ∀ (L : InvertibleSheaf (T)) (s : Γ(L.obj, ⊤)),
      L.obj.nonvanishingLocus s = abelianParameterNormOpen A P U →
        ∃ c : LineBundleClass A.toScheme,
          LineBundleClass.pullback (pullback.snd (b) (f)) c = LineBundleClass.mk L) :
    A.toScheme.IsProjectiveOver k := by
  let I := {v : B ⟶ V // v ≫ (b) = 𝟙 B}
  let a (i : I) : A.toScheme ⟶ T := productPointSlice (b) (f) i.val i.property
  obtain ⟨v₀, hv₀, -⟩ := exists_abelianParameterNormOpen_slice_mem A P hne A.isClosed_singleton_zeroPoint
  let i₀ : I := ⟨v₀, hv₀⟩
  obtain ⟨L, s, hs⟩ := exists_abelianParameter_section_nonvanishingLocus_eq_normOpen A P hU hne
  obtain ⟨c, hc⟩ := hDescent L s hs
  have hClass (i : I) : LineBundleClass.pullback (a i) (LineBundleClass.mk L) = c := by
    rw [← hc, LineBundleClass.pullback_comp]
    change LineBundleClass.pullback
      (productPointSlice (b) (f) i.val i.property ≫ pullback.snd (b) (f)) c = c
    rw [productPointSlice_snd, LineBundleClass.pullback_id]
  have hAmple : (LineBundleClass.pullback (a i₀) (LineBundleClass.mk L)).IsAmple := by
    apply isAmple_pullback_of_affine_nonvanishing_family a i₀ L s
      (fun i ↦ (hClass i).trans (hClass i₀).symm)
    intro x hx
    obtain ⟨v, hv, hmem⟩ := exists_abelianParameterNormOpen_slice_mem A P hne hx
    refine ⟨⟨v, hv⟩, ?_, ?_⟩
    · rw [hs]
      exact hmem
    · rw [hs]
      exact isAffineOpen_parameterSlice_preimage_normOpen A P hU v hv
  let M := (InvertibleSheaf.pullback (a i₀)).obj L
  have hM : (LineBundleClass.mk M).IsAmple := by
    simpa only [LineBundleClass.pullback_mk] using hAmple
  exact @isProjectiveOver_of_proper_of_ample k _ A.toScheme (f) inferInstance M hM

#print axioms isProjectiveOver_abelianVariety_of_normClass_descends

end
end GonalityDensity
