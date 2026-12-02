import DensityCubeAbelianProjectivityNormSectionOverField
import DensityCubeAbelianProjectivityAlgClosed
import DensityCubeGroundFieldNormSlices
import DensityCubeAmpleProjectivity

/-! # Abelian projectivity from constancy of the line-bundle class on parameter slices -/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type u} [Field k] [Infinite k] (A : AbelianVariety k)
    (P : AbelianFiniteFlatParameter A)

local notation "B" => Spec (.of k)
local notation "V" => Spec (.of (Localization.Away P.denominator))
local notation "b" => Spec.algebraMap k (Localization.Away P.denominator)
local notation "f" => A.toOver.hom
local notation "T" => (pullback (b) (f) : Scheme)
local instance abelianInfiniteFieldProjectivityOver : A.toScheme.Over (Spec (.of k)) := ⟨A.toOver.hom⟩

/-- A sufficient condition for abelian projectivity is descent to the abelian variety of the
line-bundle class of a section defining the norm open for one nonempty affine open. -/
theorem isProjectiveOver_abelianVariety_of_groundField_normClass_descends
    {U : A.toScheme.Opens} (hU : IsAffineOpen U) (hne : (U : Set A.toScheme).Nonempty)
    (hDescent : ∀ (L : InvertibleSheaf (T)) (s : Γ(L.obj, ⊤)),
      L.obj.nonvanishingLocus s = abelianParameterNormOpen A P U →
        ∃ c : LineBundleClass A.toScheme,
          LineBundleClass.pullback (pullback.snd (b) (f)) c = LineBundleClass.mk L) :
    A.toScheme.IsProjectiveOver k := by
  let I := {v : B ⟶ V // v ≫ (b) = 𝟙 B}
  let a (i : I) : A.toScheme ⟶ T := productPointSlice (b) (f) i.val i.property
  obtain ⟨v₀, hv₀, -⟩ := exists_abelianParameterNormOpen_slice_mem_over_infinite (K := AlgebraicClosure k) A P hne A.isClosed_singleton_zeroPoint
  let i₀ : I := ⟨v₀, hv₀⟩
  obtain ⟨L, s, hs⟩ := exists_abelianParameter_section_nonvanishingLocus_eq_normOpen_over_field A P hU hne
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
    obtain ⟨v, hv, hmem⟩ := exists_abelianParameterNormOpen_slice_mem_over_infinite (K := AlgebraicClosure k) A P hne hx
    refine ⟨⟨v, hv⟩, ?_, ?_⟩
    · rw [hs]
      exact hmem
    · rw [hs]
      exact isAffineOpen_parameterSlice_preimage_normOpen_over_field (K := AlgebraicClosure k) A P hU v hv
  let M := (InvertibleSheaf.pullback (a i₀)).obj L
  have hM : (LineBundleClass.mk M).IsAmple := by
    simpa only [LineBundleClass.pullback_mk] using hAmple
  exact @isProjectiveOver_of_proper_of_ample k _ A.toScheme (f) inferInstance M hM


/-- Abelian varieties over an infinite field are projective for their given
structure morphism. The construction uses a line-bundle class over the
ground field and rational parameter slices after geometric base change. -/
theorem isProjectiveOver_abelianVariety_of_infinite
    [Infinite k] : @Scheme.IsProjectiveOver k _ A.toScheme ⟨A.toOver.hom⟩ := by
  obtain ⟨P⟩ := nonempty_abelianFiniteFlatParameter A
  obtain ⟨U,hU,hmem,_⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint A.toScheme ∈ (⊤ : A.toScheme.Opens) from trivial)
  exact isProjectiveOver_abelianVariety_of_groundField_normClass_descends A P hU ⟨_,hmem⟩
    (fun L _ _ => exists_pullback_lineBundleClass_abelianFiniteFlatParameter A P (.mk L))

#print axioms isProjectiveOver_abelianVariety_of_infinite

#print axioms isProjectiveOver_abelianVariety_of_groundField_normClass_descends

end
end GonalityDensity
