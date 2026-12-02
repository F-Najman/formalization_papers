import DensityProductSecondFiber
import TauCeti.AlgebraicGeometry.LineBundle.Ample

/-! # External products of ample line bundles -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open Scheme MonoidalCategory

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k] {C B : Scheme.{u}}
  (c : C ⟶ Spec (.of k)) (b : B ⟶ Spec (.of k))

local notation "X" => (pullback c b : Scheme)
local notation "p" => pullback.fst c b
local notation "q" => pullback.snd c b

/-- A rectangle of two affine opens is affine on the product over a field. -/
theorem isAffineOpen_product_rectangle {U : C.Opens} {V : B.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen (p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V) := by
  let Y := pullback p U.ι
  let j : Y ⟶ X := pullback.fst p U.ι
  let r : Y ⟶ U.toScheme := pullback.snd p U.ι
  let H := (IsPullback.of_hasPullback p U.ι).flip.paste_vert
    (IsPullback.of_hasPullback c b)
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (pullback.fst p U.ι))
  have : IsAffine U.toScheme := hU
  have : IsAffineHom (U.ι ≫ c) := isAffineHom_of_isAffine _
  have : IsAffineHom (j ≫ q) := MorphismProperty.of_isPullback H inferInstance
  have hj : j.opensRange = p ⁻¹ᵁ U := by simp [j, Scheme.Hom.opensRange_pullbackFst]
  have h := (hV.preimage (j ≫ q)).image_of_isOpenImmersion j
  rwa [Scheme.Hom.comp_preimage, j.image_preimage_eq_opensRange_inf, hj] at h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- The exterior tensor product of two ample classes is ample on the product. -/
theorem isAmple_external_product [CompactSpace X]
    {A : LineBundleClass C} {D : LineBundleClass B} (hA : A.IsAmple) (hD : D.IsAmple) :
    (LineBundleClass.pullback p A * LineBundleClass.pullback q D).IsAmple where
  compactSpace := inferInstance
  exists_isAffineOpen_nonvanishingLocus z := by
    obtain ⟨n, hn, L, hL, l, hzl, hUl⟩ := hA.exists_isAffineOpen_nonvanishingLocus (p z)
    obtain ⟨m, hm, M, hM, s, hzs, hVs⟩ := hD.exists_isAffineOpen_nonvanishingLocus (q z)
    obtain ⟨L', hL'⟩ := LineBundleClass.mk_surjective (A ^ (n * m))
    obtain ⟨l', hl'⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow hm
      (by rw [hL', hL, ← pow_mul]) l
    obtain ⟨M', hM'⟩ := LineBundleClass.mk_surjective (D ^ (n * m))
    obtain ⟨s', hs'⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow hn
      (by rw [hM', hM, ← pow_mul, mul_comm m]) s
    let E := (InvertibleSheaf.pullback p).obj L'
    let F := (InvertibleSheaf.pullback q).obj M'
    let l'' : Γ(E.obj, ⊤) := (p).pullbackSectionsLE L'.obj ⊤ ⊤ (by simp) l'
    let s'' : Γ(F.obj, ⊤) := (q).pullbackSectionsLE M'.obj ⊤ ⊤ (by simp) s'
    let t : Γ((E ⊗ F).obj, ⊤) := Scheme.Modules.tmulRight E.obj s'' l''
    have hloc :
        (E ⊗ F).obj.nonvanishingLocus t =
          p ⁻¹ᵁ L.obj.nonvanishingLocus l ⊓ q ⁻¹ᵁ M.obj.nonvanishingLocus s := by
      refine (Scheme.Modules.nonvanishingLocus_tmulRight l'' s'').trans ?_
      change ((Scheme.Modules.pullback p).obj L'.obj).nonvanishingLocus
        ((p).pullbackSectionsLE L'.obj ⊤ ⊤ _ l') ⊓
        ((Scheme.Modules.pullback q).obj M'.obj).nonvanishingLocus
          ((q).pullbackSectionsLE M'.obj ⊤ ⊤ _ s') = _
      rw [(p).nonvanishingLocus_pullbackSectionsLE, (q).nonvanishingLocus_pullbackSectionsLE,
        top_inf_eq, top_inf_eq, hl', hs']
    refine ⟨n * m, Nat.mul_pos hn hm, E ⊗ F, ?_, t, hloc ▸ ⟨hzl, hzs⟩, ?_⟩
    · rw [LineBundleClass.mk_tensorObj, mul_pow]
      simp only [E, F, ← LineBundleClass.pullback_mk, hL', hM', LineBundleClass.pullback_pow]
    · rw [hloc]
      exact isAffineOpen_product_rectangle c b hUl hVs

#print axioms isAmple_external_product

end
end GonalityDensity

