import DensityMordellLangAmpleAffineGenerators
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Products
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Ampleness of external products over an affine base

The simultaneous inverse image of affine opens in the factors is
their fibre product over the affine base. The tensor product of the
local generating powers has that inverse image as its nonvanishing
open.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The simultaneous inverse image of affine opens in a fibre product
over an affine scheme is affine. -/
theorem isAffineOpen_inf_preimages_of_isPullback
    {X Y Z S : Scheme.{u}} [IsAffine S]
    {p : X ⟶ Y} {q : X ⟶ Z} {f : Y ⟶ S} {g : Z ⟶ S} (h : IsPullback p q f g)
    {U : Y.Opens} {V : Z.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen (p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V) := by
  let W := p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V
  let a := p.resLE U W inf_le_left
  let b := q.resLE V W inf_le_right
  let f' := U.ι ≫ f
  let g' := V.ι ≫ g
  have ha : a ≫ U.ι = W.ι ≫ p := Scheme.Hom.resLE_comp_ι ..
  have hb : b ≫ V.ι = W.ι ≫ q := Scheme.Hom.resLE_comp_ι ..
  have hW : a ≫ f' = b ≫ g' := by
    change a ≫ U.ι ≫ f = b ≫ V.ι ≫ g
    rw [← Category.assoc, ha, Category.assoc, ← Category.assoc b, hb, Category.assoc, h.w]
  let c := PullbackCone.mk a b hW
  let r (C : PullbackCone f' g') : C.pt ⟶ X :=
    h.lift (C.fst ≫ U.ι) (C.snd ≫ V.ι) (by simpa only [Category.assoc, f', g'] using C.condition)
  have hp (C : PullbackCone f' g') : r C ≫ p = C.fst ≫ U.ι := h.lift_fst ..
  have hq (C : PullbackCone f' g') : r C ≫ q = C.snd ≫ V.ι := h.lift_snd ..
  have hr (C : PullbackCone f' g') : Set.range (r C) ⊆ Set.range W.ι := by
    rintro _ ⟨x, rfl⟩
    rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι]
    refine ⟨?_, ?_⟩
    · change p (r C x) ∈ U
      rw [← Scheme.Hom.comp_apply, hp, Scheme.Hom.comp_apply]
      exact (C.fst x).property
    · change q (r C x) ∈ V
      rw [← Scheme.Hom.comp_apply, hq, Scheme.Hom.comp_apply]
      exact (C.snd x).property
  let lift (C : PullbackCone f' g') := IsOpenImmersion.lift W.ι (r C) (hr C)
  have hLift (C : PullbackCone f' g') : lift C ≫ W.ι = r C :=
    IsOpenImmersion.lift_fac W.ι (r C) (hr C)
  have hL₁ (C : PullbackCone f' g') : lift C ≫ a = C.fst := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, ha, ← Category.assoc, hLift, hp]
  have hL₂ (C : PullbackCone f' g') : lift C ≫ b = C.snd := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, hb, ← Category.assoc, hLift, hq]
  have hPB : IsPullback a b f' g' := IsPullback.of_isLimit' ⟨hW⟩
    (PullbackCone.IsLimit.mk hW lift hL₁ hL₂ (fun C m h₁ h₂ => by
      apply (cancel_mono W.ι).mp
      apply h.hom_ext
      · rw [Category.assoc, ← ha, ← Category.assoc, h₁, Category.assoc, ← ha,
          ← Category.assoc, hL₁]
      · rw [Category.assoc, ← hb, ← Category.assoc, h₂, Category.assoc, ← hb,
          ← Category.assoc, hL₂]))
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  have : IsAffineHom g' := inferInstance
  exact IsAffine.of_isPullback hPB

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The external tensor product of two ample classes on a compact fibre product
over an affine scheme is ample. -/
theorem isAmple_external_of_isPullback
    {X Y Z S : Scheme.{u}} [IsAffine S] [CompactSpace X]
    {p : X ⟶ Y} {q : X ⟶ Z} {f : Y ⟶ S} {g : Z ⟶ S} (h : IsPullback p q f g)
    {A : LineBundleClass Y} {B : LineBundleClass Z} (hA : A.IsAmple) (hB : B.IsAmple) :
    (LineBundleClass.pullback p A * LineBundleClass.pullback q B).IsAmple := by
  refine ⟨inferInstance, fun x => ?_⟩
  obtain ⟨m, hm, F, hF, s, hs, hAffS⟩ := hA.exists_isAffineOpen_nonvanishingLocus (p x)
  obtain ⟨n, hn, G, hG, t, ht, hAffT⟩ := hB.exists_isAffineOpen_nonvanishingLocus (q x)
  let F' := TauCeti.tensorPow F n
  let G' := TauCeti.tensorPow G m
  let U := (InvertibleSheaf.pullback p).obj F'
  let V := (InvertibleSheaf.pullback q).obj G'
  let u : Γ(U.obj, ⊤) := p.pullbackSections F'.obj ⊤ (linePowerSection F s n)
  let v : Γ(V.obj, ⊤) := q.pullbackSections G'.obj ⊤ (linePowerSection G t m)
  let W := U ⊗ V
  let w : Γ(W.obj, ⊤) := Scheme.Modules.tmulRight U.obj v u
  have hLoc : W.obj.nonvanishingLocus w =
      (p ⁻¹ᵁ F.obj.nonvanishingLocus s) ⊓ (q ⁻¹ᵁ G.obj.nonvanishingLocus t) := by
    change (U.obj ⊗ V.obj).nonvanishingLocus (Scheme.Modules.tmulRight U.obj v u) = _
    rw [nonvanishingLocus_tmulRight]
    have hu : U.obj.nonvanishingLocus u =
        p ⁻¹ᵁ (TauCeti.tensorPow F n).obj.nonvanishingLocus (U := (⊤ : Y.Opens)) (linePowerSection F s n) :=
      p.nonvanishingLocus_pullbackSections (linePowerSection F s n)
    have hv : V.obj.nonvanishingLocus v =
        q ⁻¹ᵁ (TauCeti.tensorPow G m).obj.nonvanishingLocus (U := (⊤ : Z.Opens)) (linePowerSection G t m) :=
      q.nonvanishingLocus_pullbackSections (linePowerSection G t m)
    rw [hu, hv, nonvanishingLocus_linePowerSection F s hn, nonvanishingLocus_linePowerSection G t hm]
  refine ⟨m * n, Nat.mul_pos hm hn, W, ?_, w, hLoc.symm ▸ ⟨hs, ht⟩,
    hLoc.symm ▸ isAffineOpen_inf_preimages_of_isPullback h hAffS hAffT⟩
  simp only [W, U, V, F', G', LineBundleClass.mk_tensorObj, ← LineBundleClass.pullback_mk,
    LineBundleClass.mk_tensorPow, hF, hG, ← pow_mul, LineBundleClass.pullback_pow, mul_pow]
  rw [mul_comm n m]

end
end GonalityDensity

#print axioms GonalityDensity.isAffineOpen_inf_preimages_of_isPullback
#print axioms GonalityDensity.isAmple_external_of_isPullback
