import DensityDisconnectedProjection
import DensitySliceProjective
import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism

/-!
# Weighted Frobenius scaling on a disconnected common slice

The relative Frobenius takes a smooth curve section to its scalar conjugate.
The two flags have the same polarization because it descends to the finite
field, so the projection formula scales the same weighted pairing.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

open Scheme

variable {k K : Type u} [Field k] [Field K] [IsAlgClosed K] {C A B : Scheme.{u}}
  (a : A ⟶ Spec (.of k)) (g : Spec (.of K) ⟶ Spec (.of k))
  (b : B ⟶ Spec (.of K)) (i : B ⟶ pullback a g) (hi : i ≫ pullback.snd a g = b)
  (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) (he : Nat.card k = p ^ e)
  (c : C ⟶ Spec (.of K))

local notation "σ" => (Scheme.iterateFrobenius (Spec (CommRingCat.of K)) p
  (natCast_eq_zero_of_hom g (natCast_spec_eq_zero (CommRingCat.of k))) e)
local notation "b'" => (pullback.snd b σ)
local notation "Xₛ" => (pullback c (pullback.snd a g) : Scheme)
local notation "Yₛ" => (pullback c b : Scheme)
local notation "Tₛ" => (pullback c b' : Scheme)
local notation "xstr" => (pullback.fst c (pullback.snd a g) ≫ c)

omit [IsAlgClosed K] in
private theorem productRelativeFrobeniusCurve_isUniversalHomeomorphism
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c) :
    IsUniversalHomeomorphism (productRelativeFrobeniusCurve g b p e c τ hτ) := by
  let F := b.iterateRelativeFrobenius p
    (natCast_eq_zero_of_hom g (natCast_spec_eq_zero (CommRingCat.of k))) e
  have hF : F ≫ b' = b := by simp [F]
  have hc : IsPullback c τ (𝟙 (Spec (.of K))) c := IsPullback.of_vert_isIso ⟨by simp [hτ]⟩
  have hswap := IsPullback.pullback_map_fst (pX := b') (pY := c)
    (pX' := b) (pY' := c) (iX := F) (by simpa using hF.symm) hc
  have hpb : IsPullback (productRelativeFrobeniusCurve g b p e c τ hτ)
      (pullback.snd c b) (pullback.snd c b') F := by
    refine hswap.of_iso (pullbackSymmetry b c) (pullbackSymmetry b' c)
      (.refl _) (.refl _) ?_ (by simp) (by simp) (by simp)
    apply pullback.hom_ext <;> simp [productRelativeFrobeniusCurve, F]
  have h : IsUniversalHomeomorphism F := inferInstanceAs
    (IsUniversalHomeomorphism (b.iterateRelativeFrobenius p
      (natCast_eq_zero_of_hom g (natCast_spec_eq_zero (CommRingCat.of k))) e))
  exact MorphismProperty.of_isPullback hpb.flip h

set_option backward.isDefEq.respectTransparency false in
include hi in
/-- The twisted (q)-power Frobenius scales the weighted Euler intersection
by (q) on a common smooth curve section of a descended polarization,
allowing any finite number of connected components of the section. -/
theorem weightedEulerIntersectionNumber_twisted_qPowerFrobenius_on_smooth_slice
    [CharP K p] [SmoothOfRelativeDimension 1 b] [SmoothOfRelativeDimension 1 c]
    (hC : letI : C.Over (Spec (.of K)) := ⟨c⟩; C.IsProjectiveOver K)
    (hB : letI : B.Over (Spec (.of K)) := ⟨b⟩; B.IsProjectiveOver K)
    (H : LineBundleClass A) (n : ℕ)
    (flag : HasPolarizedCartierFlag (LineBundleClass.pullback (pullback.fst a g) H) i n)
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c)
    (hproj : letI : (Xₛ).Over (Spec (.of K)) := ⟨xstr⟩; (Xₛ).IsProjectiveOver K)
    (L D : LineBundleClass Xₛ) :
    letI : (Xₛ).Over (Spec (.of K)) := ⟨xstr⟩
    letI : (Xₛ).IsProjectiveOver K := hproj
    let P := LineBundleClass.pullback (pullback.snd c (pullback.snd a g) ≫ pullback.fst a g) H
    let f := twistedProductEndomorphism c (pullback.snd a g) τ (geometricQPowerFrobenius a g e he)
      hτ (geometricQPowerFrobenius_snd a g e he)
    weightedEulerIntersectionNumber K P (LineBundleClass.pullback f L)
      (LineBundleClass.pullback f D) n =
      (Nat.card k : ℤ) * weightedEulerIntersectionNumber K P L D n := by
  let : (Xₛ).Over (Spec (.of K)) := ⟨xstr⟩
  let : (Xₛ).IsProjectiveOver K := hproj
  let : C.Over (Spec (.of K)) := ⟨c⟩
  let : B.Over (Spec (.of K)) := ⟨b⟩
  let : (pullback b σ : Scheme).Over (Spec (.of K)) := ⟨b'⟩
  let : (Yₛ).Over (Spec (.of K)) := ⟨pullback.fst c b ≫ c⟩
  let : (Tₛ).Over (Spec (.of K)) := ⟨pullback.fst c b' ≫ c⟩
  have : C.IsProjectiveOver K := hC
  have : B.IsProjectiveOver K := hB
  have : (pullback b σ : Scheme).IsProjectiveOver K := isProjectiveOver_scalar_twist σ
  have : (Yₛ).IsProjectiveOver K := isProjectiveOver_product (R := K) (X := C) (Y := B)
  have : (Tₛ).IsProjectiveOver K :=
    isProjectiveOver_product (R := K) (X := C) (Y := pullback b σ)
  have : Flat c := inferInstance
  have : SmoothOfRelativeDimension 2 (Yₛ ↘ Spec (.of K)) :=
    AlgebraicGeometry.smoothOfRelativeDimension_comp 1 1 (pullback.fst c b) c
  have : Smooth (Yₛ ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 2 _
  have : SmoothOfRelativeDimension 2 (Tₛ ↘ Spec (.of K)) :=
    AlgebraicGeometry.smoothOfRelativeDimension_comp 1 1 (pullback.fst c b') c
  have hY : topologicalKrullDim Yₛ ≤ 2 :=
    (relativeDimensionLE_iff_of_field (Yₛ ↘ Spec (.of K))).mp inferInstance
  have hT : topologicalKrullDim Tₛ ≤ 2 :=
    (relativeDimensionLE_iff_of_field (Tₛ ↘ Spec (.of K))).mp inferInstance
  let π := pullback.snd c (pullback.snd a g)
  let Hₐ := LineBundleClass.pullback (pullback.fst a g) H
  let P := LineBundleClass.pullback π Hₐ
  let f := twistedProductEndomorphism c (pullback.snd a g) τ (geometricQPowerFrobenius a g e he)
    hτ (geometricQPowerFrobenius_snd a g e he)
  let v := productRelativeFrobeniusCurve g b p e c τ hτ
  let jY := productGeometricCurveSection a g b i hi c
  let iT := frobeniusConjugateCurveSection a g b i hi p e he
  let hiT := frobeniusConjugateCurveSection_snd a g b i hi p e he
  let jT := productGeometricCurveSection a g b' iT hiT c
  let ρ := geometricFrobeniusScalars a g p e he
  have : Flat π := inferInstanceAs (Flat (pullback.snd c (pullback.snd a g)))
  have hFlagY : HasPolarizedCartierFlag P jY n :=
    flag.baseChange π (isPullback_productGeometricCurveSection a g b i hi c).flip
  have : Flat ρ := flat_geometricFrobeniusScalars a g p e he
  have hFlagT₀ : HasPolarizedCartierFlag Hₐ iT n := by
    have ht := flag.baseChange ρ (isPullback_frobeniusConjugateCurveSection a g b i hi p e he).flip
    simpa only [ρ, Hₐ, LineBundleClass.pullback_comp, geometricFrobeniusScalars_fst] using ht
  have hFlagT : HasPolarizedCartierFlag P jT n :=
    hFlagT₀.baseChange π (isPullback_productGeometricCurveSection a g _ iT hiT c).flip
  have : jY.IsOver (Spec (.of K)) := ⟨by
    change jY ≫ xstr = pullback.fst c b ≫ c
    simp [jY, productGeometricCurveSection]⟩
  have : jT.IsOver (Spec (.of K)) := ⟨by
    change jT ≫ xstr = pullback.fst c b' ≫ c
    simp [jT, productGeometricCurveSection]⟩
  have : v.IsOver (Spec (.of K)) := ⟨by
    change v ≫ pullback.fst c b' ≫ c = pullback.fst c b ≫ c
    simp [v, productRelativeFrobeniusCurve, hτ]⟩
  obtain ⟨hFin, hFlat, hRank⟩ := productRelativeFrobeniusCurve_finite_flat_rank g b p e he c τ hτ
  have : IsUniversalHomeomorphism v := productRelativeFrobeniusCurve_isUniversalHomeomorphism g b p e c τ hτ
  have hcomm : jY ≫ f = v ≫ jT :=
    productGeometricCurveSection_frobenius_conjugate a g b i hi p e he c τ hτ
  simpa only [P, Hₐ, π, LineBundleClass.pullback_comp] using
    weightedEulerIntersectionNumber_pullback_of_smooth_sections hFlagY hFlagT hY hT
      f v hRank hcomm L D

omit [IsAlgClosed K] in
/-- If the polarization is the class of an effective Cartier divisor on the
finite-field parameter, its pullback along the twisted Frobenius is its
(q)-th power. -/
theorem lineBundleClass_pullback_twisted_qPowerFrobenius_cartier
    {I : A.IdealSheafData} (hI : I.IsEffectiveCartier)
    (τ : C ⟶ C) (hτ : τ ≫ c = c) :
    let H := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
    let P := LineBundleClass.pullback (pullback.snd c (pullback.snd a g) ≫ pullback.fst a g) H
    let f := twistedProductEndomorphism c (pullback.snd a g) τ (geometricQPowerFrobenius a g e he)
      hτ (geometricQPowerFrobenius_snd a g e he)
    LineBundleClass.pullback f P = P ^ Nat.card k := by
  dsimp only
  let π := pullback.snd c (pullback.snd a g)
  let β := pullback.fst a g
  let F := geometricQPowerFrobenius a g e he
  let f := twistedProductEndomorphism c (pullback.snd a g) τ F hτ
    (geometricQPowerFrobenius_snd a g e he)
  let H := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
  have hπ : f ≫ π = π ≫ F := by simp [f, π, twistedProductEndomorphism]
  have hβ : F ≫ β = β ≫ qPowerFrobenius k a e he :=
    (isPullback_geometricQPowerFrobenius a g e he).w
  have hComm : f ≫ (π ≫ β) = (π ≫ β) ≫ qPowerFrobenius k a e he := by
    rw [← Category.assoc f π β, hπ, Category.assoc, hβ, Category.assoc]
  have hH : LineBundleClass.pullback (qPowerFrobenius k a e he) H = H ^ Nat.card k := by
    dsimp only [H]
    rw [qPowerFrobenius_eq_iterated, LineBundleClass.pullback_inv,
      lineBundleClass_pullback_iterateFrobenius, inv_pow, he]
  rw [LineBundleClass.pullback_comp, hComm, ← LineBundleClass.pullback_comp, hH,
    LineBundleClass.pullback_pow]

#print axioms weightedEulerIntersectionNumber_twisted_qPowerFrobenius_on_smooth_slice
#print axioms lineBundleClass_pullback_twisted_qPowerFrobenius_cartier

end
end GonalityDensity
