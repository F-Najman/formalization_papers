import DensityMordellLangSectionRankRatioRay
import DensityMordellLangActualDyadicAuxiliarySection
import DensityMordellLangAmpleCubicalPolarization

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open Finset
open scoped BigOperators MonObj

namespace GonalityDensity

universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "B" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The arithmetic polarization uses the actual rank ray, including
the frame-count multiplier and freely prescribed multiples and
factorwise Serre thresholds for the numerator line. -/
theorem exists_actualNativeRankRay (D : AbelianProjectiveHeightData J)
    {n N : ℕ} (hn : 0 < n) (idx : Fin (N+2) ≃ D.index)
    (dimensions : Fin (n+1) → ℕ) (hDimPos : 0 < ∑ i, dimensions i)
    (β : Fin (n+1) → ℝ) (hβ : ∀ i, 0 ≤ β i) :
    let a := ∑ i, dimensions i
    let T := (2:ℝ)^a * ∏ i, β i
    let ε := min 1 (1/(4*(a.factorial:ℝ)*((a:ℝ)*T*2^(a-1)+1)))
    let R := ((N+2)^n : ℕ) * (((4:ℝ)^a * ∏ i, (β i+1))*(8*(a.factorial:ℝ)))
    0 < ε ∧ 0 ≤ R ∧
    ∀ (X : Fin (n+1) → Over B)
      (e : ∀ i, X i ⟶ J.toOver) [∀ i, IsClosedImmersion (e i).left]
      (hG : ∀ i, GeometricallyIntegral (X i).hom)
      (hd : ∀ i, topologicalKrullDim (X i).left = (dimensions i : WithBot ℕ∞)),
    let c := LineBundleClass.pullback D.embedding (LineBundleClass.mk (polynomialProjectiveTwist k D.index 1))
    (∀ i, HasFactorEulerDegreeBound (X i) (LineBundleClass.pullback (e i).left c) (dimensions i) (β i)) →
    (let f := (weightedAbelianDifference e (fun _ => 1)).left
      ∃ V : f.image.Opens, (V : Set f.image).Nonempty ∧ IsFinite (f.toImage ∣_ V) ∧ Surjective (f.toImage ∣_ V)) →
    let Y := (∏ᶜ X).left
    letI : Y.Over B := ⟨(∏ᶜ X).hom⟩
    let j := D.embedding ≫ polynomialProjToFinLinear (k := k) idx
    ∀ (w : Fin (n+1) → ℕ) (_ : ∀ i, 0 < w i) (d p₀ z : ℕ) (_ : 0 < d) (_ : 0 < p₀)
      (z₀ : Fin (n+1) → ℕ),
      ∃ p t : ℕ, 0 < p ∧ p₀ ∣ p ∧ z ≤ d*p ∧ ε/2*((d*p : ℕ):ℝ) ≤ t ∧ t ≤ d*p ∧
        (∀ i, z₀ i ≤ weightedAuxiliaryMultidegree w (d*p) t i) ∧
        let s := d*p
        let aux := LineBundleClass.pullback (weightedAbelianDifference e w).left
          (differenceTargetClass (n := n) c) ^ s / weightedFactorClass e w c ^ t
        let E := weightedAuxiliaryExternalLine e w s t j
        let I := nativeAuxFrameIndex.{u} n N
        0 < lineBundleSectionFinrank k aux ∧
        (Module.finrank k (I → Γ(E.obj, ⊤)) : ℝ) ≤ R * lineBundleSectionFinrank k aux := by
  classical
  let a := ∑ i, dimensions i
  let T := (2:ℝ)^a * ∏ i, β i
  let ε := min 1 (1/(4*(a.factorial:ℝ)*((a:ℝ)*T*2^(a-1)+1)))
  let C := ((4:ℝ)^a * ∏ i, (β i+1))*(8*(a.factorial:ℝ))
  have hT : 0 ≤ T := mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hβ i)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => by
    have := hβ i
    positivity)) (by positivity)
  refine ⟨hε,mul_nonneg (Nat.cast_nonneg _) hC,?_⟩
  intro X e _ hG hDim
  dsimp only
  intro hCap hFinite w hw d p₀ z hd hp₀ z₀
  let c := LineBundleClass.pullback D.embedding (LineBundleClass.mk (polynomialProjectiveTwist k D.index 1))
  let j := D.embedding ≫ polynomialProjToFinLinear (k := k) idx
  let L := (InvertibleSheaf.pullback j).obj (projectiveTwistingLine k (N+1) 1)
  have := D.closedEmbedding
  have := isClosedImmersion_polynomialProjToFinLinear (k := k) idx
  have : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (D.embedding ≫ polynomialProjToFinLinear (k := k) idx))
  have hL : LineBundleClass.mk L = c := by
    rw [← LineBundleClass.pullback_mk, show j = _ from rfl, ← LineBundleClass.pullback_comp,
      pullback_twist_polynomialProjToFinLinear]
  have hGlob : L.IsGloballyGenerated := (projectiveTwistingLine_globallyGenerated k (N+1) 1).pullback j
  have hA : (LineBundleClass.mk L).IsAmple := by
    rw [← LineBundleClass.pullback_mk]
    exact (isAmple_twistingSheaf k (Fin (N+2) → k) Nat.one_pos).pullback j
  let := D.finiteIndex
  have hCube : CubicalLineBundleClass J c :=
    cubicalLineBundleClass_of_projectiveEmbedding J D.embedding D.overBase _
  obtain ⟨_,hRay⟩ := exists_weighted_section_rank_ratio_ray hn dimensions hDimPos hDim e hG L hGlob hA
    (by rw [hL]; exact D.symmetricClass) (by rwa [hL]) β hβ (by rwa [hL]) hFinite
  obtain ⟨s,t,hs,hz,hdiv,ht,ht',hr,hRatio⟩ := hRay w hw (d*p₀) (max z (∑ i, z₀ i)) (Nat.mul_pos hd hp₀)
  obtain ⟨b,hb⟩ := hdiv
  let p := p₀*b
  have hsp : s = d*p := by rw [hb]; exact Nat.mul_assoc _ _ _
  have hp : 0 < p := Nat.pos_of_ne_zero (fun hp => hs.ne' (by simp [hsp,hp]))
  have hsb (i : Fin (n+1)) : s ≤ weightedAuxiliaryMultidegree w s t i := by
    have hh := Nat.mul_pos (pow_pos (hw i) 2) (adjacentFactorMultiplicity_pos hn i)
    exact (show s ≤ 2*s-t by omega).trans (Nat.le_mul_of_pos_right _ hh)
  have hz₀ (i : Fin (n+1)) : z₀ i ≤ weightedAuxiliaryMultidegree w s t i :=
    (Finset.single_le_sum (f := z₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans (hz.trans (hsb i)))
  have hz' : z ≤ s := (le_max_left _ _).trans hz
  letI : (∏ᶜ X).left.Over B := ⟨(∏ᶜ X).hom⟩
  let E := weightedAuxiliaryExternalLine e w s t j
  have hk : ∀ i, (LineBundleClass.pullback (e i).left (LineBundleClass.mk L)) =
      LineBundleClass.pullback (e i).left c := fun i => congrArg (LineBundleClass.pullback (e i).left) hL
  have hE : LineBundleClass.mk E = ∏ i, LineBundleClass.pullback (Pi.π X i).left
      ((LineBundleClass.pullback (e i).left (LineBundleClass.mk L)) ^ weightedAuxiliaryMultidegree w s t i) := by
    rw [show LineBundleClass.mk L = LineBundleClass.pullback j
      (LineBundleClass.mk (projectiveTwistingLine k (N+1) 1)) from LineBundleClass.pullback_mk j _]
    exact mk_weightedAuxiliaryExternalLine e w s t j
  have : j.IsOver B := by
    constructor
    change j ≫ TauCeti.SymmetricAlgebra.projToSpec k (Fin (N+2) → k) = J.toOver.hom
    rw [show j = _ from rfl, Category.assoc, polynomialProjToFinLinear_over, D.overBase]
  letI (i : Fin (n+1)) : (X i).left.Over B := ⟨(X i).hom⟩
  have hProj (i : Fin (n+1)) : (X i).left.IsProjectiveOver k := by
    let j₀ := (e i).left ≫ j
    haveI : IsClosedImmersion j₀ := inferInstanceAs (IsClosedImmersion ((e i).left ≫ j))
    haveI : j₀.IsOver B := inferInstanceAs (((e i).left ≫ j).IsOver B)
    exact Scheme.IsProjectiveOver.of_isClosedImmersion k j₀
  letI : (∏ᶜ X).left.IsProjectiveOver k := isProjectiveOver_finProduct _ X hProj
  let eE := cohomologyZeroBaseLinearEquiv k (∏ᶜ X).left E.obj
  letI : Module.Finite k Γ(E.obj, ⊤) := Module.Finite.equiv eE
  have hRankE := hRatio
  change (lineBundleSectionFinrank k _ : ℝ) ≤ _ at hRankE
  rw [← hE, lineBundleSectionFinrank_mk, eE.finrank_eq] at hRankE
  rw [hL] at hRankE hr
  have hFinal :
      (Module.finrank k (nativeAuxFrameIndex.{u} n N → Γ(E.obj, ⊤)) : ℝ) ≤
          (((N+2)^n : ℕ) * C) * lineBundleSectionFinrank k
            (LineBundleClass.pullback (weightedAbelianDifference e w).left
              (differenceTargetClass (n := n) c) ^ s / weightedFactorClass e w c ^ t) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      show Fintype.card (nativeAuxFrameIndex.{u} n N) = (N+2)^n by simp [nativeAuxFrameIndex],
      Nat.cast_mul, mul_assoc]
    simpa only [C, a, mul_assoc] using mul_le_mul_of_nonneg_left hRankE (Nat.cast_nonneg ((N+2)^n))
  refine ⟨p,t,hp,dvd_mul_right _ _,hsp ▸ hz',hsp ▸ ht,hsp ▸ ht',fun i => hsp ▸ hz₀ i,?_⟩
  exact hsp ▸ ⟨hr,hFinal⟩

end GonalityDensity

#print axioms GonalityDensity.exists_actualNativeRankRay
