import DensityCubeParameterChartBaseChange
import DensityCubeNormOpenBaseChange
import DensityCubeAbelianMultiplicationFieldBaseChange

/-! # The norm open of the actual parameter family commutes with extension of fields -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  (A : AbelianVariety k) (P : AbelianFiniteFlatParameter A)

local notation "r" => Spec.algebraMap k K
local notation "AK" => A.baseChange K
local notation "PK" => abelianFiniteFlatParameterBaseChange (K := K) A P
local notation "V" => Spec (.of (Localization.Away P.denominator))
local notation "VK" => Spec (.of (Localization.Away (PK).denominator))
local notation "b" => Spec.algebraMap k (Localization.Away P.denominator)
local notation "bK" => Spec.algebraMap K (Localization.Away (PK).denominator)
local notation "w" => P.parameterMap ≫ (b)
local notation "wK" => (PK).parameterMap ≫ (bK)
local notation "f" => A.toOver.hom
local notation "fK" => (AK).toOver.hom
local notation "Src" => (pullback (w) (f) : Scheme)
local notation "Tgt" => (pullback (b) (f) : Scheme)
local notation "SrcK" => (pullback (wK) (fK) : Scheme)
local notation "TgtK" => (pullback (bK) (fK) : Scheme)
local notation "e" => principalAffineBaseChangeIso (K := K) P.denominator

abbrev abelianParameterBaseChangeProj : VK ⟶ V :=
  (e).hom ≫ pullback.fst (b) (r)

abbrev abelianParameterChartBaseChangeProj : (PK).chart ⟶ P.chart :=
  pullback.fst (w) (r)

abbrev abelianParameterVarietyBaseChangeProj : (AK).toScheme ⟶ A.toScheme :=
  pullback.fst (f) (r)

local notation "pV" => abelianParameterBaseChangeProj (K := K) A P
local notation "pW" => abelianParameterChartBaseChangeProj (K := K) A P
local notation "pA" => abelianParameterVarietyBaseChangeProj (K := K) A

theorem abelianParameterBaseChangeProj_over : pV ≫ (b) = (bK) ≫ (r) := by
  rw [Category.assoc,pullback.condition,← Category.assoc,principalAffineBaseChangeIso_hom_snd]
  rfl

theorem abelianParameterChartBaseChangeProj_over : pW ≫ (w) = (wK) ≫ (r) := by
  rw [pullback.condition]
  change pullback.snd (w) (r) ≫ (r) = (PK).parameterMap ≫ (bK) ≫ (r)
  have he : (e).inv ≫ (bK) = pullback.snd (b) (r) := by
    change (e).inv ≫ Spec.algebraMap K (Localization.Away
      (MvPolynomial.map (algebraMap k K) P.denominator)) = _
    rw [← principalAffineBaseChangeIso_hom_snd (K := K) P.denominator]
    simp
  change _ = (_ ≫ (e).inv) ≫ (bK) ≫ (r)
  rw [Category.assoc,← Category.assoc (e).inv,he,cubeBaseChangeMap_snd_assoc]

theorem abelianParameterChartBaseChangeProj_commutes_immersion :
    (PK).immersion ≫ pA = pW ≫ P.immersion :=
  cubeBaseChangeMap_fst (r) P.immersion P.commutes

def abelianParameterNormSourceBaseChangeProj : SrcK ⟶ Src :=
  pullback.lift (pullback.fst (wK) (fK) ≫ pW) (pullback.snd (wK) (fK) ≫ pA) (by
    have hp : pA ≫ (f) = (fK) ≫ (r) := pullback.condition
    simp only [Category.assoc, abelianParameterChartBaseChangeProj_over A P, hp]
    change pullback.fst (wK) (fK) ≫ (wK) ≫ (r) =
      pullback.snd (wK) (fK) ≫ (fK) ≫ (r)
    exact pullback.condition_assoc ..)

def abelianParameterNormTargetBaseChangeProj : TgtK ⟶ Tgt :=
  pullback.lift (pullback.fst (bK) (fK) ≫ pV) (pullback.snd (bK) (fK) ≫ pA) (by
    have hp : pA ≫ (f) = (fK) ≫ (r) := pullback.condition
    simp only [Category.assoc, abelianParameterBaseChangeProj_over A P, hp, pullback.condition_assoc])

local notation "pS" => abelianParameterNormSourceBaseChangeProj (K := K) A P
local notation "pT" => abelianParameterNormTargetBaseChangeProj (K := K) A P

theorem isPullback_abelianParameterChartBaseChange :
    IsPullback (PK).parameterMap pW pV P.parameterMap := by
  have H := isPullback_cubeBaseChangeMap (r) P.parameterMap
    (rfl : P.parameterMap ≫ (b) = (w))
  refine H.of_iso (Iso.refl _) (e).symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rfl
  · simp
  · simp [abelianParameterBaseChangeProj]
  · simp

theorem isPullback_abelianParameterNormProjectionBaseChange :
    IsPullback (abelianParameterProjection AK PK) pS pT (abelianParameterProjection A P) := by
  have H₀ := isPullback_cubeBaseChangeMap (f) P.parameterMap
    (rfl : P.parameterMap ≫ (b) = (w))
  have H₁ := isPullback_cubeBaseChangeMap (fK) (PK).parameterMap
    (rfl : (PK).parameterMap ≫ (bK) = (wK))
  have H := H₁.paste_vert (isPullback_abelianParameterChartBaseChange (K := K) A P)
  have hS : pS ≫ pullback.fst (w) (f) = pullback.fst (wK) (fK) ≫ pW := pullback.lift_fst _ _ _
  have hT : pT ≫ pullback.fst (b) (f) = pullback.fst (bK) (fK) ≫ pV := pullback.lift_fst _ _ _
  rw [← hS,← hT] at H
  refine H.of_bot ?_ H₀
  have hf₀ : abelianParameterProjection A P ≫ pullback.fst (b) (f) =
      pullback.fst (w) (f) ≫ P.parameterMap := cubeBaseChangeMap_fst (f) P.parameterMap rfl
  have hf₁ : abelianParameterProjection AK PK ≫ pullback.fst (bK) (fK) =
      pullback.fst (wK) (fK) ≫ (PK).parameterMap := cubeBaseChangeMap_fst (fK) (PK).parameterMap rfl
  have hs₀ : abelianParameterProjection A P ≫ pullback.snd (b) (f) =
      pullback.snd (w) (f) := cubeBaseChangeMap_snd (f) P.parameterMap rfl
  have hs₁ : abelianParameterProjection AK PK ≫ pullback.snd (bK) (fK) =
      pullback.snd (wK) (fK) := cubeBaseChangeMap_snd (fK) (PK).parameterMap rfl
  have hsS : pS ≫ pullback.snd (w) (f) = pullback.snd (wK) (fK) ≫ pA := pullback.lift_snd _ _ _
  have hsT : pT ≫ pullback.snd (b) (f) = pullback.snd (bK) (fK) ≫ pA := pullback.lift_snd _ _ _
  change abelianParameterProjection AK PK ≫ pT = pS ≫ abelianParameterProjection A P
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc,hT,hf₀,← Category.assoc, hf₁,
      ← Category.assoc pS, hS]
    simp only [Category.assoc,(isPullback_abelianParameterChartBaseChange (K := K) A P).w]
  · rw [Category.assoc,Category.assoc,hsT,hs₀,← Category.assoc,hs₁,hsS]

theorem abelianParameterNormMultiplicationBaseChange :
    abelianParameterMultiplication AK PK ≫ pA = pS ≫ abelianParameterMultiplication A P := by
  let J := cubeProductMap (PK).immersion (𝟙 (AK).toScheme) (PK).commutes (Category.id_comp (fK))
  let J₀ := cubeProductMap P.immersion (𝟙 A.toScheme) P.commutes (Category.id_comp (f))
  let u : pullback (fK) (fK) ⟶ pullback (f) (f) := pullback.lift (pullback.fst (fK) (fK) ≫ pA) (pullback.snd (fK) (fK) ≫ pA) (by
    have hp : pA ≫ (f) = (fK) ≫ (r) := pullback.condition
    simp only [Category.assoc,hp,pullback.condition_assoc])
  have hm : μ[(AK).toOver].left ≫ pA = u ≫ μ[A.toOver].left :=
    abelianBaseChange_mul_projection (K := K) A
  change (J ≫ μ[(AK).toOver].left) ≫ pA = pS ≫ (J₀ ≫ μ[A.toOver].left)
  have he : J ≫ u = pS ≫ J₀ := by
    apply pullback.hom_ext
    · have hJ := cubeProductMap_fst (PK).immersion (𝟙 (AK).toScheme)
        (PK).commutes (Category.id_comp (fK))
      have hJ₀ := cubeProductMap_fst P.immersion (𝟙 A.toScheme) P.commutes (Category.id_comp (f))
      have hu : u ≫ pullback.fst (f) (f) = pullback.fst (fK) (fK) ≫ pA := pullback.lift_fst _ _ _
      have hS : pS ≫ pullback.fst (w) (f) = pullback.fst (wK) (fK) ≫ pW := pullback.lift_fst _ _ _
      rw [Category.assoc,Category.assoc,hu,show J₀ ≫ _ = _ from hJ₀,
        ← Category.assoc J,show J ≫ _ = _ from hJ,← Category.assoc pS,hS]
      simp only [Category.assoc,abelianParameterChartBaseChangeProj_commutes_immersion]
    · have hJ := cubeProductMap_snd (PK).immersion (𝟙 (AK).toScheme)
        (PK).commutes (Category.id_comp (fK))
      have hJ₀ := cubeProductMap_snd P.immersion (𝟙 A.toScheme) P.commutes (Category.id_comp (f))
      have hu : u ≫ pullback.snd (f) (f) = pullback.snd (fK) (fK) ≫ pA := pullback.lift_snd _ _ _
      have hS : pS ≫ pullback.snd (w) (f) = pullback.snd (wK) (fK) ≫ pA := pullback.lift_snd _ _ _
      rw [Category.assoc,Category.assoc,hu,show J₀ ≫ _ = _ from hJ₀,
        ← Category.assoc J,show J ≫ _ = _ from hJ]
      simp only [Category.comp_id,hS]
  rw [Category.assoc, hm, ← Category.assoc J u, he,Category.assoc]

/-- Exact compatibility of the geometric and original norm open. -/
theorem abelianParameterNormOpen_baseChange (U : A.toScheme.Opens) :
    pT ⁻¹ᵁ abelianParameterNormOpen A P U =
      abelianParameterNormOpen AK PK (pA ⁻¹ᵁ U) := by
  ext x
  change x ∈ (pT ⁻¹' (abelianParameterProjection A P ''
    (abelianParameterMultiplication A P ⁻¹' (U : Set A.toScheme))ᶜ)ᶜ) ↔ _
  rw [Set.preimage_compl, set_preimage_image_of_isPullback
    (isPullback_abelianParameterNormProjectionBaseChange (K := K) A P)]
  simp only [Set.preimage_compl,Set.preimage_preimage]
  change x ∈ (abelianParameterProjection AK PK ''
    ((pS ≫ abelianParameterMultiplication A P) ⁻¹' (U : Set A.toScheme))ᶜ)ᶜ ↔ _
  rw [← abelianParameterNormMultiplicationBaseChange]
  rfl

#print axioms isPullback_abelianParameterNormProjectionBaseChange
#print axioms abelianParameterNormOpen_baseChange

end
end GonalityDensity
