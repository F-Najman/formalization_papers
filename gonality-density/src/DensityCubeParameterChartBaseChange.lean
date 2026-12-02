import DensityCubePrincipalAffineBaseChange
import DensityCubeAbelianProjectivityNormOpen

/-! # Base change of the actual finite flat parameter chart -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  (A : AbelianVariety k) (P : AbelianFiniteFlatParameter A)

local notation "r" => Spec.algebraMap k K
local notation "b" => Spec.algebraMap k (Localization.Away P.denominator)
local notation "w" => P.parameterMap ≫ (b)
local notation "f" => A.toOver.hom

/-- An actual finite flat parameter chart base changes to the identical
principal polynomial open with coefficients extended to the new field. -/
noncomputable def abelianFiniteFlatParameterBaseChange :
    AbelianFiniteFlatParameter (A.baseChange K) := by
  let e := principalAffineBaseChangeIso (K := K) P.denominator
  let wK := pullback (w) (r)
  let jK := cubeBaseChangeMap (r) P.immersion P.commutes
  let pK := cubeBaseChangeMap (r) P.parameterMap (rfl : P.parameterMap ≫ (b) = (w))
  have hj : IsOpenImmersion P.immersion := P.isOpenImmersion_immersion
  have hp : IsFinite P.parameterMap := P.parameterMap_finite
  have hpf : Flat P.parameterMap := P.parameterMap_flat
  have hps : Surjective P.parameterMap := P.parameterMap_surjective
  have hpp : LocallyOfFinitePresentation P.parameterMap := P.parameterMap_finitePresentation
  have hW : IsAffine P.chart := P.affine
  have hjK : IsOpenImmersion jK := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_cubeBaseChangeMap (r) P.immersion P.commutes).flip hj
  have hpK := isPullback_cubeBaseChangeMap (r) P.parameterMap
    (rfl : P.parameterMap ≫ (b) = (w))
  have h₀ : IsFinite pK := MorphismProperty.of_isPullback (P := @IsFinite) hpK.flip hp
  have h₁ : Flat pK := MorphismProperty.of_isPullback (P := @Flat) hpK.flip hpf
  have h₂ : Surjective pK := MorphismProperty.of_isPullback (P := @Surjective) hpK.flip hps
  have h₃ : LocallyOfFinitePresentation pK :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hpK.flip hpp
  have hR : Surjective (r) := ⟨fun x => ⟨IsLocalRing.closedPoint K,Subsingleton.elim _ _⟩⟩
  have hwK : Nonempty wK := (MorphismProperty.pullback_fst (w) (r) hR).surj.nonempty
    (h := P.nonempty)
  have he : e.inv ≫ Spec.algebraMap K (Localization.Away
      (MvPolynomial.map (algebraMap k K) P.denominator)) = pullback.snd (b) (r) := by
    rw [← principalAffineBaseChangeIso_hom_snd (K := K) P.denominator]
    simp [e]
  refine {
    dimension := P.dimension
    denominator := MvPolynomial.map (algebraMap k K) P.denominator
    denominator_ne_zero := fun z => P.denominator_ne_zero
      ((map_eq_zero_iff _ (MvPolynomial.map_injective _ (algebraMap k K).injective)).mp z)
    chart := wK
    immersion := jK
    isOpenImmersion_immersion := hjK
    affine := inferInstanceAs (IsAffine (pullback (w) (r)))
    nonempty := hwK
    parameterMap := pK ≫ e.inv
    parameterMap_finite := inferInstance
    parameterMap_flat := inferInstance
    parameterMap_surjective := inferInstance
    parameterMap_finitePresentation := inferInstance
    commutes := ?_ }
  change jK ≫ pullback.snd (f) (r) = (pK ≫ e.inv) ≫ _
  rw [Category.assoc,he]
  simp [jK,pK]

#print axioms abelianFiniteFlatParameterBaseChange

end GonalityDensity
