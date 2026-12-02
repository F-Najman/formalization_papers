import DensityAbelFamilyAtThree
import DensitySliceProjective
import DensityAbelianSpecializationDimension
import Theorem11AgreementTransport
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Paper 63, Lemma 4.3

The finite-field divisor-family bound applies after extension to the field with
`p ^ e` elements. The given Cartier divisor becomes a finite flat divisor family
with its original generic degree. The bound internally selects a horizontal
component over that finite field, allowing arbitrary finite effective Cartier
divisors that dominate the curve.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity Scheme Scheme.IdealSheafData

namespace Paper63

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

section FiniteField

variable {k K : Type} [Field k] [Finite k]
  [Field K] [Algebra k K] [IsAlgClosed K] [IsGalois k K]
  {C₀ : Scheme} (c₀ : C₀ ⟶ Spec (.of k)) [IsProper c₀]
  [SmoothOfRelativeDimension 1 c₀] [GeometricallyIntegral c₀]

local notation "g" => Spec.algebraMap k K
local notation "C" => pullback c₀ g
local notation "c" => pullback.snd c₀ g

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
private theorem agreement_count_of_surjective_divisorFamily
    (A : AbelianVariety k) (m : ℕ) [SmoothOfRelativeDimension (m + 1) A.toOver.hom]
    (hProj : letI : A.toScheme.Over (Spec (.of k)) := ⟨A.toOver.hom⟩
      A.toScheme.IsProjectiveOver k)
    (b : ℕ)
    (D : letI : RelativeDimensionLE 1 c₀ := relativeDimensionLE_of_smoothOfRelativeDimension 1 c₀
      (relativeEffectiveCartierDegreeSubfunctor c₀ b).toFunctor.obj (op (Over.mk A.toOver.hom)))
    (hDom : Function.Surjective (D.val.val.subschemeι ≫ pullback.snd A.toOver.hom c₀))
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p]
    (e : ℕ) (he : Nat.card k = p ^ e)
    {ι : Type} (S : Finset ι) (x : ι → (Spec (.of K) ⟶ C))
    (hx : ∀ l, x l ≫ c = 𝟙 _)
    (hDistinct : ∀ l ∈ S, ∀ t ∈ S, l ≠ t →
      x l (IsLocalRing.closedPoint K) ≠ x t (IsLocalRing.closedPoint K))
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c)
    (hAgree : ∀ l ∈ S, x l ≫ τ = x l ≫ baseChangedFrobenius g e he c₀) :
    (S.card : ℝ) ≤ (Real.sqrt (p ^ e : ℕ) + 1)^2 * (b : ℝ) := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨l, hl⟩ := hS
    let : C₀.Over (Spec (.of k)) := ⟨c₀⟩
    have : SmoothOfRelativeDimension 1 (C₀ ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 c₀›
    have : GeometricallyIntegral (C₀ ↘ Spec (.of k)) := ‹GeometricallyIntegral c₀›
    have : IsProper (C₀ ↘ Spec (.of k)) := ‹IsProper c₀›
    have : IsIntegral C₀ := GeometricallyIntegral.isIntegral_of_subsingleton c₀
    have : C₀.IsCurveOver k := ⟨topologicalKrullDim_eq_of_smoothOfRelativeDimension c₀⟩
    let : A.toScheme.Over (Spec (.of k)) := ⟨A.toOver.hom⟩
    have : A.toScheme.IsProjectiveOver k := hProj
    obtain ⟨σ, hσ, j, hj⟩ := exists_polynomialProjectiveEmbedding (R := k) (X := A.toScheme)
    let : Fintype σ := Fintype.ofFinite σ
    rw [← he]
    exact agreement_count_over_finiteField_of_surjective_divisorFamily (C₀ := C₀) (K := K)
      A S m b D hDom j.left (Over.w j) p e he Nat.card_pos (x l) (hx l) x hx hDistinct τ hτ hAgree
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    positivity

end FiniteField

variable (p : ℕ) [Fact p.Prime]
local notation "k₀" => ZMod p
local notation "Ω" => AlgebraicClosure (ZMod p)

local notation "g₀" => Spec.algebraMap k₀ Ω

local instance primeClosureChar : CharP Ω p :=
  charP_of_injective_ringHom (f := algebraMap k₀ Ω) (algebraMap k₀ Ω).injective p

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Lemma 4.3 of arXiv:2611.01082v1 for a smooth projective geometrically
integral curve and a positive-dimensional abelian variety over `𝔽ₚ`.
Projectivity is included in the description of the abelian variety. The bound
holds for any finite effective Cartier divisor dominating the curve, with `b`
its rank over the generic point of the abelian variety. -/
theorem lemma43
    {C₀ : Scheme.{0}} (c₀ : C₀ ⟶ Spec (CommRingCat.of k₀)) [IsProper c₀]
    [SmoothOfRelativeDimension 1 c₀] [GeometricallyIntegral c₀]
    (A₀ : AbelianVariety k₀) (hDim : 0 < A₀.dim)
    (hProj : letI : A₀.toScheme.Over (Spec (.of k₀)) := ⟨A₀.toOver.hom⟩
      A₀.toScheme.IsProjectiveOver k₀)
    (Z : (pullback A₀.toOver.hom c₀ : Scheme).IdealSheafData) (hZ : Z.IsEffectiveCartier)
    [IsFinite (Z.subschemeι ≫ pullback.fst A₀.toOver.hom c₀)]
    [IsDominant (Z.subschemeι ≫ pullback.snd A₀.toOver.hom c₀)]
    (b : ℕ)
    (hb : (Z.subschemeι ≫ pullback.fst A₀.toOver.hom c₀).finrank (genericPoint A₀.toScheme) = b)
    (e : ℕ) (he : 0 < e)
    (S : Finset {x : Spec (.of Ω) ⟶ pullback c₀ g₀ // x ≫ pullback.snd c₀ g₀ = 𝟙 _})
    (τ : pullback c₀ g₀ ≅ pullback c₀ g₀)
    (hτ : τ.hom ≫ pullback.snd c₀ g₀ = pullback.snd c₀ g₀)
    (hAgree : ∀ x ∈ S, x.val ≫ τ.hom =
      x.val ≫ SectionFive.primeGeometricFrobeniusIterate c₀ g₀ (Nat.card_zmod p) e) :
    (S.card : ℝ) ≤ (Real.sqrt (p ^ e : ℕ) + 1)^2 * (b : ℝ) := by
  let k := GaloisField p e
  let ρ : k →ₐ[k₀] Ω := IsAlgClosed.lift
  let : Algebra k Ω := ρ.toRingHom.toAlgebra
  let : IsScalarTower k₀ k Ω := IsScalarTower.of_algebraMap_eq fun t ↦ (ρ.commutes t).symm
  have : IsGalois k Ω := by
    let : Algebra.IsAlgebraic k Ω := Algebra.IsAlgebraic.tower_top (K := k₀) (L := k) (A := Ω)
    exact ⟨⟩
  let t := Spec.algebraMap k₀ k
  let g := Spec.algebraMap k Ω
  let cq := pullback.snd c₀ t
  let A := A₀.baseChange k
  let a₀ := A₀.toOver.hom
  let a := A.toOver.hom
  let δ := productDescent a₀ c₀ t
  let Zq := Z.comap δ
  have hcq : SmoothOfRelativeDimension 1 cq := inferInstanceAs
    (SmoothOfRelativeDimension 1 (pullback.snd c₀ t))
  have : IsProper cq := inferInstanceAs (IsProper (pullback.snd c₀ t))
  have : GeometricallyIntegral cq := inferInstanceAs (GeometricallyIntegral (pullback.snd c₀ t))
  let : RelativeDimensionLE 1 cq := relativeDimensionLE_of_smoothOfRelativeDimension 1 cq
  let f := pullback.fst a₀ c₀
  let fq := pullback.fst a cq
  have : SmoothOfRelativeDimension 1 f := inferInstanceAs
    (SmoothOfRelativeDimension 1 (pullback.fst a₀ c₀))
  have : IsIntegral (pullback a₀ c₀ : Scheme) := inferInstance
  let : ∀ y : A₀.toScheme, IsRegularLocalRing (A₀.toScheme.presheaf.stalk y) := fun y ↦
    isRegularLocalRing_stalk_of_smooth a₀ y
  have hCartPb := isPullback_productDescent_fst a₀ c₀ (K := k)
  obtain ⟨hFinq, hFlatq, hRankq⟩ :=
    finrank_finite_cartier_cartesian_restriction f hZ hCartPb
  have htFlat : Flat t := by
    rw [show t = Spec.map (CommRingCat.ofHom (algebraMap k₀ k)) from rfl,
      Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    infer_instance
  have : Flat δ := MorphismProperty.of_isPullback (isPullback_productDescent a₀ c₀ t) htFlat
  have hZq : Zq.IsEffectiveCartier := hZ.comap δ
  have hRel : Zq.IsRelativeEffectiveCartier fq :=
    (isRelativeEffectiveCartier_iff Zq fq).mpr ⟨hZq, hFlatq⟩
  let D : (relativeEffectiveCartierDegreeSubfunctor cq b).toFunctor.obj (op (Over.mk a)) :=
    ⟨⟨Zq, (mem_relativeEffectiveCartierSubfunctor_obj_iff cq).mpr hRel⟩,
      (mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff cq).mpr
        (funext fun y ↦ (hRankq y).trans hb)⟩
  have hSurj₀ : Surjective (Z.subschemeι ≫ pullback.snd a₀ c₀) := by
    have : IsProper (Z.subschemeι ≫ pullback.snd a₀ c₀) := inferInstance
    exact surjective_of_isDominant_of_isClosed_range _
      (Z.subschemeι ≫ pullback.snd a₀ c₀).isClosedMap.isClosed_range
  have hDom : Surjective (Zq.subschemeι ≫ pullback.snd a cq) :=
    MorphismProperty.of_isPullback (P := @Surjective)
      ((Z.isPullback_comap_subschemeι δ).flip.paste_vert
        (isPullback_productDescent_snd a₀ c₀ (K := k))) hSurj₀
  let : A₀.toScheme.Over (Spec (.of k₀)) := ⟨a₀⟩
  have : A₀.toScheme.IsProjectiveOver k₀ := hProj
  let : A.toScheme.Over (Spec (.of k)) := ⟨a⟩
  have hProjq : A.toScheme.IsProjectiveOver k :=
    isProjectiveOver_of_isPullbackSpecAlgebraMap (R := k₀) (S := k)
      (X := A₀.toScheme) (Y := A.toScheme) (IsPullback.of_hasPullback a₀ t)
  obtain ⟨m, hm⟩ := exists_smoothOfRelativeDimension_succ_of_abelian_dim_pos A₀ hDim
  have : SmoothOfRelativeDimension (m + 1) a := inferInstanceAs
    (SmoothOfRelativeDimension (m + 1) (pullback.snd a₀ t))
  have hcard : Nat.card k = p ^ e := GaloisField.card p e he.ne'
  have hg : g ≫ t = g₀ := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq k₀ k Ω]
  let E : pullback cq g ≅ pullback c₀ g₀ :=
    pullbackLeftPullbackSndIso c₀ t g ≪≫ pullback.congrHom rfl hg
  have hEfst : E.hom ≫ pullback.fst c₀ g₀ = pullback.fst cq g ≫ pullback.fst c₀ t := by
    simp [E, cq]
  have hEsnd : E.hom ≫ pullback.snd c₀ g₀ = pullback.snd cq g := by
    simp [E, cq]
  have hDistinct : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      x.val (IsLocalRing.closedPoint Ω) ≠ y.val (IsLocalRing.closedPoint Ω) := by
    intro x _ y _ hxy h
    exact hxy ((pointEquivClosedPoint (pullback.snd c₀ g₀)).injective (Subtype.ext h))
  obtain ⟨y, τq, hIso, hy, hyDistinct, hτq, hyAgree⟩ :=
    SectionFive.exists_transported_prime_agreement cq p e hcard c₀ g₀ (Nat.card_zmod p)
      (pullback.fst c₀ t) E hEfst hEsnd S Subtype.val Subtype.property hDistinct τ.hom hτ hAgree
  exact agreement_count_of_surjective_divisorFamily cq A m hProjq b D hDom.1
    p e hcard S y hy hyDistinct τq hτq hyAgree

#print axioms lemma43

end
end Paper63
