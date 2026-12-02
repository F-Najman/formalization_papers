import Paper63Standalone43
import Paper63Standalone43ProjectivityDescent

/-! # Paper 63, Lemma 4.3 over the prime field -/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity Scheme Scheme.IdealSheafData

namespace Paper63

noncomputable section

variable (p : ℕ) [Fact p.Prime]
local notation "k₀" => ZMod p
local notation "Ω" => AlgebraicClosure (ZMod p)

local notation "g₀" => Spec.algebraMap k₀ Ω

local instance lemma43PrimeClosureChar : CharP Ω p :=
  charP_of_injective_ringHom (f := algebraMap k₀ Ω) (algebraMap k₀ Ω).injective p

/-- Lemma 4.3 over the prime field. The finite degree is the generic rank.
The bound applies to any finite effective Cartier divisor dominating the curve. -/
theorem lemma43_as_stated
    {C₀ : Scheme.{0}} (c₀ : C₀ ⟶ Spec (CommRingCat.of k₀)) [IsProper c₀]
    [SmoothOfRelativeDimension 1 c₀] [GeometricallyIntegral c₀]
    (A₀ : AbelianVariety k₀) (hDim : 0 < A₀.dim)
    (Z : (pullback c₀ A₀.toOver.hom : Scheme).IdealSheafData) (hZ : Z.IsEffectiveCartier)
    [IsFinite (Z.subschemeι ≫ pullback.snd c₀ A₀.toOver.hom)]
    [IsDominant (Z.subschemeι ≫ pullback.fst c₀ A₀.toOver.hom)]
    (b : ℕ)
    (hb : (Z.subschemeι ≫ pullback.snd c₀ A₀.toOver.hom).finrank (genericPoint A₀.toScheme) = b)
    (e : ℕ) (he : 0 < e)
    (S : Finset {x : Spec (.of Ω) ⟶ pullback c₀ g₀ // x ≫ pullback.snd c₀ g₀ = 𝟙 _})
    (τ : pullback c₀ g₀ ≅ pullback c₀ g₀)
    (hτ : τ.hom ≫ pullback.snd c₀ g₀ = pullback.snd c₀ g₀)
    (hAgree : ∀ x ∈ S, x.val ≫ τ.hom =
      x.val ≫ SectionFive.primeGeometricFrobeniusIterate c₀ g₀ (Nat.card_zmod p) e) :
    (S.card : ℝ) ≤ (Real.sqrt (p ^ e : ℕ) + 1)^2 * (b : ℝ) := by
  let a := A₀.toOver.hom
  let E := pullbackSymmetry a c₀
  let Z' := Z.comap E.hom
  let j := subschemeMap Z' Z E.hom (Z.le_map_comap E.hom)
  have H := Z.isPullback_comap_subschemeι E.hom
  have : IsIso j := H.isIso_snd_of_isIso
  have hCart : Z'.IsEffectiveCartier := hZ.comap E.hom
  have hA : j ≫ Z.subschemeι ≫ pullback.snd c₀ a = Z'.subschemeι ≫ pullback.fst a c₀ := by
    rw [← Category.assoc, ← H.w, Category.assoc, pullbackSymmetry_hom_comp_snd]
  have hC : j ≫ Z.subschemeι ≫ pullback.fst c₀ a = Z'.subschemeι ≫ pullback.snd a c₀ := by
    rw [← Category.assoc, ← H.w, Category.assoc, pullbackSymmetry_hom_comp_fst]
  have : IsFinite (Z'.subschemeι ≫ pullback.fst a c₀) :=
    hA ▸ inferInstanceAs (IsFinite (j ≫ Z.subschemeι ≫ pullback.snd c₀ a))
  have : IsDominant (Z'.subschemeι ≫ pullback.snd a c₀) :=
    hC ▸ inferInstanceAs (IsDominant (j ≫ Z.subschemeι ≫ pullback.fst c₀ a))
  let f := pullback.snd c₀ a
  have : SmoothOfRelativeDimension 1 f :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c₀ a))
  have : IsIntegral (pullback c₀ a : Scheme) := inferInstance
  let : ∀ y : A₀.toScheme, IsRegularLocalRing (A₀.toScheme.presheaf.stalk y) := fun y ↦
    isRegularLocalRing_stalk_of_smooth a y
  have : Flat (Z.subschemeι ≫ pullback.snd c₀ a) :=
    flat_finite_cartier_of_smooth_relative_curve f hZ
  have hRank : (Z'.subschemeι ≫ pullback.fst a c₀).finrank (genericPoint A₀.toScheme) = b := by
    rw [← hA, Scheme.Hom.finrank_comp_left_of_isIso, hb]
  exact lemma43 p c₀ A₀ hDim (isProjectiveOver_abelianVariety A₀)
    Z' hCart b hRank e he S τ hτ hAgree

#print axioms lemma43_as_stated

end
end Paper63
