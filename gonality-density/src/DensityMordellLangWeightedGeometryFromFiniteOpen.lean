import DensityMordellLangFiniteOpenVolume
import DensityMordellLangProductDimension
import DensityMordellLangWeightedBaseChange
import DensityMordellLangQuotientRound4TranslatedCover

/-!
# The weighted section inequality from finite-open geometry

The finite unit-weight difference map forces a strictly positive main
volume coefficient. The weighted section estimate then follows for all
positive weights, with one choice of loss parameter.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
open scoped MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] [Infinite k] {J : AbelianVariety k} {n : ℕ}
local notation "S" => Spec (CommRingCat.of k)
local notation "G" => J.toOver
local notation "Z" => (∏ᶜ fun _ : Fin n => G)

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
theorem exists_uniform_weighted_sections_of_finite_open
    {X : Fin (n + 1) → Over S}
    (hn : 0 < n) (d : Fin (n + 1) → ℕ) (hD : 0 < ∑ i, d i)
    (hd : ∀ i, topologicalKrullDim (X i).left = (d i : WithBot ℕ∞))
    (e : ∀ i, X i ⟶ G) [∀ i, IsClosedImmersion (e i).left]
    (hIntegral : ∀ i, GeometricallyIntegral (X i).hom)
    (L : InvertibleSheaf J.toScheme) (hL : L.IsGloballyGenerated)
    (hLA : (LineBundleClass.mk L).IsAmple)
    (hSym : LineBundleClass.pullback (ι[G]).left (LineBundleClass.mk L) = LineBundleClass.mk L)
    (hCube : CubicalLineBundleClass J (LineBundleClass.mk L))
    (hFinite : let f := (weightedAbelianDifference e (fun _ => 1)).left
      ∃ V : f.image.Opens, (V : Set f.image).Nonempty ∧
        IsFinite (f.toImage ∣_ V) ∧ Surjective (f.toImage ∣_ V)) :
    letI : ((∏ᶜ X).left).Over S := ⟨(∏ᶜ X).hom⟩
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧
      ∀ w : Fin (n + 1) → ℕ, (∀ i, 0 < w i) →
        ∃ (s : ℕ), 0 < s ∧ ∃ n₀ : ℕ, ∀ m ≥ n₀, ∀ t : ℕ, (t : ℝ) ≤ ε * ((s * m : ℕ) : ℝ) →
          C * (∏ i, (w i : ℝ) ^ (2 * d i)) * ((s * m : ℕ) : ℝ) ^ (∑ i, d i) ≤
            (lineBundleSectionFinrank k
              ((LineBundleClass.pullback (weightedAbelianDifference e w).left
                (differenceTargetClass (n := n) (LineBundleClass.mk L))) ^ (s * m) /
                  weightedFactorClass e w (LineBundleClass.mk L) ^ t) : ℝ) := by
  classical
  letI : ((∏ᶜ X).left).Over S := ⟨(∏ᶜ X).hom⟩
  letI : (Z).left.Over S := ⟨(Z).hom⟩
  letI : J.toScheme.Over S := ⟨(G).hom⟩
  have hX (i : Fin (n + 1)) : IsProper (X i).hom := by
    rw [← Over.w (e i)]
    infer_instance
  have hPi := geometricallyIntegral_finite_product_of_field X hIntegral (fun i => by
    have : IsProper (X i).hom := hX i
    rw [LocallyOfFinitePresentation.iff_locallyOfFiniteType]
    infer_instance)
  have hP : IsIntegral (∏ᶜ X).left := GeometricallyIntegral.isIntegral_of_subsingleton (∏ᶜ X).hom
  obtain ⟨hProper, hUpper, hAux⟩ := proper_dim_ample_weightedFactor hn d
    (fun i => (hd i).le) e (fun _ => inferInstance) (fun _ => 1) (fun _ => Nat.one_pos)
    (LineBundleClass.mk L) hLA hSym hCube
  have hDim := hUpper.antisymm (sum_dim_le_actual_product X hX hIntegral d hd)
  have : IsProper ((∏ᶜ X).left ↘ S) := hProper
  obtain ⟨_, _, N, E, hE, hES, _⟩ := exists_ample_projectivePower_over (k := k) hAux
  have hEBase : E ≫ projToSpec k (Fin (N + 1) → k) = (∏ᶜ X).hom := by
    rw [← over_eq_projToSpec]
    exact hES.comp_over
  obtain ⟨H, hHC, hH⟩ := exists_globallyGenerated_weighted_factor e (fun _ => 1) L hL
  have hHA : (LineBundleClass.mk H).IsAmple := hHC ▸ hAux
  let F := differenceTargetClass (n := n) (LineBundleClass.mk L)
  have hFTJ : LocallyOfFiniteType (J.toScheme ↘ S) :=
    inferInstanceAs (LocallyOfFiniteType J.toOver.hom)
  have hDJ : topologicalKrullDim J.toScheme = ((Algebra.trdeg k J.toScheme.functionField).toNat : WithBot ℕ∞) :=
    topologicalKrullDim_eq_toNat_trdeg_functionField k
  obtain ⟨hTarget, _, hFA⟩ := proper_dim_ample_external_prod (fun _ : Fin n => G)
    (fun _ => inferInstance) (fun _ => (Algebra.trdeg k J.toScheme.functionField).toNat)
    (fun _ => hDJ.le) (fun _ => LineBundleClass.mk L) (fun _ => hLA)
  have : IsProper ((Z).left ↘ S) := hTarget
  have hFTZ : LocallyOfFiniteType ((Z).left ↘ S) :=
    inferInstanceAs (LocallyOfFiniteType (Z).hom)
  have hFG : globallyGeneratedClass F := globallyGeneratedClass_finsetProd _ _
    (fun i _ => globallyGeneratedClass_pullback _ ⟨L, hL, rfl⟩)
  obtain ⟨M, hM, hMC⟩ := hFG
  have hMA : (LineBundleClass.mk M).IsAmple := hMC ▸ hFA
  let f := weightedAbelianDifference e (fun _ => 1)
  have hf : f.left.IsOver S := ⟨Over.w f⟩
  have hProperF : IsProper f.left :=
    isProper_variedAbelianDifference_of_proper_factors
      (fun i => e i ≫ ((𝟙 G) ^ (1 : ℕ))) hX
  obtain ⟨V, hV, hFin, hSurj⟩ := hFinite
  apply exists_uniform_weighted_sections_of_unit_positive E hEBase hn d hD (fun i => (hd i).le)
    e (fun _ => inferInstance) L hL hLA hSym hCube
  intro Q hQ
  exact coeff_pos_of_finite_image_open E f.left V hV hD hDim M hMA hM H hHA hH Q
    (by simpa only [hMC] using hQ)

section FiniteStabilizer

variable {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
local notation "SΩ" => Spec (CommRingCat.of Ω)
local notation "FΩ" => Over.pullback (Spec.algebraMap k Ω)

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
/-- The existing finite geometric fibre supplies the full weighted section estimate
from the stabilizer hypotheses on the geometric factors. -/
theorem exists_uniform_weighted_sections_of_finite_stabilizers
    {X : Fin (n + 1) → Over S}
    (hn : 0 < n) (d : Fin (n + 1) → ℕ) (hD : 0 < ∑ i, d i)
    (hd : ∀ i, topologicalKrullDim (X i).left = (d i : WithBot ℕ∞))
    (e : ∀ i, X i ⟶ G) [∀ i, IsClosedImmersion (e i).left]
    (hIntegral : ∀ i, GeometricallyIntegral (X i).hom)
    (L : InvertibleSheaf J.toScheme) (hL : L.IsGloballyGenerated)
    (hLA : (LineBundleClass.mk L).IsAmple)
    (hSym : LineBundleClass.pullback (ι[G]).left (LineBundleClass.mk L) = LineBundleClass.mk L)
    (hCube : CubicalLineBundleClass J (LineBundleClass.mk L))
    (hDim₀ : d 0 ≤ n)
    (hStab : ∀ i : Fin n, (translationStabilizerLocus (J.baseChange Ω)
      (Set.range ((FΩ).map (e i.succ)).left)).Finite) :
    letI : ((∏ᶜ X).left).Over S := ⟨(∏ᶜ X).hom⟩
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧
      ∀ w : Fin (n + 1) → ℕ, (∀ i, 0 < w i) →
        ∃ (s : ℕ), 0 < s ∧ ∃ n₀ : ℕ, ∀ m ≥ n₀, ∀ t : ℕ, (t : ℝ) ≤ ε * ((s * m : ℕ) : ℝ) →
          C * (∏ i, (w i : ℝ) ^ (2 * d i)) * ((s * m : ℕ) : ℝ) ^ (∑ i, d i) ≤
            (lineBundleSectionFinrank k
              ((LineBundleClass.pullback (weightedAbelianDifference e w).left
                (differenceTargetClass (n := n) (LineBundleClass.mk L))) ^ (s * m) /
                  weightedFactorClass e w (LineBundleClass.mk L) ^ t) : ℝ) := by
  apply exists_uniform_weighted_sections_of_finite_open hn d hD hd e hIntegral L hL hLA hSym hCube
  have hX (i : Fin (n + 1)) : IsProper (X i).hom := by
    rw [← Over.w (e i)]
    infer_instance
  let Y (i : Fin (n + 1)) := (FΩ).obj (X i)
  have hYP (i) : IsProper (Y i).hom := by
    have : IsProper (X i).hom := hX i
    exact inferInstanceAs (IsProper (pullback.snd (X i).hom (Spec.algebraMap k Ω)))
  have hYI (i) : IsIntegral (Y i).left := by
    have : GeometricallyIntegral (X i).hom := hIntegral i
    have : GeometricallyIntegral (Y i).hom :=
      inferInstanceAs (GeometricallyIntegral (pullback.snd (X i).hom (Spec.algebraMap k Ω)))
    exact GeometricallyIntegral.isIntegral_of_subsingleton (Y i).hom
  have hIrr (i : Fin n) : IsIrreducible (Set.range ((FΩ).map (e i.succ)).left) := by
    have : IsIntegral (Y i.succ).left := hYI i.succ
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (Y i.succ).left).image _
      ((FΩ).map (e i.succ)).left.continuous.continuousOn
  have hP₀ : IsProper (Y 0).hom := hYP 0
  have hI₀ : IsIntegral (Y 0).left := hYI 0
  have hJ : JacobsonSpace (Y 0).left := LocallyOfFiniteType.jacobsonSpace (Y 0).hom
  obtain ⟨y, _, hy⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty : (Set.univ : Set (Y 0).left).Nonempty) isOpen_univ.isLocallyClosed
  obtain ⟨s, hs, _⟩ := exists_rational_section_of_isClosed (Y 0).hom y hy
  let x₀ : 𝟙_ (Over SΩ) ⟶ Y 0 := Over.homMk s hs
  have hDim : topologicalKrullDim (Y 0).left ≤ (n : WithBot ℕ∞) := by
    have : IsProper (X 0).hom := hX 0
    have h := topologicalKrullDim_pullback_Spec_map_of_field (L := Ω) (X 0).hom
    exact h.trans_le ((hd 0).trans_le (by exact_mod_cast hDim₀))
  exact exists_finite_open_groundField_weightedAbelianDifference (L := Ω) J e (fun _ => 1)
    (fun _ => by simpa only [Nat.cast_one] using (isUnit_one : IsUnit (1 : Ω))) x₀ hDim hIrr hStab

end FiniteStabilizer

end
end GonalityDensity

#print axioms GonalityDensity.exists_uniform_weighted_sections_of_finite_open
#print axioms GonalityDensity.exists_uniform_weighted_sections_of_finite_stabilizers
