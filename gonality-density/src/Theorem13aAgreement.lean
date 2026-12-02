import Theorem11
import Theorem12GammaOneFibres

/-! # The supersingular agreement set in the geometric prime residue fibre of X₁(N) -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry NajmanSupersingular NajmanSupersingular.YOneModel
open TheoremTwelve SectionFive

namespace Theorem13
noncomputable section

variable {k K : Type} [Field k] [Field K] [IsAlgClosed K] (p N : ℕ)
  [Fact p.Prime] [NeZero N] [CharP k p] [CharP K p]
  (g : baseField K ⟶ baseField k) {C₀ : Scheme} (c₀ : C₀ ⟶ baseField k)
  [IsProper c₀] [SmoothOfRelativeDimension 1 c₀] [GeometricallyIntegral c₀]
  (i₀ : geometricCurve N k ⟶ C₀) [IsOpenImmersion i₀]
  (hi₀ : i₀ ≫ c₀ = structureMap N k)

local notation "C" => (pullback c₀ g : Scheme)
local notation "c" => pullback.snd c₀ g

set_option backward.isDefEq.respectTransparency false in
include hi₀ in
/-- All supersingular sections give distinct agreement points on one compactification,
for one geometric diamond automorphism. -/
theorem exists_supersingular_agreement (hp : Nat.card k = p) (hN : 4 ≤ N)
    (hgood : ¬ p ∣ N) :
    ∃ (T : Finset {x : baseField K ⟶ C // x ≫ c = 𝟙 _}) (τ : C ≅ C),
      (T.card : ℚ) = ((p : ℚ) - 1) * primitiveCount N / 24 ∧
      τ.hom ≫ c = c ∧
      ∀ x ∈ T, x.val ≫ τ.hom = x.val ≫ primeGeometricFrobeniusIterate c₀ g hp 2 := by
  classical
  have hnK : (N : K) ≠ 0 := (not_congr (CharP.cast_eq_zero_iff K p N)).mpr hgood
  have prime := (Fact.out : p.Prime)
  have hc := prime.coprime_iff_not_dvd.mpr hgood
  let S := SupersingularSections hnK hN p
  have count := card_supersingularSections hnK hN p
  have hpos : 0 < primitiveCount N := primitiveCount_pos (by omega)
  have hpQ : (1 : ℚ) < p := by exact_mod_cast prime.one_lt
  have hcard : 0 < (Nat.card S : ℚ) := by
    change 0 < (Nat.card (SupersingularSections hnK hN p) : ℚ)
    rw [count]
    positivity
  have : Finite S := Nat.finite_of_card_ne_zero (fun h ↦ by
    rw [h, Nat.cast_zero] at hcard
    exact hcard.false)
  let _ : Fintype S := Fintype.ofFinite S
  have : Nonempty S := Finite.card_pos_iff.mp (by exact_mod_cast hcard)
  let U := geometricCurve N K
  let a : Over.mk (structureMap N k) ⟶ Over.mk c₀ := Over.homMk i₀ hi₀
  let b := ((Over.pullback g).map a).left
  have : IsOpenImmersion b := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (Over.isPullback_pullback_map_left g a).flip (inferInstanceAs (IsOpenImmersion i₀))
  let φ := (isPullback_baseChangeProjection N g).isoPullback
  let i : U ⟶ C := φ.hom ≫ b
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (φ.hom ≫ b))
  have hi : i ≫ c = structureMap N K := by
    rw [show i = φ.hom ≫ b from rfl, Category.assoc, show b ≫ c = _ from Over.w ((Over.pullback g).map a)]
    exact (isPullback_baseChangeProjection N g).isoPullback_hom_snd
  have hi₁ : i ≫ pullback.fst c₀ g = baseChangeProjection N g ≫ i₀ := by
    have H : b ≫ pullback.fst c₀ g = pullback.fst (structureMap N k) g ≫ i₀ := by simp [b, a]
    rw [show i = φ.hom ≫ b from rfl, Category.assoc, H, ← Category.assoc]
    rw [(isPullback_baseChangeProjection N g).isoPullback_hom_fst]
  have hF : frobeniusPower N K p 2 ≫ i = i ≫ primeGeometricFrobeniusIterate c₀ g hp 2 := by
    apply pullback.hom_ext
    · change (frobeniusPower N K p 2 ≫ i) ≫ pullback.fst c₀ g = (i ≫ _) ≫ pullback.fst c₀ g
      simp only [Category.assoc, hi₁, primeGeometricFrobeniusIterate_fst]
      rw [← Category.assoc, frobeniusPower_isBaseChange_of_primeCard N g p hp 2,
        Category.assoc, Scheme.iterateFrobenius_naturality _ (Scheme.natCast_eq_zero_of_hom c₀ (Scheme.natCast_spec_eq_zero (CommRingCat.of k))) i₀ 2,
        ← Category.assoc, ← hi₁, Category.assoc]
    · change (frobeniusPower N K p 2 ≫ i) ≫ c = (i ≫ _) ≫ c
      simp only [Category.assoc, hi, primeGeometricFrobeniusIterate_snd, frobeniusPower_over]
  have : IsIntegral C := GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback c₀ g)
  have : Nonempty U := ⟨(Classical.arbitrary S).val (IsLocalRing.closedPoint K)⟩
  have : IsIntegral U := AlgebraicGeometry.isIntegral_of_isOpenImmersion i
  let _ : (C).Over (baseField K) := ⟨c⟩
  let _ : U.Over (baseField K) := ⟨structureMap N K⟩
  have : IsProper (C ↘ baseField K) := inferInstanceAs (IsProper c)
  have : SmoothOfRelativeDimension 1 (C ↘ baseField K) := inferInstanceAs (SmoothOfRelativeDimension 1 c)
  have : (C).IsCurveOver K := Scheme.IsCurveOver.of_smooth K C
  have : Smooth (C ↘ baseField K) := SmoothOfRelativeDimension.smooth 1 _
  have : i.IsOver (baseField K) := ⟨hi⟩
  let δ := diamondIso (baseField K) hN p hc
  have : δ.hom.IsOver (baseField K) := ⟨(diamondFamilyIso (baseField K) hN p hc).hom.base_structureMap⟩
  obtain ⟨τ, hτ, hδ⟩ := exists_extending_automorphism_of_isSmoothCurveOver (K := K) i δ
  have hs (x : S) : x.val ≫ structureMap N K = 𝟙 _ := by
    obtain ⟨W, hx⟩ := x.property
    exact section_of_mem_gammaOneClassifiedPoints _ hnK hN ⟨x.val, hx⟩
  let emb : S ↪ {x : baseField K ⟶ C // x ≫ c = 𝟙 _} :=
    ⟨fun x ↦ ⟨x.val ≫ i, by rw [Category.assoc, hi, hs]⟩,
      fun x y h ↦ Subtype.ext ((cancel_mono i).mp (congrArg Subtype.val h))⟩
  refine ⟨Finset.univ.map emb, τ, ?_, hτ.comp_over, ?_⟩
  · simpa only [Finset.card_map, Finset.card_univ, Nat.card_eq_fintype_card] using count
  · intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hy
    change (x.val ≫ i) ≫ τ.hom = (x.val ≫ i) ≫ _
    rw [Category.assoc, hδ, ← Category.assoc, ← frobenius_agrees_on_supersingularSections hnK hN p hc x,
      Category.assoc, hF]
    simp only [i, Category.assoc]
#print axioms exists_supersingular_agreement

end
end Theorem13
