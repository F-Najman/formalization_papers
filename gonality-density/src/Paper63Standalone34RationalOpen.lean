import Paper63Standalone34Model
import Paper63Standalone34RationalLocalization
import Theorem13bOpenFibres

/-! # The rational modular open in the generic fibre of the arithmetic normalization -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open SectionFive.GoodPrime Theorem13 TheoremTwelve.ArithmeticFull
open IgusaTameAction IgusaFullLevelUniversal IgusaAuxiliaryModuli IgusaPrincipalMass
open scoped MatrixGroups

namespace Paper63Standalone34

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private abbrev affineCover {X : Scheme} [IsAffine X] {H : Type} [Group H]
    (σ : H →* Aut X) : InvariantQuotient.HasInvariantAffineCover σ :=
  InvariantQuotient.hasInvariantAffineCover_of_isAffine

private def quotientAffineIso {X : Scheme} [IsAffine X] {H : Type} [Group H] [Finite H]
    (σ : H →* Aut X) : InvariantQuotient.quotient σ ≅ affineSchemeQuotient σ := by
  let q := InvariantQuotient.projection σ (affineCover σ)
  let a := InvariantQuotient.desc σ (affineSchemeQuotientπ σ) (affineSchemeQuotientπ_invariant σ)
  let hex := (affineSchemeQuotient_universal σ q
    (InvariantQuotient.asIso_hom_projection (affineCover σ))).exists
  let b := hex.choose
  have hb : affineSchemeQuotientπ σ ≫ b = q := hex.choose_spec
  have ha : q ≫ a = affineSchemeQuotientπ σ :=
    InvariantQuotient.projection_desc (affineCover σ) _ _
  refine ⟨a, b, ?_, ?_⟩
  · apply InvariantQuotient.hom_ext (affineCover σ)
    change q ≫ a ≫ b = q ≫ 𝟙 _
    rw [← Category.assoc, ha, hb, Category.comp_id]
  · apply (cancel_epi (affineSchemeQuotientπ σ)).mp
    rw [← Category.assoc, hb, ha, Category.comp_id]

@[reassoc] private theorem quotientAffineIso_projection
    {X : Scheme} [IsAffine X] {H : Type} [Group H] [Finite H] (σ : H →* Aut X) :
    InvariantQuotient.projection σ (affineCover σ) ≫ (quotientAffineIso σ).hom =
      affineSchemeQuotientπ σ := by
  change InvariantQuotient.projection σ (affineCover σ) ≫
    InvariantQuotient.desc σ (affineSchemeQuotientπ σ) (affineSchemeQuotientπ_invariant σ) =
    affineSchemeQuotientπ σ
  exact InvariantQuotient.projection_desc (affineCover σ) _ _

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
  (hg : ¬ p ∣ N) (hl : 4 ≤ N)

local notation "R" => DVR p
local notation "η" => Spec.algebraMap R ℚ
local notation "u" => arithmeticOpenStructure N p G hg hl
local notation "f" => arithmeticXGStructure N p G hg hl
local notation "j" => Scheme.Hom.toNormalization (coarseProjectiveJ N p G hg hl)
local notation "Q" => arithmeticCoarseProjection N G p hg hl
local notation "q" => coarseProjection (hnQ N) (h3 N hl) G
local notation "π" => rationalCoarseStructure N G hl
local notation "F" => fieldProjection N (goodPrimeLevel N p hg) η (hnQ N) (h3 N hl)
local notation "V" => goodPrimeFamily N p hg hl
local notation "σ" => arithmeticAction N (goodPrimeLevel N p hg) (h3 N hl) G
local notation "τ" => fullAction (hnQ N) (h3 N hl) G

local instance : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv

private theorem arithmeticCoarseProjection_over : Q ≫ u = (V).structureMap := by
  rw [arithmeticOpenStructure, ← Category.assoc, coarseAffineJ_comp, goodPrimeAffineJ_over]

private theorem normalization_open_over : j ≫ f = u := by
  change j ≫ (coarseProjectiveJ N p G hg hl).fromNormalization ≫ _ = _
  rw [Scheme.Hom.toNormalization_fromNormalization_assoc, coarseProjectiveJ, Category.assoc,
    projectiveLine.polynomialChartι_over]

private theorem fieldProjection_cartesian :
    IsPullback F (Over.hom (fullLevelSchemeOver ℚ N (hnQ N) (h3 N hl)))
      (V).structureMap η := by
  let e := fieldIso N (goodPrimeLevel N p hg) η (hnQ N) (h3 N hl)
  refine (IsPullback.of_hasPullback (V).structureMap η).of_iso' e.symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, fieldProjection]
    rfl
  · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
    rw [← fieldIso_over N (goodPrimeLevel N p hg) η (hnQ N) (h3 N hl), Iso.inv_hom_id_assoc]

private theorem rationalOpenCartesian :
    ∃ e : rationalCoarseOpen N G hl ≅ pullback u η,
      q ≫ e.hom ≫ pullback.fst u η = F ≫ Q ∧
      e.hom ≫ pullback.snd u η = π := by
  let _ : IsAffine (V).base := goodPrimeFamily_affine N p hg hl
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_irreducible R
  let _ : IsLocalization.Away r ℚ := hr.isLocalizationAway_fractionRing
  obtain ⟨sQ, tQ, iQ, hsQ, htQ, hiQ, hb⟩ := affineQuotient_localization_cartesian σ τ r
    (V).structureMap (Over.hom (fullLevelSchemeOver ℚ N (hnQ N) (h3 N hl))) F
    (fieldProjection_cartesian N p hg hl) (arithmeticAction_over N _ _ G)
    (fun g ↦ schemeIso_over (hnQ N) (h3 N hl) g.unop.val)
    (fieldProjection_action (goodPrimeLevel N p hg) η (hnQ N) (h3 N hl) G)
  have heq : sQ = u := by
    apply (cancel_epi Q).mp
    exact hsQ.trans (arithmeticCoarseProjection_over N p G hg hl).symm
  subst sQ
  let e := quotientAffineIso τ
  have he : q ≫ e.hom = affineSchemeQuotientπ τ := quotientAffineIso_projection τ
  refine ⟨e ≪≫ hb.isoPullback, ?_, ?_⟩
  · change q ≫ e.hom ≫ hb.isoPullback.hom ≫ pullback.fst u η = F ≫ Q
    rw [IsPullback.isoPullback_hom_fst, ← Category.assoc q, he, hiQ]
  · apply InvariantQuotient.hom_ext (affineCover τ)
    change q ≫ (e.hom ≫ hb.isoPullback.hom) ≫ pullback.snd u η = q ≫ π
    rw [Category.assoc, IsPullback.isoPullback_hom_snd, ← Category.assoc q, he, htQ,
      coarseProjection_structure]

/-- The noncuspidal modular open over ℚ is the generic fibre of the integral
coarse quotient on the finite-j chart. -/
def rationalOpenComparison : rationalCoarseOpen N G hl ≅ pullback u η :=
  (rationalOpenCartesian N p G hg hl).choose

@[reassoc] theorem rationalOpenComparison_full :
    q ≫ (rationalOpenComparison N p G hg hl).hom ≫ pullback.fst u η = F ≫ Q :=
  (rationalOpenCartesian N p G hg hl).choose_spec.1

@[reassoc] theorem rationalOpenComparison_over :
    (rationalOpenComparison N p G hg hl).hom ≫ pullback.snd u η = π :=
  (rationalOpenCartesian N p G hg hl).choose_spec.2

private def genericOpenOver : Over.mk u ⟶ Over.mk f :=
  Over.homMk j (normalization_open_over N p G hg hl)

private theorem open_comparison_factor :
    rationalCoarseToGeneric N p G hg hl =
      (rationalOpenComparison N p G hg hl).hom ≫
        ((Over.pullback η).map (genericOpenOver N p G hg hl)).left ≫
          (pullbackSymmetry f η).hom := by
  let e := rationalOpenComparison N p G hg hl
  let a := genericOpenOver N p G hg hl
  let v := ((Over.pullback η).map a).left
  let b := pullbackSymmetry f η
  have hv := Over.isPullback_pullback_map_left η a
  apply pullback.hom_ext
  · change rationalCoarseToGeneric N p G hg hl ≫ pullback.fst η f =
      (e.hom ≫ v ≫ b.hom) ≫ pullback.fst η f
    have hb : b.hom ≫ pullback.fst η f = pullback.snd f η :=
      pullbackSymmetry_hom_comp_fst f η
    have hv₁ : v ≫ pullback.snd f η = pullback.snd u η := Over.w _
    simp only [rationalCoarseToGeneric_over, Category.assoc, hb, hv₁, e,
      rationalOpenComparison_over]
  · apply InvariantQuotient.hom_ext (affineCover τ)
    change q ≫ rationalCoarseToGeneric N p G hg hl ≫ pullback.snd η f =
      q ≫ (e.hom ≫ v ≫ b.hom) ≫ pullback.snd η f
    have hb : b.hom ≫ pullback.snd η f = pullback.fst f η :=
      pullbackSymmetry_hom_comp_snd f η
    have hv₂ : v ≫ pullback.fst f η = pullback.fst u η ≫ j := hv.w
    simp only [Category.assoc, rationalCoarseToGeneric, pullback.lift_snd,
      coarseToArithmetic_full, hb, hv₂, e, rationalOpenComparison_full_assoc]

/-- The rational modular open embeds as the finite-j open of the generic fibre of
the local arithmetic normalization, for every good prime at the same fine level. -/
theorem rationalCoarseToGeneric_isOpenImmersion :
    IsOpenImmersion (rationalCoarseToGeneric N p G hg hl) := by
  let a := genericOpenOver N p G hg hl
  have hi : IsOpenImmersion (((Over.pullback η).map a).left) :=
    MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left η a).flip
      (arithmeticXG_openImmersion N p G hg hl)
  rw [open_comparison_factor]
  exact inferInstanceAs (IsOpenImmersion ((rationalOpenComparison N p G hg hl).hom ≫
    ((Over.pullback η).map a).left ≫ (pullbackSymmetry f η).hom))

/-- The noncuspidal rational open is schematically dense in the rational model. -/
theorem rationalCoarseToGeneric_isDominant :
    IsDominant (rationalCoarseToGeneric N p G hg hl) := by
  let a := genericOpenOver N p G hg hl
  let v := ((Over.pullback η).map a).left
  have hProper : IsProper f := arithmeticXG_proper N p G hg hl
  have hOpen : IsOpenImmersion j := arithmeticXG_openImmersion N p G hg hl
  have hNoeth : IsLocallyNoetherian (arithmeticXG N p G hg hl) :=
    LocallyOfFiniteType.isLocallyNoetherian f
  have hQc : QuasiCompact a.left := by
    change QuasiCompact j
    infer_instance
  have hDom : IsSchemeTheoreticallyDominant a.left := by
    change IsSchemeTheoreticallyDominant j
    infer_instance
  have hη : IsOpenImmersion η := isOpenImmersion_Spec_map_fractionRing R ℚ
  have hFlat : Flat η := inferInstance
  have pb := (Over.isPullback_pullback_map_left η a).flip
  have hDomV : IsSchemeTheoreticallyDominant v := IsSchemeTheoreticallyDominant.of_isPullback pb
  have hQcV : QuasiCompact v := MorphismProperty.of_isPullback pb hQc
  have hDomV' : IsDominant v := inferInstance
  rw [open_comparison_factor]
  let e := rationalOpenComparison N p G hg hl
  let b := pullbackSymmetry f η
  change IsDominant (e.hom ≫ v ≫ b.hom)
  have he : IsIso e.hom := inferInstance
  have hb : IsIso b.hom := inferInstance
  rw [MorphismProperty.cancel_left_of_respectsIso @IsDominant,
    MorphismProperty.cancel_right_of_respectsIso @IsDominant]
  exact hDomV'

#print axioms rationalOpenComparison
#print axioms rationalOpenComparison_full
#print axioms rationalCoarseToGeneric_isOpenImmersion
#print axioms rationalCoarseToGeneric_isDominant

end
end Paper63Standalone34
