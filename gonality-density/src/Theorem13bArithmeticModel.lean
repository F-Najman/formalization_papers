import Theorem13bArithmeticJ

/-! # The finite arithmetic coarse modular compactification over the projective j-line -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open SectionFive.GoodPrime TheoremTwelve.ArithmeticFull IgusaAuxiliaryModuli
open scoped MatrixGroups
namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- An invariant finite map to a Noetherian affine scheme stays finite on the quotient. -/
private theorem exists_finite_quotient_map {R : Type} [CommRing R] [IsNoetherianRing R]
    {X : Scheme} {H : Type} [Group H] [Finite H] (σ : H →* Aut X)
    (f : X ⟶ Spec (.of R)) [IsFinite f] (hf : ∀ h, (σ h).asIso.hom ≫ f = f) :
    ∃ j : affineSchemeQuotient σ ⟶ Spec (.of R), IsFinite j ∧ affineSchemeQuotientπ σ ≫ j = f := by
  let _ := Scheme.globalSectionsMulSemiringAction σ
  let A := Γ(X,⊤)
  let C := FixedPoints.subring A H
  let φ := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  let ψ : R →+* C := φ.codRestrict C (by
    intro r h
    have e := congrArg Scheme.Hom.appTop (hf h⁻¹)
    rw [Scheme.Hom.comp_appTop] at e
    exact congrArg (fun t : Γ(Spec (.of R),⊤) ⟶ A ↦ t ((Scheme.ΓSpecIso (.of R)).inv r)) e)
  let _ := φ.toAlgebra
  let _ := ψ.toAlgebra
  have : Module.Finite R A := RingHom.Finite.comp f.finite_appTop
    (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).surjective)
  let b : C →ₐ[R] A := { toRingHom := C.subtype, commutes' := fun _ ↦ rfl }
  have hψ : ψ.Finite := Module.Finite.of_injective b.toLinearMap (fun x y e ↦ Subtype.ext e)
  refine ⟨Spec.map (CommRingCat.ofHom ψ), (IsFinite.SpecMap_iff _).mpr hψ, ?_⟩
  change (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom C.subtype)) ≫ Spec.map (CommRingCat.ofHom ψ) = f
  rw [Category.assoc, ← Spec.map_comp]
  change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) = f
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
  (hg : ¬ p ∣ N) (hl : 4 ≤ N)
local notation "R" => DVR p
local notation "U" => arithmeticCoarseOpen N G p hg hl
local instance : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv

private theorem finiteJ_exists :
    ∃ j : U ⟶ Spec (.of (Polynomial R)), IsFinite j ∧ arithmeticCoarseProjection N G p hg hl ≫ j =
      goodPrimeAffineJ N p hg hl :=
  exists_finite_quotient_map (arithmeticAction N (goodPrimeLevel N p hg) ((by decide : 3 ≤ 4).trans hl) G)
    (goodPrimeAffineJ N p hg hl) (arithmeticJ_invariant N p hg hl G)

def coarseAffineJ : U ⟶ Spec (.of (Polynomial R)) := (finiteJ_exists N p G hg hl).choose

theorem coarseAffineJ_finite : IsFinite (coarseAffineJ N p G hg hl) := (finiteJ_exists N p G hg hl).choose_spec.1

theorem coarseAffineJ_comp : arithmeticCoarseProjection N G p hg hl ≫ coarseAffineJ N p G hg hl =
    goodPrimeAffineJ N p hg hl := (finiteJ_exists N p G hg hl).choose_spec.2

abbrev coarseProjectiveJ : U ⟶ projectiveLine R :=
  coarseAffineJ N p G hg hl ≫ projectiveLine.polynomialChartι R 0

/-- The arithmetic model obtained by normalizing the projective j-line in the coarse open. -/
abbrev arithmeticXG := (coarseProjectiveJ N p G hg hl).normalization

private theorem coarseJ_affine : IsAffineHom (coarseProjectiveJ N p G hg hl) :=
  IsAffineHom.of_comp _ (projectiveLine R ↘ Spec (.of R))

theorem coarseOpen_reduced : AlgebraicGeometry.IsReduced U := by
  let f := (goodPrimeFamily N p hg hl).structureMap
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsRegular (goodPrimeFamily N p hg hl).base := IsRegular.of_smooth f
  have : AlgebraicGeometry.IsReduced (goodPrimeFamily N p hg hl).base := isReduced_of_isReduced_stalk _
  let σ := arithmeticAction N (goodPrimeLevel N p hg) ((by decide : 3 ≤ 4).trans hl) G
  let _ := Scheme.globalSectionsMulSemiringAction σ
  have : _root_.IsReduced (FixedPoints.subring Γ((goodPrimeFamily N p hg hl).base, ⊤) Gᵐᵒᵖ) :=
    isReduced_of_injective (FixedPoints.subring Γ((goodPrimeFamily N p hg hl).base, ⊤) Gᵐᵒᵖ).subtype Subtype.val_injective
  change AlgebraicGeometry.IsReduced (Spec (.of (FixedPoints.subring Γ((goodPrimeFamily N p hg hl).base, ⊤) Gᵐᵒᵖ)))
  infer_instance

theorem arithmeticXG_finite : IsFinite (coarseProjectiveJ N p G hg hl).fromNormalization := by
  have := coarseAffineJ_finite N p G hg hl
  have := coarseJ_affine N p G hg hl
  have := coarseOpen_reduced N p G hg hl
  have : LocallyOfFiniteType (coarseProjectiveJ N p G hg hl) :=
    inferInstanceAs (LocallyOfFiniteType (coarseAffineJ N p G hg hl ≫ projectiveLine.polynomialChartι R 0))
  have : Ring.IsJapanese R := Ring.isJapanese_of_isLocalization (prime p).asIdeal.primeCompl R
  have : Ring.IsNagata (Polynomial R) := Ring.IsNagata.polynomial_of_isPrincipalIdealRing
  exact projectiveLine.isFinite_fromNormalization _

abbrev arithmeticXGStructure : arithmeticXG N p G hg hl ⟶ Spec (.of R) :=
  (coarseProjectiveJ N p G hg hl).fromNormalization ≫ (projectiveLine R ↘ Spec (.of R))

set_option backward.isDefEq.respectTransparency true in
theorem arithmeticXG_proper : IsProper (arithmeticXGStructure N p G hg hl) := by
  have := arithmeticXG_finite N p G hg hl
  unfold arithmeticXGStructure
  infer_instance

theorem arithmeticXG_openImmersion : IsOpenImmersion (coarseProjectiveJ N p G hg hl).toNormalization := by
  have := coarseAffineJ_finite N p G hg hl
  have := coarseJ_affine N p G hg hl
  have : LocallyQuasiFinite (coarseProjectiveJ N p G hg hl) :=
    inferInstanceAs (LocallyQuasiFinite (coarseAffineJ N p G hg hl ≫ projectiveLine.polynomialChartι R 0))
  have : LocallyOfFiniteType (coarseProjectiveJ N p G hg hl) :=
    inferInstanceAs (LocallyOfFiniteType (coarseAffineJ N p G hg hl ≫ projectiveLine.polynomialChartι R 0))
  infer_instance

/-- The arithmetic quotient compactification is flat over the good-prime DVR. -/
theorem arithmeticXG_flat : Flat (arithmeticXGStructure N p G hg hl) := by
  let q := arithmeticCoarseProjection N G p hg hl
  let n := (coarseProjectiveJ N p G hg hl).toNormalization
  let f := arithmeticXGStructure N p G hg hl
  have : IsFinite q := arithmeticCoarseProjection_finite N G p hg hl
  have := coarseOpen_reduced N p G hg hl
  have : IsAffine (family N (goodPrimeLevel N p hg) ((by decide : 3 ≤ 4).trans hl)).base := goodPrimeFamily_affine N p hg hl
  have : Surjective q := inferInstanceAs (Surjective (affineSchemeQuotientπ _))
  have : IsSchemeTheoreticallyDominant q := (isSchemeTheoreticallyDominant_iff_isDominant q).mpr inferInstance
  have : Flat (q ≫ n ≫ f) := by
    change Flat (q ≫ n ≫ (coarseProjectiveJ N p G hg hl).fromNormalization ≫ _)
    rw [show n ≫ (coarseProjectiveJ N p G hg hl).fromNormalization ≫ _ = _ from
      Scheme.Hom.toNormalization_fromNormalization_assoc _ _]
    change Flat (arithmeticCoarseProjection N G p hg hl ≫ (coarseAffineJ N p G hg hl ≫ projectiveLine.polynomialChartι R 0) ≫ _)
    rw [Category.assoc, projectiveLine.polynomialChartι_over, ← Category.assoc, coarseAffineJ_comp, goodPrimeAffineJ_over]
    have : Smooth (goodPrimeFamily N p hg hl).structureMap := (goodPrimeFamily_smooth N p hg hl).smooth
    infer_instance
  have : Flat (n ≫ f) := q.flat_of_isSchemeTheoreticallyDominant_of_flat_comp _
  exact n.flat_of_isSchemeTheoreticallyDominant_of_flat_comp _

#print axioms arithmeticXG_flat
#print axioms arithmeticXG_finite
#print axioms arithmeticXG_proper
#print axioms arithmeticXG_openImmersion
end
end Theorem13
