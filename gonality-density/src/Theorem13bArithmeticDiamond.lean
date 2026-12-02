import Theorem13bArithmeticModel

/-! # The scalar diamond on the arithmetic compactified coarse quotient -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open SectionFive.GoodPrime TheoremTwelve.ArithmeticFull IgusaAuxiliaryModuli
open scoped MatrixGroups
namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private def descendMap {X : Scheme} [IsAffine X] {H : Type} [Group H] [Finite H]
    (σ : H →* Aut X) (a : X ⟶ X) (ha : ∀ h, (σ h).asIso.hom ≫ a = a ≫ (σ h).asIso.hom) :
    affineSchemeQuotient σ ⟶ affineSchemeQuotient σ :=
  (affineSchemeQuotient_universal σ (a ≫ affineSchemeQuotientπ σ) (by
    intro h
    rw [← Category.assoc, ha, Category.assoc, affineSchemeQuotientπ_invariant])).exists.choose

@[reassoc] private theorem descendMap_fac {X : Scheme} [IsAffine X] {H : Type} [Group H] [Finite H]
    (σ : H →* Aut X) (a : X ⟶ X) (ha : ∀ h, (σ h).asIso.hom ≫ a = a ≫ (σ h).asIso.hom) :
    affineSchemeQuotientπ σ ≫ descendMap σ a ha = a ≫ affineSchemeQuotientπ σ :=
  (affineSchemeQuotient_universal σ (a ≫ affineSchemeQuotientπ σ) (by
    intro h
    rw [← Category.assoc, ha, Category.assoc, affineSchemeQuotientπ_invariant])).exists.choose_spec

/-- An automorphism over the j-line acts on its relative normalization. -/
private def normalizeMap {X J : Scheme} (f : X ⟶ J) [QuasiCompact f] [QuasiSeparated f]
    (a : X ⟶ X) (ha : a ≫ f = f) : f.normalization ⟶ f.normalization :=
  f.normalizationDesc (a ≫ f.toNormalization) f.fromNormalization (by simpa using ha.symm)

@[reassoc] private theorem to_normalizeMap {X J : Scheme} (f : X ⟶ J) [QuasiCompact f] [QuasiSeparated f]
    (a : X ⟶ X) (ha : a ≫ f = f) :
    f.toNormalization ≫ normalizeMap f a ha = a ≫ f.toNormalization :=
  f.toNormalization_normalizationDesc _ _ _

@[reassoc] private theorem normalizeMap_from {X J : Scheme} (f : X ⟶ J) [QuasiCompact f] [QuasiSeparated f]
    (a : X ⟶ X) (ha : a ≫ f = f) :
    normalizeMap f a ha ≫ f.fromNormalization = f.fromNormalization :=
  f.normalizationDesc_comp _ _ _

private def normalizeIso {X J : Scheme} (f : X ⟶ J) [QuasiCompact f] [QuasiSeparated f]
    (a : X ≅ X) (ha : a.hom ≫ f = f) : f.normalization ≅ f.normalization where
  hom := normalizeMap f a.hom ha
  inv := normalizeMap f a.inv (by rw [← ha, a.inv_hom_id_assoc]; exact ha.symm)
  hom_inv_id := by
    apply Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization
    · simp [to_normalizeMap, to_normalizeMap_assoc]
    · simp [normalizeMap_from]
    · simp
  inv_hom_id := by
    apply Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization
    · simp [to_normalizeMap, to_normalizeMap_assoc]
    · simp [normalizeMap_from]
    · simp

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
  (hg : ¬ p ∣ N) (hl : 4 ≤ N)
private abbrev h3 := (by decide : 3 ≤ 4).trans hl
private abbrev σ := arithmeticAction N (goodPrimeLevel N p hg) (h3 N hl) G
private abbrev allAction := ((EllObj.forget _ ⋙ Over.forget _).mapAut _).comp
  ((represents N (goodPrimeLevel N p hg) (h3 N hl)).autMulHom.comp (ModuliProblem.gammaAction _ N))
private abbrev scalar (u : (ZMod N)ˣ) := (allAction N p hg hl)
  (MulOpposite.op (Matrix.GeneralLinearGroup.scalar (Fin 2) u))
private local instance : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv


private theorem commutes_scalar (u : (ZMod N)ˣ) (h : Gᵐᵒᵖ) :
    ((σ N p G hg hl) h).asIso.hom ≫ (scalar N p hg hl u).asIso.hom =
      (scalar N p hg hl u).asIso.hom ≫ ((σ N p G hg hl) h).asIso.hom := by
  let m := Matrix.GeneralLinearGroup.scalar (Fin 2) u
  have he : MulOpposite.op m * MulOpposite.op h.unop.val = MulOpposite.op h.unop.val * MulOpposite.op m :=
    MulOpposite.unop_injective (Matrix.GeneralLinearGroup.scalar_commute u h.unop.val).symm
  have H := congrArg (allAction N p hg hl) he
  simp only [map_mul] at H
  exact congrArg (fun z ↦ z.asIso.hom) H

private def affineDiamondMap (u : (ZMod N)ˣ) : arithmeticCoarseOpen N G p hg hl ⟶ arithmeticCoarseOpen N G p hg hl := by
  let _ : IsAffine (family N (goodPrimeLevel N p hg) (h3 N hl)).base := goodPrimeFamily_affine N p hg hl
  exact descendMap (σ N p G hg hl) (scalar N p hg hl u).asIso.hom (commutes_scalar N p G hg hl u)

private theorem affineDiamond_inverse (u v : (ZMod N)ˣ) (h : u * v = 1) :
    affineDiamondMap N p G hg hl u ≫ affineDiamondMap N p G hg hl v = 𝟙 _ := by
  let _ : IsAffine (family N (goodPrimeLevel N p hg) (h3 N hl)).base := goodPrimeFamily_affine N p hg hl
  apply (cancel_epi (affineSchemeQuotientπ (σ N p G hg hl))).mp
  rw [affineDiamondMap, affineDiamondMap, descendMap_fac_assoc, descendMap_fac, ← Category.assoc, Category.comp_id]
  have H : scalar N p hg hl v * scalar N p hg hl u = 1 := by
    change (allAction N p hg hl) _ * (allAction N p hg hl) _ = _
    rw [← map_mul, ← MulOpposite.op_mul, ← map_mul, h, map_one, MulOpposite.op_one, map_one]
  rw [show (scalar N p hg hl u).asIso.hom ≫ (scalar N p hg hl v).asIso.hom = 𝟙 _ from congrArg (fun a ↦ a.asIso.hom) H]
  exact Category.id_comp _

private def affineDiamond (u : (ZMod N)ˣ) : arithmeticCoarseOpen N G p hg hl ≅ arithmeticCoarseOpen N G p hg hl where
  hom := affineDiamondMap N p G hg hl u
  inv := affineDiamondMap N p G hg hl u⁻¹
  hom_inv_id := affineDiamond_inverse N p G hg hl _ _ (mul_inv_cancel _)
  inv_hom_id := affineDiamond_inverse N p G hg hl _ _ (inv_mul_cancel _)

private theorem affineDiamond_over (u : (ZMod N)ˣ) :
    (affineDiamond N p G hg hl u).hom ≫ coarseProjectiveJ N p G hg hl = coarseProjectiveJ N p G hg hl := by
  let _ : IsAffine (family N (goodPrimeLevel N p hg) (h3 N hl)).base := goodPrimeFamily_affine N p hg hl
  apply (cancel_epi (affineSchemeQuotientπ (σ N p G hg hl))).mp
  change affineSchemeQuotientπ _ ≫ descendMap (σ N p G hg hl) _ (commutes_scalar N p G hg hl u) ≫ (coarseAffineJ N p G hg hl ≫ _) = _
  rw [descendMap_fac_assoc]
  have hf := coarseAffineJ_comp N p G hg hl
  change affineSchemeQuotientπ _ ≫ _ = _ at hf
  rw [← Category.assoc (affineSchemeQuotientπ _), hf, ← Category.assoc]
  let m : (⊤ : Subgroup (GL (Fin 2) (ZMod N))) := ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) u, trivial⟩
  have hi := arithmeticJ_invariant N p hg hl ⊤ (MulOpposite.op m)
  change (scalar N p hg hl u).asIso.hom ≫ _ = _ at hi
  rw [hi]

/-- The arithmetic compactification carries the scalar diamond for every unit of the level ring. -/
def arithmeticXGDiamond (u : (ZMod N)ˣ) : arithmeticXG N p G hg hl ≅ arithmeticXG N p G hg hl := by
  have := coarseAffineJ_finite N p G hg hl
  let f := coarseProjectiveJ N p G hg hl
  have : QuasiCompact f := inferInstanceAs (QuasiCompact (coarseAffineJ N p G hg hl ≫ projectiveLine.polynomialChartι (DVR p) 0))
  have : QuasiSeparated f := inferInstanceAs (QuasiSeparated (coarseAffineJ N p G hg hl ≫ projectiveLine.polynomialChartι (DVR p) 0))
  exact normalizeIso f (affineDiamond N p G hg hl u) (affineDiamond_over N p G hg hl u)

theorem arithmeticXGDiamond_over (u : (ZMod N)ˣ) :
    (arithmeticXGDiamond N p G hg hl u).hom ≫ arithmeticXGStructure N p G hg hl =
      arithmeticXGStructure N p G hg hl := by
  apply normalizeMap_from_assoc _ _ (affineDiamond_over N p G hg hl u)

/-- The arithmetic diamond sends the universal full marking to its scalar multiple
after forgetting to the coarse compactified model. -/
@[reassoc] theorem arithmeticXGDiamond_on_full (u : (ZMod N)ˣ) :
    arithmeticCoarseProjection N G p hg hl ≫ (coarseProjectiveJ N p G hg hl).toNormalization ≫
      (arithmeticXGDiamond N p G hg hl u).hom =
      ((arithmeticAction N (goodPrimeLevel N p hg) (h3 N hl) ⊤)
        (MulOpposite.op ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) u, Subgroup.mem_top _⟩)).asIso.hom ≫
        arithmeticCoarseProjection N G p hg hl ≫ (coarseProjectiveJ N p G hg hl).toNormalization := by
  let _ : IsAffine (family N (goodPrimeLevel N p hg) (h3 N hl)).base := goodPrimeFamily_affine N p hg hl
  have hh : (coarseProjectiveJ N p G hg hl).toNormalization ≫ (arithmeticXGDiamond N p G hg hl u).hom =
      (affineDiamond N p G hg hl u).hom ≫ (coarseProjectiveJ N p G hg hl).toNormalization :=
    to_normalizeMap _ _ (affineDiamond_over N p G hg hl u)
  rw [hh]
  exact descendMap_fac_assoc (σ N p G hg hl) _ (commutes_scalar N p G hg hl u) _

#print axioms arithmeticXGDiamond
#print axioms arithmeticXGDiamond_over
end
end Theorem13
