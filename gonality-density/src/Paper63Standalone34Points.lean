import Paper63Standalone34Model

/-! # The agreement of Frobenius and the scalar diamond in Paper 63 -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open SectionFive SectionFive.GoodPrime Theorem13 Theorem12FullLevel
open IgusaTameAction IgusaPrincipalMass IgusaFullLevelUniversal IgusaMarkedTower
open scoped MatrixGroups

namespace Paper63Standalone34

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option maxRecDepth 1800

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
  (hg : ¬ p ∣ N) (hl : 4 ≤ N)

local notation "R" => DVR p
local notation "κ" => IsLocalRing.ResidueField R
local notation "Ω" => AlgebraicClosure κ
local notation "f" => arithmeticXGStructure N p G hg hl
local notation "η" => Spec.algebraMap R ℚ
local notation "b" => SectionFive.residueExtensionBase («R» := R) («k» := κ)
local notation "g" => Spec.algebraMap κ Ω
local notation "c" => Theorem11.primeResidueStructure p f
local notation "C" => Theorem11.primeGeometricFibre p f

local instance : CharP κ p :=
  charP_of_injective_ringHom («f» := (residueFieldIso p).symm.toRingHom)
    (residueFieldIso p).symm.injective p
local instance : CharP Ω p := charP_of_injective_algebraMap (algebraMap κ Ω).injective p
local instance : DecidableEq Ω := Classical.decEq Ω

local notation "B" => fullLevelBaseChangeProjection g (hk N p hg) (hnΩ N p hg) (h3 N hl)
local notation "q" => coarseProjection (hk N p hg) (h3 N hl) G
local notation "i" => coarseToResidue N p G hg hl
local notation "π" => Over.hom (fullLevelSchemeOver Ω N (hnΩ N p hg) (h3 N hl))

/-- Forgetting the full marking into the geometric residue fibre of the arithmetic model. -/
def geometricFullToXG : fullLevelScheme Ω N ⟶ C :=
  pullback.lift (B ≫ q ≫ i) π (by
    simp only [Category.assoc, coarseToResidue_over, coarseProjection_structure]
    rw [← universalFamily_structureMap κ N (hk N p hg) (h3 N hl),
      ← universalFamily_structureMap Ω N (hnΩ N p hg) (h3 N hl)]
    exact fullLevelBaseChangeProjection_over g (hk N p hg) (hnΩ N p hg) (h3 N hl))

@[reassoc] theorem geometricFullToXG_fst :
    geometricFullToXG N p G hg hl ≫ pullback.fst c g = B ≫ q ≫ i :=
  pullback.lift_fst _ _ _

@[reassoc] theorem geometricFullToXG_snd :
    geometricFullToXG N p G hg hl ≫ pullback.snd c g = π :=
  pullback.lift_snd _ _ _

/-- A point is supersingular when it is the image of a supersingular elliptic curve with
a full marking. All Weil pairings are permitted. -/
def SupersingularPoints :=
  {z : Spec (.of Ω) ⟶ C //
    ∃ (W : SupersingularModel Ω p) (α : MarkingOf N W),
      classifyFullLevel (K := Ω) (N := N) α ≫ geometricFullToXG N p G hg hl = z}

/-- Each supersingular point is a point over the algebraic closure of the residue field. -/
theorem supersingularPoint_over (z : SupersingularPoints N p G hg hl) :
    z.val ≫ Theorem11.primeGeometricStructure p f = 𝟙 _ := by
  obtain ⟨W, α, hα⟩ := z.property
  rw [← hα, Category.assoc, geometricFullToXG_snd]
  exact classifyFullLevel_comp_structure (hnΩ N p hg) (h3 N hl) α

private theorem geometricFullToXG_diamond :
    geometricFullToXG N p G hg hl ≫ (geometricDiamond N p G hg hl).hom =
      (schemeIso (hnΩ N p hg) (h3 N hl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) (u N p hg))).hom ≫
        geometricFullToXG N p G hg hl := by
  apply pullback.hom_ext
  · simp only [Category.assoc, geometricDiamond_fst, geometricFullToXG_fst,
      geometricFullToXG_fst_assoc, coarseToResidue_diamond, coarseDiamond,
      coarseProjection_scalarMap_assoc, schemeIso_baseChangeProjection_assoc]
  · simp only [Category.assoc, geometricDiamond_over, geometricFullToXG_snd,
      schemeIso_over]

private theorem geometricFullToXG_frobenius :
    geometricFullToXG N p G hg hl ≫ Theorem11.primeFrobenius p 2 f =
      fullLevelFrobeniusPower g (hk N p hg) (hnΩ N p hg) (h3 N hl) p
        (by simpa using Theorem11.primeResidue_card p) 2 ≫ geometricFullToXG N p G hg hl := by
  apply pullback.hom_ext
  · simp only [Theorem11.primeFrobenius, Category.assoc, geometricFullToXG_fst,
      geometricFullToXG_fst_assoc, primeGeometricFrobeniusIterate_fst,
      fullLevelFrobeniusPower_projection_assoc]
    change B ≫ q ≫ i ≫ _ = B ≫ _ ≫ q ≫ i
    have hk' := Scheme.natCast_spec_eq_zero (CommRingCat.of κ) (p := p)
    let π₀ : fullLevelScheme κ N ⟶ Spec (.of κ) :=
      (fullLevelSchemeOver κ N (hk N p hg) (h3 N hl)).hom
    have h₁ := Scheme.natCast_eq_zero_of_hom π₀ hk'
    have h₂ := Scheme.natCast_eq_zero_of_hom c hk'
    simpa only [Category.assoc] using
      congrArg (B ≫ ·) (Scheme.iterateFrobenius_naturality h₁ h₂ (q ≫ i) 2).symm
  · simp only [Theorem11.primeFrobenius, Category.assoc, geometricFullToXG_snd,
      primeGeometricFrobeniusIterate_snd]
    rw [← universalFamily_structureMap Ω N (hnΩ N p hg) (h3 N hl), fullLevelFrobeniusPower_over]

/-- The claimed Frobenius identity holds at every supersingular point of the geometric fibre. -/
theorem frobenius_agrees_at_supersingular (z : SupersingularPoints N p G hg hl) :
    z.val ≫ Theorem11.primeFrobenius p 2 f =
      z.val ≫ (geometricDiamond N p G hg hl).hom := by
  obtain ⟨W, α, hα⟩ := z.property
  simp only [← hα, Category.assoc, geometricFullToXG_frobenius, geometricFullToXG_diamond]
  simpa only [Category.assoc] using congrArg (· ≫ geometricFullToXG N p G hg hl)
    (fullLevelFrobeniusSquared_eq_scalar_at_supersingular g (hk N p hg) (hnΩ N p hg)
      (h3 N hl) p (by simpa using Theorem11.primeResidue_card p) W.equation W.supersingular α)

theorem geometricFullToXG_invariant (m : G) :
    (schemeIso (hnΩ N p hg) (h3 N hl) m.val).hom ≫ geometricFullToXG N p G hg hl =
      geometricFullToXG N p G hg hl := by
  apply pullback.hom_ext
  · simp only [Category.assoc, geometricFullToXG_fst,
      schemeIso_baseChangeProjection_assoc, changeMark_projection_assoc]
  · simp only [Category.assoc, geometricFullToXG_snd, schemeIso_over]

#print axioms supersingularPoint_over
#print axioms frobenius_agrees_at_supersingular

end
end Paper63Standalone34
