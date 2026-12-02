import Theorem13bSpecialization
import Theorem13bRational

/-! # The scalar diamond and supersingular points in Paper 63, Lemma 3.4 -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open SectionFive SectionFive.GoodPrime Theorem13 Theorem12FullLevel
open IgusaTameAction IgusaPrincipalMass IgusaFullLevelUniversal IgusaMarkedTower
open scoped MatrixGroups

namespace Paper63Standalone34

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 1800

private def baseDiamondHom {U X S : Scheme} (b : U ⟶ S) (f : X ⟶ S)
    (a : X ⟶ X) (ha : a ≫ f = f) : pullback b f ⟶ pullback b f :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ a)
    (by rw [Category.assoc, ha, pullback.condition])

/-- Base change of an automorphism over the base scheme, with the base map first. -/
private def baseDiamond {U X S : Scheme} (b : U ⟶ S) (f : X ⟶ S)
    (a : X ≅ X) (ha : a.hom ≫ f = f) : pullback b f ≅ pullback b f where
  hom := baseDiamondHom b f a.hom ha
  inv := baseDiamondHom b f a.inv (by rw [← ha, a.inv_hom_id_assoc]; exact ha.symm)
  hom_inv_id := by apply pullback.hom_ext <;> simp [baseDiamondHom, Category.assoc]
  inv_hom_id := by apply pullback.hom_ext <;> simp [baseDiamondHom, Category.assoc]

@[reassoc, simp] private theorem baseDiamond_fst {U X S : Scheme}
    (b : U ⟶ S) (f : X ⟶ S) (a : X ≅ X) (ha : a.hom ≫ f = f) :
    (baseDiamond b f a ha).hom ≫ pullback.fst b f = pullback.fst b f :=
  pullback.lift_fst _ _ _

@[reassoc, simp] private theorem baseDiamond_snd {U X S : Scheme}
    (b : U ⟶ S) (f : X ⟶ S) (a : X ≅ X) (ha : a.hom ≫ f = f) :
    (baseDiamond b f a ha).hom ≫ pullback.snd b f = pullback.snd b f ≫ a.hom :=
  pullback.lift_snd _ _ _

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

abbrev h3 := (by decide : 3 ≤ 4).trans hl
abbrev hnQ : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
abbrev u : (ZMod N)ˣ :=
  ZMod.unitOfCoprime p ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hg)

local instance : CharP κ p :=
  charP_of_injective_ringHom («f» := (residueFieldIso p).symm.toRingHom)
    (residueFieldIso p).symm.injective p
local instance : CharP Ω p := charP_of_injective_algebraMap (algebraMap κ Ω).injective p
local instance : DecidableEq Ω := Classical.decEq Ω

abbrev hnΩ : (N : Ω) ≠ 0 := by
  exact (not_congr (CharP.cast_eq_zero_iff Ω p N)).mpr hg

abbrev hk := primeResidueLevel N p hg

/-- The arithmetic automorphism on the canonical local normalization. -/
abbrev arithmeticDiamond : arithmeticXG N p G hg hl ≅ arithmeticXG N p G hg hl :=
  arithmeticXGDiamond N p G hg hl (u N p hg)

/-- The diamond defined over ℚ, obtained on the generic fibre of the arithmetic normalization. -/
def rationalDiamond : pullback η f ≅ pullback η f :=
  baseDiamond η f (arithmeticDiamond N p G hg hl)
    (arithmeticXGDiamond_over N p G hg hl (u N p hg))

@[reassoc] theorem rationalDiamond_over :
    (rationalDiamond N p G hg hl).hom ≫ pullback.fst η f = pullback.fst η f := by
  simp [rationalDiamond]

private theorem coarseDiamond_over {k : Type} [Field k] (hk : (N : k) ≠ 0)
    (v : (ZMod N)ˣ) :
    (coarseDiamond hk (h3 N hl) G v).hom ≫ coarseStructure hk (h3 N hl) G =
      coarseStructure hk (h3 N hl) G := by
  let _ : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv
  apply InvariantQuotient.hom_ext
    (InvariantQuotient.hasInvariantAffineCover_of_isAffine (σ := fullAction hk (h3 N hl) G))
  change coarseProjection hk (h3 N hl) G ≫ scalarMap hk (h3 N hl) G v ≫ _ = _
  rw [coarseProjection_scalarMap_assoc, coarseProjection_structure, schemeIso_over]

/-- On the rational noncuspidal moduli space, the rational automorphism is multiplication by p
on the full marking before taking its orbit. -/
theorem rationalDiamond_on_coarse :
    rationalCoarseToGeneric N p G hg hl ≫ (rationalDiamond N p G hg hl).hom =
      (coarseDiamond (hnQ N) (h3 N hl) G (u N p hg)).hom ≫
        rationalCoarseToGeneric N p G hg hl := by
  apply pullback.hom_ext
  · simp only [Category.assoc, rationalDiamond_over, rationalCoarseToGeneric_over]
    exact (coarseDiamond_over N G hl (hnQ N) (u N p hg)).symm
  · simp only [Category.assoc, rationalDiamond, baseDiamond_snd, rationalCoarseToGeneric,
      pullback.lift_snd, pullback.lift_snd_assoc]
    exact coarseToArithmetic_diamond N p G hg hl η (hnQ N) (u N p hg)

/-- The diamond on the prime residue fibre of the same arithmetic automorphism. -/
def residueDiamond : pullback b f ≅ pullback b f :=
  baseDiamond b f (arithmeticDiamond N p G hg hl)
    (arithmeticXGDiamond_over N p G hg hl (u N p hg))

/-- The diamond on the geometric residue fibre, pulled back from the prime field. -/
def geometricDiamond : C ≅ C :=
  let a : Over.mk c ≅ Over.mk c :=
    Over.isoMk (residueDiamond N p G hg hl) (baseDiamond_fst b f _ _)
  (Over.forget _).mapIso ((Over.pullback g).mapIso a)

@[reassoc, simp] theorem geometricDiamond_fst :
    (geometricDiamond N p G hg hl).hom ≫ pullback.fst c g =
      pullback.fst c g ≫ (residueDiamond N p G hg hl).hom := by
  simp [geometricDiamond]

@[reassoc, simp] theorem geometricDiamond_over :
    (geometricDiamond N p G hg hl).hom ≫ Theorem11.primeGeometricStructure p f =
      Theorem11.primeGeometricStructure p f :=
  Over.w _

def coarseToResidue : coarseOpen (hk N p hg) (h3 N hl) G ⟶ pullback b f :=
  pullback.lift (coarseStructure (hk N p hg) (h3 N hl) G)
    (coarseToArithmetic N p G hg hl b (hk N p hg))
    (coarseToArithmetic_over N p G hg hl b (hk N p hg)).symm

@[reassoc, simp] theorem coarseToResidue_over :
    coarseToResidue N p G hg hl ≫ c = coarseStructure (hk N p hg) (h3 N hl) G :=
  pullback.lift_fst _ _ _

theorem coarseToResidue_diamond :
    coarseToResidue N p G hg hl ≫ (residueDiamond N p G hg hl).hom =
      (coarseDiamond (hk N p hg) (h3 N hl) G (u N p hg)).hom ≫
        coarseToResidue N p G hg hl := by
  apply pullback.hom_ext
  · simp only [Category.assoc, residueDiamond, baseDiamond_fst, coarseToResidue_over]
    exact (coarseDiamond_over N G hl (hk N p hg) (u N p hg)).symm
  · simp only [Category.assoc, residueDiamond, baseDiamond_snd, coarseToResidue,
      pullback.lift_snd, pullback.lift_snd_assoc]
    exact coarseToArithmetic_diamond N p G hg hl b (hk N p hg) (u N p hg)

#print axioms rationalDiamond_over
#print axioms rationalDiamond_on_coarse
#print axioms geometricDiamond_over

end
end Paper63Standalone34
