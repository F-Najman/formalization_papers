import Paper63Standalone34Points

/-! # The agreement of Frobenius and the scalar diamond in Paper 63 -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open SectionFive SectionFive.GoodPrime Theorem13 Theorem12FullLevel
open IgusaTameAction IgusaPrincipalMass IgusaFullLevelUniversal IgusaMarkedTower
open scoped MatrixGroups

namespace Paper63Standalone34

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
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


/-- The orbits with prescribed Weil pairing embed into the supersingular points of the
actual geometric residue fibre. -/
def supersingularOrbitEmbedding
    (ζ : Additive (rootsOfUnity N Ω))
    (hζ : IsPrimitiveRoot ((Additive.toMul ζ : rootsOfUnity N Ω) : Ωˣ) N) :
    SupersingularGOrbits (p := p) (hnΩ N p hg) (h3 N hl) ζ G ↪
      SupersingularPoints N p G hg hl := by
  classical
  let _ := orientedSectionAction (p := p) (hnΩ N p hg) (h3 N hl) ζ G
  let j := geometricFullToXG N p G hg hl
  let point (x : IgusaPrincipalMass.SupersingularPoints Ω p N (hnΩ N p hg) ζ) :
      SupersingularPoints N p G hg hl := ⟨x.val ≫ j, by
    obtain ⟨W, α, hα⟩ := x.property
    exact ⟨W, α.val, congrArg (· ≫ j) hα⟩⟩
  refine ⟨Quotient.lift point ?_, ?_⟩
  · rintro x y ⟨a, ha⟩
    subst x
    apply Subtype.ext
    change (y.val ≫ (schemeIso (hnΩ N p hg) (h3 N hl) _).hom) ≫ j = y.val ≫ j
    rw [Category.assoc, geometricFullToXG_invariant N p G hg hl
      (⟨Matrix.SpecialLinearGroup.toGL a.val⁻¹, by simpa using G.inv_mem a.property⟩ : G)]
  · intro x y
    refine Quotient.inductionOn₂ x y fun v w h ↦ ?_
    change point v = point w at h
    apply coarseToArithmetic_separates N p G hg hl b (hk N p hg) g (hnΩ N p hg) ζ hζ
    change (v.val ≫ _) ≫ _ = (w.val ≫ _) ≫ _
    have H := congrArg (fun z : SupersingularPoints N p G hg hl ↦
      z.val ≫ pullback.fst c g ≫ pullback.snd b f) h
    simpa only [point, j, Category.assoc, geometricFullToXG_fst_assoc,
      coarseToResidue, pullback.lift_snd] using H

/-- Lemma 3.4 on the arithmetic model at fine levels. The finite set consists of
supersingular points and the agreement is with the reduction of the rational scalar diamond. -/
theorem lemma34 (hs : (-1 : GL (Fin 2) (ZMod N)) ∈ G)
    (hdet : G.map Matrix.GeneralLinearGroup.det = ⊤) :
    ∃ A : Finset (SupersingularPoints N p G hg hl),
      ((p : ℚ) - 1) * G.index / 12 ≤ A.card ∧
      ∀ z ∈ A, z.val ≫ Theorem11.primeFrobenius p 2 f =
        z.val ≫ (geometricDiamond N p G hg hl).hom := by
  classical
  let _ : NeZero (N : Ω) := ⟨hnΩ N p hg⟩
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω N
  let ζ := Additive.ofMul hw.toRootsOfUnity
  have hζ : IsPrimitiveRoot (ζ.toMul : Ωˣ) N := by
    apply IsPrimitiveRoot.coe_units_iff.mp
    change IsPrimitiveRoot (((hw.toRootsOfUnity : rootsOfUnity N Ω) : Ωˣ) : Ω) N
    rwa [hw.val_toRootsOfUnity_coe]
  have hc := index_le_card_supersingularGOrbits (hnΩ N p hg) (h3 N hl) ζ G
    (Fact.out : p.Prime) hζ hs hdet
  have hpQ : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hidx : 0 < G.index := G.index_pos
  let T' := SupersingularGOrbits (p := p) (hnΩ N p hg) (h3 N hl) ζ G
  have hpos : 0 < ((p : ℚ) - 1) * G.index / 12 :=
    div_pos (mul_pos (sub_pos.mpr hpQ) (Nat.cast_pos.mpr hidx)) (by decide)
  have ht : 0 < (Nat.card T' : ℚ) := hpos.trans_le hc
  let _ : Finite T' := Nat.finite_of_card_ne_zero (fun e ↦ by
    rw [e, Nat.cast_zero] at ht
    exact ht.false)
  let _ : Fintype T' := Fintype.ofFinite T'
  let j : T' ↪ SupersingularPoints N p G hg hl := supersingularOrbitEmbedding N p G hg hl ζ hζ
  refine ⟨(Finset.univ : Finset T').map j, ?_, fun z _ ↦
    frobenius_agrees_at_supersingular N p G hg hl z⟩
  simpa only [Finset.card_map, Finset.card_univ, Nat.card_eq_fintype_card] using hc

#print axioms supersingularOrbitEmbedding
#print axioms lemma34

end
end Paper63Standalone34
