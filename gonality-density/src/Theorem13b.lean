import Theorem13bAgreement

/-! # The general subgroup density inequality on a good arithmetic compactification -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry SectionFive.GoodPrime
open scoped MatrixGroups

namespace Theorem13
noncomputable section

/-- At index at most 96 the claimed inequality holds for every positive degree. -/
theorem density_bound_of_index_le_96 {p D d : ℕ} (hD : D ≤ 96) (hd : 0 < d) :
    ((p : ℚ)-1) * D / (12*((p : ℚ)+1)^2) ≤ (d : ℚ) := by
  by_cases hp : p = 0
  · subst p
    norm_num
    linarith [Nat.cast_nonneg (α := ℚ) D, Nat.cast_nonneg (α := ℚ) d]
  have hpQ : (1 : ℚ) ≤ p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hDQ : (D : ℚ) ≤ 96 := by exact_mod_cast hD
  have hdQ : (1 : ℚ) ≤ d := by exact_mod_cast hd
  apply le_trans _ hdQ
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ((p : ℚ)-1) * 96 := mul_le_mul_of_nonneg_left hDQ (by linarith)
    _ ≤ _ := by nlinarith [sq_nonneg ((p : ℚ)-3)]

/-- Levels 1, 2 and 3 have small index, independently of the subgroup. -/
theorem small_level_bound {N p d : ℕ} [NeZero N] (hN : N ≤ 3)
    (G : Subgroup (GL (Fin 2) (ZMod N))) (hd : 0 < d) :
    ((p : ℚ)-1) * G.index / (12*((p : ℚ)+1)^2) ≤ (d : ℚ) := by
  apply density_bound_of_index_le_96 _ hd
  have h := Nat.le_of_dvd Nat.card_pos G.index_dvd_card
  have hm := Nat.card_le_card_of_injective
    (Units.val : GL (Fin 2) (ZMod N) → Matrix (Fin 2) (Fin 2) (ZMod N)) Units.val_injective
  have he : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod N)) = (N^2)^2 := by
    change Nat.card (Fin 2 → Fin 2 → ZMod N) = _
    simp
  rw [he] at hm
  exact h.trans (hm.trans ((Nat.pow_le_pow_left (Nat.pow_le_pow_left hN 2) 2).trans (by decide)))

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
  (hl : 3 ≤ N) (hg : ¬ p ∣ N)
local notation "R" => DVR p
local notation "κ" => ResidueField (DVR p)
local notation "Ω" => AlgebraicClosure (ResidueField (DVR p))

omit [NeZero N] in
include hg in
theorem primeResidueLevel : (N : κ) ≠ 0 := by
  let _ : CharP κ p := charP_of_injective_ringHom (f := (residueFieldIso p).symm.toRingHom)
    (residueFieldIso p).symm.injective p
  exact (not_congr (CharP.cast_eq_zero_iff κ p N)).mpr hg

set_option maxHeartbeats 1300000 in
/-- The arithmetic conclusion of Theorem 1.3(b) for any good model whose prime
residue fibre contains the coarse modular quotient as an open subscheme. -/
theorem density_bound_of_coarse_good_model
    (hs : (-1 : GL (Fin 2) (ZMod N)) ∈ G) (hdet : G.map Matrix.GeneralLinearGroup.det = ⊤)
    {X : Scheme} (f : X ⟶ Spec (.of R)) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyIntegral f]
    (i : coarseOpen (primeResidueLevel N p hg) hl G ⟶
      pullback (SectionFive.residueExtensionBase («R» := R) («k» := κ)) f)
    [IsOpenImmersion i] (hi : i ≫ Theorem11.primeResidueStructure p f =
      coarseStructure (primeResidueLevel N p hg) hl G)
    (d : ℕ) (hinf : (SporadicLifts.pointsOfDegree (pullback.fst (Spec.algebraMap R ℚ) f) d).Infinite) :
    ((p : ℚ)-1) * G.index / (12*((p : ℚ)+1)^2) ≤ (d : ℚ) := by
  classical
  let _ : CharP κ p := charP_of_injective_ringHom (f := (residueFieldIso p).symm.toRingHom)
    (residueFieldIso p).symm.injective p
  let _ : CharP Ω p := charP_of_injective_algebraMap (algebraMap κ Ω).injective p
  have hn : (N : Ω) ≠ 0 := (not_congr (CharP.cast_eq_zero_iff Ω p N)).mpr hg
  have : NeZero (N : Ω) := ⟨hn⟩
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω N
  let ζ := Additive.ofMul hw.toRootsOfUnity
  have hζ : IsPrimitiveRoot (ζ.toMul : Ωˣ) N := by
    apply IsPrimitiveRoot.coe_units_iff.mp
    change IsPrimitiveRoot (((hw.toRootsOfUnity : rootsOfUnity N Ω) : Ωˣ) : Ω) N
    rwa [hw.val_toRootsOfUnity_coe]
  obtain ⟨A,t,hA,ht,ha⟩ := exists_coarse_agreement (Spec.algebraMap κ Ω) (primeResidueLevel N p hg) hn hl
    G ζ hζ (Theorem11.primeResidue_card p) hg hs hdet (Theorem11.primeResidueStructure p f) i hi
  have h := Theorem11.theorem11 p 2 f (by decide) A t ht ha d hinf
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg p)] at h
  have h' : (A.card : ℚ) ≤ (d : ℚ) * ((p : ℚ)+1)^2 := by
    exact_mod_cast (div_le_iff₀ (by positivity)).mp h
  have h'' := hA.trans h'
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

#print axioms density_bound_of_index_le_96
#print axioms small_level_bound
#print axioms density_bound_of_coarse_good_model
end
end Theorem13
