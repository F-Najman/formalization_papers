import Theorem12GammaOneFibres
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

/-! # The rational-gonality lower bounds of Remark 3.6 -/

open AlgebraicGeometry CategoryTheory Limits Filter
open TauCeti TauCeti.AlgebraicGeometry GonalitySpecialization
open NajmanSupersingular.YOneModel SectionFive SectionFive.GoodPrime SporadicIsogenyDescent

namespace TheoremTwelve
noncomputable section

/-- The canonical projective j-line normalization for Γ₁ over ℚ. -/
abbrev gammaOneRationalStructure (N : ℕ) [NeZero N] :=
  modularJLineFiberStructure N ℚ (Nat.cast_ne_zero.mpr (NeZero.ne N))

private theorem two_not_dvd_prime_level {N : ℕ} (hN : N.Prime) (h5 : 5 ≤ N) :
    ¬ 2 ∣ N := fun h ↦ by
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hN).mp h
  omega

theorem gammaOneRational_geometricallyIntegral (N : ℕ) [NeZero N]
    (hN : N.Prime) (h5 : 5 ≤ N) :
    GeometricallyIntegral (gammaOneRationalStructure N) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact gammaOne_canonicalField_geometricallyIntegral N 2
    (two_not_dvd_prime_level hN h5) (by omega) (algebraMap (DVR 2) ℚ) _

/-- The actual ℚ-gonality of the canonical Γ₁ curve at prime levels at least five.
The small primes are assigned zero for indexing a sequence; they do not occur in its tails. -/
def gammaOnePrimeRationalGonality (N : ℕ) (hN : N.Prime) : ℕ :=
  if h5 : 5 ≤ N then
    letI : NeZero N := ⟨hN.ne_zero⟩
    letI := gammaOneRational_geometricallyIntegral N hN h5
    fieldMorphismGonality (gammaOneRationalStructure N)
  else 0

theorem gammaOnePrimeRationalGonality_eq (N : ℕ) (hN : N.Prime) (h5 : 5 ≤ N) :
    letI : NeZero N := ⟨hN.ne_zero⟩
    letI := gammaOneRational_geometricallyIntegral N hN h5
    gammaOnePrimeRationalGonality N hN = fieldMorphismGonality (gammaOneRationalStructure N) := by
  exact dite_eq_left h5

set_option backward.isDefEq.respectTransparency false in
/-- Compactification preserves the rational gonality of the fine modular open. -/
theorem gammaOnePrimeRationalGonality_eq_fineOpen (N : ℕ) (hN : N.Prime) (h5 : 5 ≤ N)
    [IsIntegral (rationalYOne N)] :
    letI : (rationalYOne N).Over (Spec (.of ℚ)) := ⟨prod.fst⟩
    gammaOnePrimeRationalGonality N hN = gonality ℚ (rationalYOne N).functionField := by
  let : NeZero N := ⟨hN.ne_zero⟩
  let := gammaOneRational_geometricallyIntegral N hN h5
  rw [gammaOnePrimeRationalGonality_eq N hN h5]
  let f := gammaOneRationalStructure N
  let _ : (modularJLineFiber N ℚ (Nat.cast_ne_zero.mpr hN.ne_zero)).Over (Spec (.of ℚ)) := ⟨f⟩
  let := GeometricallyIntegral.isIntegral_of_subsingleton f
  let e := productIso N (baseField ℚ)
  let j := openToModularJLineFiber N ℚ (Nat.cast_ne_zero.mpr hN.ne_zero)
  let i := e.inv ≫ j
  have := openToModularJLineFiber_isOpenImmersion N (by omega) ℚ (Nat.cast_ne_zero.mpr hN.ne_zero)
  have : IsOpenImmersion i := IsOpenImmersion.comp e.inv j
  have hi : IsDominant i := i.isDominant_of_isOpenMap i.isOpenEmbedding.isOpenMap
  have hOver : i.IsOver (Spec (.of ℚ)) := ⟨by
    change (e.inv ≫ j) ≫ f = prod.fst
    rw [Category.assoc, openToModularJLineFiber_comp]
    have he : e.hom ≫ prod.fst = structureMap N ℚ := prod.lift_fst _ _
    rw [← he, Iso.inv_hom_id_assoc]⟩
  let eField := AlgEquiv.ofRingEquiv (f := i.functionFieldEquiv) (i.functionFieldMap_algebraMap ℚ)
  exact eField.gonality_eq

/-- The pointwise lower bound of Remark 3.6 for the canonical curve over ℚ. -/
theorem gammaOnePrimeRationalGonality_lower {N : ℕ} (hN : N.Prime) (h5 : 5 ≤ N) :
    ((N : ℚ)^2 - 1) / 120 ≤ (gammaOnePrimeRationalGonality N hN : ℚ) := by
  let : NeZero N := ⟨hN.ne_zero⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := gammaOneRational_geometricallyIntegral N hN h5
  rw [gammaOnePrimeRationalGonality_eq N hN h5]
  have h := gammaOne_canonicalField_gonality_bound N 2
    (two_not_dvd_prime_level hN h5) (by omega) (algebraMap (DVR 2) ℚ)
    (Nat.cast_ne_zero.mpr hN.ne_zero)
  norm_num at h
  have hj := primitiveCount_eq_jordanTotient hN.pos
  rw [ArithmeticFunction.jordanTotient_apply_prime 2 hN] at hj
  have hq : (primitiveCount N : ℚ) = (N : ℚ)^2 - 1 := by exact_mod_cast hj
  rw [div_le_iff₀ (by norm_num), ← hq]
  exact_mod_cast (show primitiveCount N ≤
      fieldMorphismGonality (gammaOneRationalStructure N) * 120 from by simpa [mul_comm] using h)

def primeLevelAtTop : Filter {N : ℕ // N.Prime} :=
  comap Subtype.val atTop

theorem primeLevelAtTop_neBot : NeBot primeLevelAtTop := by
  apply comap_neBot
  intro s hs
  obtain ⟨m, hm⟩ := eventually_atTop.mp hs
  obtain ⟨N, hN, hprime⟩ := Nat.exists_infinite_primes m
  exact ⟨⟨N, hprime⟩, hm N hN⟩

/-- Gonality divided by N² − 1 along the prime levels. -/
def gammaOnePrimeRationalRatio (N : {N : ℕ // N.Prime}) : ℝ :=
  (gammaOnePrimeRationalGonality N.val N.property : ℝ) / ((N.val : ℝ)^2 - 1)

theorem gammaOnePrimeRationalRatio_lower {N : {N : ℕ // N.Prime}} (h5 : 5 ≤ N.val) :
    1 / 120 ≤ gammaOnePrimeRationalRatio N := by
  have hpos : (0 : ℝ) < (N.val : ℝ)^2 - 1 := by
    have h5' : (5 : ℝ) ≤ N.val := by exact_mod_cast h5
    nlinarith
  have hlower : ((N.val : ℝ)^2 - 1) / 120 ≤
      (gammaOnePrimeRationalGonality N.val N.property : ℝ) := by
    exact_mod_cast gammaOnePrimeRationalGonality_lower N.property h5
  rw [gammaOnePrimeRationalRatio, le_div_iff₀ hpos]
  linarith

/-- The liminf in Remark 3.6, over primes tending to infinity. The extended-real
codomain gives the usual liminf even in the absence of an upper bound. -/
theorem remark36_liminf :
    ((1 / 120 : ℝ) : EReal) ≤
      liminf (fun N ↦ (gammaOnePrimeRationalRatio N : EReal)) primeLevelAtTop := by
  refine le_liminf_of_le (hf := by isBoundedDefault) ?_
  have h5 : ∀ᶠ N in primeLevelAtTop, 5 ≤ N.val :=
    (show Tendsto (Subtype.val : {N : ℕ // N.Prime} → ℕ) primeLevelAtTop atTop from
      map_comap_le).eventually (eventually_ge_atTop 5)
  filter_upwards [h5] with N hN using EReal.coe_le_coe_iff.mpr (gammaOnePrimeRationalRatio_lower hN)

#print axioms gammaOnePrimeRationalGonality_eq_fineOpen
#print axioms gammaOnePrimeRationalGonality_lower
#print axioms primeLevelAtTop_neBot
#print axioms remark36_liminf

end
end TheoremTwelve
