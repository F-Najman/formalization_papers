import SectionFiveQuinaryPoints
import SectionFiveDVRArithmetic
import SectionFiveSupersingularAgreement

/-! # The agreement-point estimate on a compactification in characteristic five -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity NajmanSupersingular
open NajmanSupersingular.YOneModel

namespace SectionFive.Quinary
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev F25 := GaloisField 5 2
local notation "Ω" => AlgebraicClosure F25
private instance : CharP Ω 5 := charP_of_injective_algebraMap (algebraMap F25 Ω).injective 5

/-- A varying abelian family on any good F₂₅ compactification forces J₂(N) ≤ 216d. -/
theorem threshold (N : ℕ) [NeZero N] (hN : 4 ≤ N) (h5 : ¬5 ∣ N)
    {C : Scheme} (c : C ⟶ baseField F25)
    (i : geometricCurve N F25 ⟶ C) (hi : i ≫ c = structureMap N F25)
    [IsOpenImmersion i] [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (d : ℕ) (H : HasVaryingResidueDivisorFamily c d) :
    primitiveCount N ≤ 216*d := by
  classical
  obtain ⟨A,m,hA,D,hV,σ,hσ,j,hj,hOver⟩ := H
  let : Fintype σ := Fintype.ofFinite _
  have hn : (N : Ω) ≠ 0 := (not_congr (CharP.cast_eq_zero_iff Ω 5 N)).mpr h5
  have hc := primitiveCount_eq_six_mul_card (K := Ω) N hN h5
  have hpos := primitiveCount_pos (n := N) (by omega)
  have : Finite (gammaOneClassifiedPoints (model Ω) hn hN) :=
    inferInstanceAs (Finite (agreementPoints N hN h5 Ω))
  have : Nonempty (gammaOneClassifiedPoints (model Ω) hn hN) := by
    apply Finite.card_pos_iff.mp
    change 0 < Nat.card (agreementPoints N hN h5 Ω)
    omega
  have hw := supersingular_card_le_of_varying_divisorFamily N hN 5
    (Nat.prime_five.coprime_iff_not_dvd.mpr h5) (model Ω) model_supersingular hn
    c i hi (GaloisField.card 5 2 (by decide)) m d A D hV j hOver
  change Nat.card (agreementPoints N hN h5 Ω) ≤ 36*d at hw
  omega

#print axioms threshold

end
end SectionFive.Quinary
