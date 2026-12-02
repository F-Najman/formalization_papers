import Paper63GonalitySpecialization
import Theorem12GammaOneFibres
import Theorem12GammaOneIndex

/-! # Corollary 3.3 for the geometric generic and special fibres of X₁(N) -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalitySpecialization SectionFive SectionFive.GoodPrime
open NajmanSupersingular.YOneModel CongruenceSubgroup

namespace Paper63
noncomputable section

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (hp : ¬ p ∣ N)

local notation "R" => DVR p
local notation "f" => modelStructure p N hp
local notation "r" => Spec.map (CommRingCat.ofHom (reduction p))

private theorem reorder_bound (P J γ : ℚ) (h : (P-1)*J ≤ (24*(P^2+1))*γ) :
    (P-1)*(J/2)/12/(P^2+1) ≤ γ := by
  apply (div_le_iff₀ (by positivity : 0 < P^2+1)).mpr
  linarith only [h]

/-- The two inequalities of Corollary 3.3, with D_N the projective index and with
the literal residue field 𝔽ₚ and generic field ℚ. -/
theorem corollary33 (hN : 5 ≤ N) :
    letI : GeometricallyIntegral f := (TheoremTwelve.gammaOne_model_good N p (by omega) hp).2.2
    let special := Lemma42.geometricGonality (pullback.fst r f)
    let generic := Lemma42.geometricGonality (pullback.fst (Spec.algebraMap R ℚ) f)
    special ≤ generic ∧
      (((p : ℚ) - 1) * Theorem12.modularIndex (Gamma1 N) / 12) / ((p : ℚ)^2 + 1) ≤ special := by
  obtain ⟨smooth, proper, integral⟩ := TheoremTwelve.gammaOne_model_good N p (by omega) hp
  refine ⟨paper63_equation21 p f, ?_⟩
  let t := Spec.algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  rw [← geometricGonality_fibre_eq f r t]
  have ht : t ≫ r = fieldBase p (TheoremTwelve.geometricSpecialCoefficientMap p) :=
    (Spec.map_comp _ _).symm
  rw [ht, ← TheoremTwelve.gammaOneJordanIndex_eq_modularIndex N (by omega),
    TheoremTwelve.gammaOneJordanIndex]
  have hj : (ArithmeticFunction.jordanTotient 2 N : ℚ) = (primitiveCount N : ℚ) := by
    exact_mod_cast (primitiveCount_eq_jordanTotient (n := N) (by omega)).symm
  rw [hj]
  apply reorder_bound
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  exact_mod_cast TheoremTwelve.gammaOne_geometricSpecial_gonality_bound N p hp (by omega)

end
end Paper63

#print axioms Paper63.corollary33
