import ModularCanonicalThreeIntegral

/-!
# The actual smooth proper geometrically integral modular curve over the DVR at three
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]

local notation "R" => modularThreeDVR
local notation "B" => PrimeToLevelRing N

omit [NeZero N] in
private theorem fieldLevel_nonzero_at_three (h3 : (N : ZMod 3) ≠ 0)
    (K : Type) [Field K] [Algebra R K] : (N : K) ≠ 0 := by
  have h : IsUnit (N : B) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := B) (N : ℤ)
  exact (show IsUnit (N : K) from by
    simpa only [map_natCast] using (h.map (modularThreeBaseRingMap N h3)).map (algebraMap R K)).ne_zero

/-- The actual localized canonical model over `ℤ_(3)` has geometrically integral fibres. -/
theorem modularCanonicalThreeStructure_geometricallyIntegral (hN : 4 ≤ N) (hEven : 2 ∣ N)
    (h3 : (N : ZMod 3) ≠ 0) : GeometricallyIntegral (modularCanonicalThreeStructure N h3) := by
  refine ⟨geometrically_iff_of_commRing.mpr ?_⟩
  intro K _ _ Z p s h
  let a := algebraMap R K
  have hk : (N : K) ≠ 0 := fieldLevel_nonzero_at_three N h3 K
  have hi : GeometricallyIntegral (modularJLineFiberStructure N K hk) := by
    by_cases hb : RingHom.ker a = ⊥
    · have hinj := (RingHom.injective_iff_ker_eq_bot a).mpr hb
      have : CharZero R := modularThreeDVR_charZero
      have : CharZero K := charZero_of_injective_algebraMap hinj
      exact modularJLineFiber_geometricallyIntegral_of_ratAlgebra N hN hEven K hk
    · have hp : (RingHom.ker a).IsPrime := RingHom.ker_isPrime a
      have hm : RingHom.ker a = maximalIdeal R := IsLocalRing.eq_maximalIdeal (hp.isMaximal hb)
      let a₃ : ZMod 3 →+* K :=
        (Ideal.Quotient.lift (maximalIdeal R) a (le_of_eq hm.symm)).comp
          modularThreeResidueFieldIso.symm.toRingHom
      exact MorphismProperty.of_isPullback (modularJLineFiberMapOfField_isPullback N a₃ h3 hk)
        (modularJLineFiber_f3_geometricallyIntegral N hN hEven h3)
  have : IsIntegral (modularJLineFiber N K hk) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (modularJLineFiberStructure N K hk)
  let e := h.flip.isoPullback ≪≫ modularCanonicalThreeFiber_iso N h3 a hk
  exact IsIntegral.of_isIso e.inv

/-- The same conclusion in the orientation of the finite-to-projective-line
relative divisor construction. -/
theorem baseChangedModularNormalization_atThree_geometricallyIntegral
    (hN : 4 ≤ N) (hEven : 2 ∣ N) (h3 : (N : ZMod 3) ≠ 0) :
    letI : Algebra B R := (modularThreeBaseRingMap N h3).toAlgebra
    GeometricallyIntegral
      (pullback.snd (modularNormalizationStructure N) (Spec.algebraMap B R)) := by
  let : Algebra B R := (modularThreeBaseRingMap N h3).toAlgebra
  let e := pullbackSymmetry (modularNormalizationStructure N) (Spec.algebraMap B R)
  have h : e.hom ≫ modularCanonicalThreeStructure N h3 =
      pullback.snd (modularNormalizationStructure N) (Spec.algebraMap B R) := by
    simp [e, modularCanonicalThreeStructure, Spec.algebraMap, modularThreeBaseMap]
  rw [← h, MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral]
  exact modularCanonicalThreeStructure_geometricallyIntegral N hN hEven h3

/-- The smooth proper family at level `37 ⋅ 2^(k+1)` is geometrically integral over the
DVR used for reduction in Theorem 1.5. -/
theorem modularCanonicalThree_primeThreeLevel_geometricallyIntegral (k : ℕ) :
    letI : NeZero (primeThreeLevel k) := ⟨Nat.mul_ne_zero (by decide) (pow_ne_zero _ (by decide))⟩
    GeometricallyIntegral (modularCanonicalThreeStructure (primeThreeLevel k) (primeThreeLevel_nonzero k)) := by
  let : NeZero (primeThreeLevel k) := ⟨Nat.mul_ne_zero (by decide) (pow_ne_zero _ (by decide))⟩
  exact modularCanonicalThreeStructure_geometricallyIntegral _ (four_le_primeThreeLevel k)
    (dvd_mul_of_dvd_right (dvd_pow_self 2 (Nat.succ_ne_zero k)) _) (primeThreeLevel_nonzero k)

#print axioms modularCanonicalThreeStructure_geometricallyIntegral
#print axioms baseChangedModularNormalization_atThree_geometricallyIntegral
#print axioms modularCanonicalThree_primeThreeLevel_geometricallyIntegral

end
end NajmanSupersingular.YOneModel
