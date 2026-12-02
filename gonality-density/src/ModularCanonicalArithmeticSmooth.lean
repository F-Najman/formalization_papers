import ModularCanonicalGoodReduction

/-!
# Smoothness over the entire prime-to-level base
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]

local notation "B" => PrimeToLevelRing N
local notation "F" => modularNormalizationStructure N

omit [NeZero N] in
private theorem fieldSpecMap_comp_toLevelInvertBase {K L : Type} [Field K] [Field L]
    (a : K →+* L) (hK : (N : K) ≠ 0) (hL : (N : L) ≠ 0) :
    Spec.map (CommRingCat.ofHom a) ≫ toLevelInvertBase N K hK = toLevelInvertBase N L hL := by
  unfold toLevelInvertBase
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun b : B →+* L ↦ Spec.map (CommRingCat.ofHom b))
  apply IsLocalization.ringHom_ext (Submonoid.powers (N : ℤ))
  exact Subsingleton.elim _ _

/-- The canonical field fibres are compatible with extension of the coefficient field. -/
def modularJLineFiberMapOfField {K L : Type} [Field K] [Field L]
    (a : K →+* L) (hK : (N : K) ≠ 0) (hL : (N : L) ≠ 0) :
    modularJLineFiber N L hL ⟶ modularJLineFiber N K hK :=
  pullback.lift (pullback.fst F (toLevelInvertBase N L hL))
    (modularJLineFiberStructure N L hL ≫ Spec.map (CommRingCat.ofHom a))
    (by rw [Category.assoc, fieldSpecMap_comp_toLevelInvertBase, pullback.condition])

/-- Extending coefficients on the canonical fibre forms a cartesian square over the fields. -/
theorem modularJLineFiberMapOfField_isPullback {K L : Type} [Field K] [Field L]
    (a : K →+* L) (hK : (N : K) ≠ 0) (hL : (N : L) ≠ 0) :
    IsPullback (modularJLineFiberMapOfField N a hK hL)
      (modularJLineFiberStructure N L hL) (modularJLineFiberStructure N K hK)
      (Spec.map (CommRingCat.ofHom a)) := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback F _)
  rw [fieldSpecMap_comp_toLevelInvertBase]
  simpa only [modularJLineFiberMapOfField, pullback.lift_fst] using
    (IsPullback.of_hasPullback F (toLevelInvertBase N L hL))

/-- Every field fibre of the canonical normalization is smooth at even level at least four
inverted in the field. -/
theorem modularJLineFiber_smooth (hN : 4 ≤ N) (hEven : 2 ∣ N)
    (K : Type) [Field K] (hK : (N : K) ≠ 0) :
    Smooth (modularJLineFiberStructure N K hK) := by
  let L := AlgebraicClosure K
  let a : K →+* L := algebraMap K L
  have hL : (N : L) ≠ 0 := by
    rw [← map_natCast a]
    exact (map_ne_zero a).mpr hK
  let v := Spec.map (CommRingCat.ofHom a)
  have hFlat : Flat v := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hSurj : Surjective v := inferInstance
  have hQc : QuasiCompact v := inferInstance
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (modularJLineFiberMapOfField_isPullback N a hK hL).flip
    (show ((@Surjective ⊓ @Flat ⊓ @QuasiCompact) : MorphismProperty Scheme) v from ⟨⟨hSurj, hFlat⟩, hQc⟩)
    (modularJLineFiber_smooth_of_perfectField N hN hEven L hL)

omit [NeZero N] in
private theorem levelInvertBase_residue_level_nonzero (s : levelInvertBase N) :
    (N : (levelInvertBase N).residueField s) ≠ 0 := by
  let : s.asIdeal.IsPrime := s.isPrime
  have h : IsUnit (N : B) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := B) (N : ℤ)
  let r := (Scheme.Spec.residueFieldIso (.of B) s).inv
  exact (show IsUnit (N : (levelInvertBase N).residueField s) from by
    simpa only [map_natCast] using (h.map (algebraMap B s.asIdeal.ResidueField)).map r.hom).ne_zero

omit [NeZero N] in
private theorem levelInvertBase_fromSpecResidueField (s : levelInvertBase N)
    (h : (N : (levelInvertBase N).residueField s) ≠ 0) :
    (levelInvertBase N).fromSpecResidueField s =
      toLevelInvertBase N ((levelInvertBase N).residueField s) h := by
  rw [← Spec.map_preimage ((levelInvertBase N).fromSpecResidueField s)]
  unfold toLevelInvertBase
  congr 1
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (N : ℤ))
  exact Subsingleton.elim _ _

/-- The actual normalization of the projective j-line in the fine modular curve is
smooth and proper over the whole prime-to-level base for even levels at least four. -/
theorem modularNormalizationStructure_smooth_proper (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    Smooth F ∧ IsProper F := by
  have hproper : IsProper F := modularNormalizationStructure_isProper N hN
  have : Flat F := normalizedModularJLine_flat N hN
  have : IsNoetherianRing B :=
    IsLocalization.isNoetherianRing (Submonoid.powers (N : ℤ)) B inferInstance
  have : IsLocallyNoetherian (levelInvertBase N) := inferInstanceAs (IsLocallyNoetherian (Spec (.of B)))
  refine ⟨Smooth.of_smooth_fiberToSpecResidueField F (fun s ↦ ?_), hproper⟩
  let K := (levelInvertBase N).residueField s
  have hk := levelInvertBase_residue_level_nonzero N s
  change Smooth (pullback.snd F ((levelInvertBase N).fromSpecResidueField s))
  rw [levelInvertBase_fromSpecResidueField N s hk]
  exact modularJLineFiber_smooth N hN hEven K hk

/-- In particular, the levels of Theorem 1.5 have smooth proper canonical models
over the arithmetic base containing the prime three. -/
theorem modularNormalization_primeThreeLevel_smooth_proper (k : ℕ) :
    let _ : NeZero (primeThreeLevel k) := ⟨Nat.mul_ne_zero (by decide) (pow_ne_zero _ (by decide))⟩
    Smooth (modularNormalizationStructure (primeThreeLevel k)) ∧
      IsProper (modularNormalizationStructure (primeThreeLevel k)) := by
  let _ : NeZero (primeThreeLevel k) := ⟨Nat.mul_ne_zero (by decide) (pow_ne_zero _ (by decide))⟩
  refine modularNormalizationStructure_smooth_proper _ (four_le_primeThreeLevel k) ?_
  exact dvd_mul_of_dvd_right (dvd_pow_self 2 (Nat.succ_ne_zero k)) _

#print axioms modularJLineFiberMapOfField_isPullback
#print axioms modularJLineFiber_smooth
#print axioms modularNormalizationStructure_smooth_proper
#print axioms modularNormalization_primeThreeLevel_smooth_proper

end
end NajmanSupersingular.YOneModel
