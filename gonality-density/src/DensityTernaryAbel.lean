import DensityAbelActualFibres
import DensityTernaryModular

/-!
# The low-degree Abel embedding for the characteristic-three modular model

The modular gonality estimate is applied over the actual algebraic closures of the residue
fields of the Picard scheme. The fine open is transported along each such field extension.
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace NajmanSupersingular.YOneModel

noncomputable section

private theorem nonempty_ternary_geometricCurve (n : ℕ) (K : Type) [Field K] [CharP K 3]
    [IsAlgClosed K] : Nonempty (geometricCurve (towerLevel n) K) := by
  have : NeZero (2 : K) := ⟨by
    simpa only [Nat.cast_ofNat] using
      (not_congr (CharP.cast_eq_zero_iff K 3 2)).mpr (by decide)⟩
  let W := ternarySupersingular K
  let A := gammaOneClassifiedPoints W (towerLevel_nonzero_char_three n K) (towerLevel_ge_four n)
  have hc : (Nat.card A : ℚ) = (ArithmeticFunction.jordanTotient 2 (towerLevel n) : ℚ) / 12 :=
    card_ternarySupersingularGammaOne (towerLevel_nonzero_char_three n K) (towerLevel_ge_four n)
  have hpos : (0 : ℚ) < (Nat.card A : ℚ) := by
    rw [hc, jordanTotient_towerLevel]
    positivity
  have : Finite A := Nat.finite_of_card_ne_zero (by
    intro h
    simp only [h, Nat.cast_zero, lt_self_iff_false] at hpos)
  obtain ⟨a⟩ := Finite.card_pos_iff.mp (by exact_mod_cast hpos : 0 < Nat.card A)
  exact ⟨a.val (IsLocalRing.closedPoint K)⟩

variable (n : ℕ) {F : Type} [Field F] {C : Scheme}
  (c : C ⟶ baseField F) (i : geometricCurve (towerLevel n) F ⟶ C)
  (hi : i ≫ c = structureMap (towerLevel n) F) [IsOpenImmersion i]

variable {K : Type} [Field K] (g : baseField K ⟶ baseField F)

/-- The fine modular open remains an open subscheme after extending the field. -/
def modularOpenAfterBaseChange : geometricCurve (towerLevel n) K ⟶ pullback c g :=
  (isPullback_baseChangeProjection (towerLevel n) g).isoPullback.hom ≫
    ((Over.pullback g).map (Over.homMk
      (U := Over.mk (structureMap (towerLevel n) F)) (V := Over.mk c) i hi)).left

instance : IsOpenImmersion (modularOpenAfterBaseChange n c i hi g) := by
  let a : Over.mk (structureMap (towerLevel n) F) ⟶ Over.mk c := Over.homMk i hi
  have : IsOpenImmersion ((Over.pullback g).map a).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (Over.isPullback_pullback_map_left g a).flip (inferInstance : IsOpenImmersion i)
  change IsOpenImmersion ((isPullback_baseChangeProjection (towerLevel n) g).isoPullback.hom ≫
    ((Over.pullback g).map a).left)
  infer_instance

omit [IsOpenImmersion i] in
@[reassoc]
theorem modularOpenAfterBaseChange_over :
    modularOpenAfterBaseChange n c i hi g ≫ pullback.snd c g = structureMap (towerLevel n) K := by
  let a : Over.mk (structureMap (towerLevel n) F) ⟶ Over.mk c := Over.homMk i hi
  have ha : ((Over.pullback g).map a).left ≫ pullback.snd c g =
      pullback.snd (structureMap (towerLevel n) F) g := Over.w ((Over.pullback g).map a)
  change ((isPullback_baseChangeProjection (towerLevel n) g).isoPullback.hom ≫
    ((Over.pullback g).map a).left) ≫ pullback.snd c g = _
  rw [Category.assoc, ha]
  exact (isPullback_baseChangeProjection (towerLevel n) g).isoPullback_hom_snd

include hi in
/-- The modular gonality bound holds after extension to any algebraically closed field of
characteristic three, for an integral model admitting the fine modular open. -/
theorem ternaryCompactificationGonality_after_baseChange [CharP F 3] [IsAlgClosed K]
    [IsIntegral (pullback c g)] :
    letI : (pullback c g).Over (baseField K) := ⟨pullback.snd c g⟩
    (ArithmeticFunction.jordanTotient 2 (towerLevel n) : ℚ) / 120 ≤
      (gonality K (pullback c g).functionField : ℚ) := by
  let _ : (pullback c g).Over (baseField K) := ⟨pullback.snd c g⟩
  have : CharP K 3 := charP_of_injective_ringHom (Spec.preimage g).hom.injective 3
  have : Nonempty (geometricCurve (towerLevel n) K) := nonempty_ternary_geometricCurve n K
  let j := modularOpenAfterBaseChange n c i hi g
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (modularOpenAfterBaseChange n c i hi g))
  have : IsIntegral (geometricCurve (towerLevel n) K) :=
    AlgebraicGeometry.isIntegral_of_isOpenImmersion j
  have : j.IsOver (baseField K) := ⟨modularOpenAfterBaseChange_over n c i hi g⟩
  let E : (pullback c g).functionField ≃ₐ[K] (geometricCurve (towerLevel n) K).functionField :=
    AlgEquiv.ofRingEquiv (f := j.functionFieldEquiv) (j.functionFieldMap_algebraMap K)
  simpa only [E.gonality_eq] using
    (jordanTotient_div_120_le_gonality_char_three (K := K) (towerLevel_ge_four n)
      (towerLevel_coprime_three n))

section Abel

variable [CharP F 3] [IsProper c] [RelativeDimensionLE 1 c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] [HasPicardScheme c] [IsSeparated (picardScheme c).hom]
  {d : ℕ} {D : Over (baseField F)} [IsProper D.hom]
  (e : (relativeEffectiveCartierDegreeSubfunctor c d).toFunctor.RepresentableBy D)

include hi in
/-- For the characteristic-three modular model, the numerical condition of Theorem 1.3(a)
implies that the actual degree-`d` Abel morphism is a closed immersion. -/
theorem isClosedImmersion_effectiveDivisorAbelMorphism_char_three
    (hd : 96 * (d : ℚ) < (ArithmeticFunction.jordanTotient 2 (towerLevel n) : ℚ) / 2) :
    IsClosedImmersion (effectiveDivisorAbelMorphism c e).left := by
  apply isClosedImmersion_effectiveDivisorAbelMorphism_of_degree_lt_gonality
  intro y
  let K := geometricResidueField y
  let g : baseField K ⟶ baseField F :=
    residueFieldExtension y ≫ (picardScheme c).left.fromSpecResidueField y ≫ (picardScheme c).hom
  have : IsIntegral (pullback c g) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd c g)
  let _ : (pullback c g).Over (baseField K) := ⟨pullback.snd c g⟩
  have hb := ternaryCompactificationGonality_after_baseChange n c i hi g
  have hq : (d : ℚ) < (gonality K (pullback c g).functionField : ℚ) := by
    linarith [show (0 : ℚ) ≤ d by positivity]
  exact_mod_cast hq

end Abel

#print axioms modularOpenAfterBaseChange_over
#print axioms ternaryCompactificationGonality_after_baseChange
#print axioms isClosedImmersion_effectiveDivisorAbelMorphism_char_three

end

end NajmanSupersingular.YOneModel
