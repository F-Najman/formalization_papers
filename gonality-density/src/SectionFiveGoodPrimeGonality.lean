import SectionFiveGoodPrimeModel
import SectionFiveGeneralDegree
import ModularCanonicalThreeGeometricGonality

/-! # From a special-fibre gonality estimate to all field fibres at a good prime -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity GonalitySpecialization
open NajmanSupersingular.YOneModel

namespace SectionFive.GoodPrime
noncomputable section

variable (p : ℕ) [Fact p.Prime]
local notation "R" => DVR p

private theorem closedField_charP {K : Type} [Field K]
    (g : Spec (.of K) ⟶ Spec (.of R)) (hg : g default = closedPoint R) : CharP K p := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective g
  have hg' : PrimeSpectrum.comap a.hom (default : Spec (.of K)) = closedPoint R :=
    (Spec.map_apply (f := a) _).symm.trans hg
  have hbot : (default : Spec (.of K)) = (⊥ : PrimeSpectrum K) := Subsingleton.elim _ _
  rw [hbot] at hg'
  have hker : RingHom.ker a.hom = maximalIdeal R := congrArg PrimeSpectrum.asIdeal hg'
  let e : ZMod p →+* K := (Ideal.Quotient.lift (maximalIdeal R) a.hom hker.ge).comp
    (residueFieldIso p).symm.toRingHom
  exact charP_of_injective_ringHom e.injective p




variable (N : ℕ) [NeZero N] (hp : ¬ p ∣ N) (hN : 4 ≤ N)

include hN in
private theorem fineOpen_nonempty {K : Type} [Field K] [IsAlgClosed K] (hK : (N : K) ≠ 0) :
    Nonempty (geometricCurve N K) := by
  classical
  let W := WeierstrassCurve.ofJ (0 : K)
  let X : EllObj (baseField K) := ⟨Spec (.of K), 𝟙 _, W.toEllipticCurveGeom⟩
  obtain ⟨P,hP⟩ := W.toEllipticCurveGeom.exists_isOfNaiveExactOrder (N := N) hK
  obtain ⟨f,-⟩ := (EllObj.existsUnique_hom_yOne (X := X) hN hP).exists
  exact ⟨f.base default⟩


private theorem exists_properDegreeDivisorRepresentative_of_comp
    {X : Scheme} (j : X ⟶ projectiveLine R) [IsFinite j]
    (f : X ⟶ Spec (.of R)) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyIntegral f] (h : j ≫ (projectiveLine R ↘ Spec (.of R)) = f) (d : ℕ) :
    ∃ H : Over (Spec (.of R)), IsProper H.hom ∧
      Nonempty ((relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H) := by
  subst f
  exact ⟨finiteToProjectiveDegreeDivisorScheme R j d, inferInstance,
    ⟨finiteToProjectiveDegreeDivisorSchemeRepresentableBy R j d⟩⟩



include hN in
/-- A numerical lower bound on geometric gonality of the modular open in characteristic p
gives the strict gonality inequality on every field fibre of a good model. -/
theorem degree_lt_gonality_of_scaled_special_bound
    [SmoothOfRelativeDimension 1 (modelStructure p N hp)]
    [IsProper (modelStructure p N hp)] [GeometricallyIntegral (modelStructure p N hp)]
    (a b d : ℕ) (hd : b*d < a * primitiveCount N)
    (bound : ∀ (K : Type) [Field K] [CharP K p] [IsAlgClosed K] [IsIntegral (geometricCurve N K)],
      a * primitiveCount N ≤ b * gonality K (geometricCurve N K).functionField)
    {K : Type} [Field K] (g : Spec (.of K) ⟶ Spec (.of R)) :
    d < fieldMorphismGonality (pullback.fst g (modelStructure p N hp)) := by
  let X := model p N hp
  let c := modelStructure p N hp
  let : X.Over (Spec (.of R)) := ⟨c⟩
  let j := modelJMap p N hp
  have : IsFinite j := modelJMap_isFinite p N hp hN
  have : j.IsOver (Spec (.of R)) := ⟨modelJMap_comp p N hp⟩
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of R)) := ‹SmoothOfRelativeDimension 1 (modelStructure p N hp)›
  have : IsProper (X ↘ Spec (.of R)) := ‹IsProper (modelStructure p N hp)›
  have : GeometricallyIntegral (X ↘ Spec (.of R)) := ‹GeometricallyIntegral (modelStructure p N hp)›
  apply degree_lt_gonality_of_properDivisors_of_closedPoint j d _ _ g
  · intro e _
    exact exists_properDegreeDivisorRepresentative_of_comp p j c (modelJMap_comp p N hp) e
  · intro L _ _ w hw
    let : CharP L p := closedField_charP p w hw
    obtain ⟨a,rfl⟩ := Spec.map_surjective w
    let f := fieldFibreStructure p N hp a.hom
    let : (fieldFibre p N hp a.hom).Over (baseField L) := ⟨f⟩
    have Hf : GeometricallyIntegral f := inferInstanceAs (GeometricallyIntegral (pullback.fst (Spec.map a) (modelStructure p N hp)))
    have : IsIntegral (fieldFibre p N hp a.hom) := GeometricallyIntegral.isIntegral_of_subsingleton f
    have hL : (N : L) ≠ 0 := (not_congr (CharP.cast_eq_zero_iff L p N)).mpr hp
    let i := fieldFibreOpen p N hp a.hom hL
    have : IsOpenImmersion i := fieldFibreOpen_isOpenImmersion p N hp a.hom hN hL
    have := fineOpen_nonempty N hN hL
    have : IsIntegral (geometricCurve N L) := AlgebraicGeometry.isIntegral_of_isOpenImmersion i
    have : i.IsOver (baseField L) := ⟨fieldFibreOpen_comp p N hp a.hom hL⟩
    let e : (fieldFibre p N hp a.hom).functionField ≃ₐ[L] (geometricCurve N L).functionField :=
      AlgEquiv.ofRingEquiv (f := i.functionFieldEquiv) (i.functionFieldMap_algebraMap L)
    change d < gonality L (fieldFibre p N hp a.hom).functionField
    rw [e.gonality_eq]
    exact lt_of_not_ge (fun h ↦ hd.not_ge ((bound L).trans (Nat.mul_le_mul_left b h)))

include hN in
/-- The specialization criterion when the numerator is the primitive count itself. -/
theorem degree_lt_gonality_of_special_bound
    [SmoothOfRelativeDimension 1 (modelStructure p N hp)]
    [IsProper (modelStructure p N hp)] [GeometricallyIntegral (modelStructure p N hp)]
    (b d : ℕ) (hd : b*d < primitiveCount N)
    (bound : ∀ (K : Type) [Field K] [CharP K p] [IsAlgClosed K] [IsIntegral (geometricCurve N K)],
      primitiveCount N ≤ b * gonality K (geometricCurve N K).functionField)
    {K : Type} [Field K] (g : Spec (.of K) ⟶ Spec (.of R)) :
    d < fieldMorphismGonality (pullback.fst g (modelStructure p N hp)) :=
  degree_lt_gonality_of_scaled_special_bound p N hp hN 1 b d
    (by simpa only [one_mul] using hd)
    (fun L _ _ _ _ ↦ by simpa only [one_mul] using bound L) g

#print axioms degree_lt_gonality_of_scaled_special_bound
#print axioms degree_lt_gonality_of_special_bound

end
end SectionFive.GoodPrime
