import SectionFiveTernaryModel
import SectionFiveGeneralDegree
import ModularCanonicalThreeGeometricGonality

/-! # Gonality of field fibres of the modular curve over the localization at three -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity GonalitySpecialization
open NajmanSupersingular.YOneModel

namespace SectionFive.Ternary
noncomputable section

local notation "R" => modularThreeDVR
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem charThree {K : Type} [Field K]
    (g : Spec (.of K) ⟶ Spec (.of R)) (hg : g default = closedPoint R) : CharP K 3 := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective g
  have hg' : PrimeSpectrum.comap a.hom (default : Spec (.of K)) = closedPoint R :=
    (Spec.map_apply (f := a) _).symm.trans hg
  have hbot : (default : Spec (.of K)) = (⊥ : PrimeSpectrum K) := Subsingleton.elim _ _
  rw [hbot] at hg'
  have hker : RingHom.ker a.hom = maximalIdeal R := congrArg PrimeSpectrum.asIdeal hg'
  let e : ZMod 3 →+* K := (Ideal.Quotient.lift (maximalIdeal R) a.hom hker.ge).comp
    modularThreeResidueFieldIso.symm.toRingHom
  exact charP_of_injective_ringHom e.injective 3



variable (N : ℕ) [NeZero N] (h3 : ¬ 3 ∣ N) (hN : 4 ≤ N) (he : 2 ∣ N)

include hN in
private theorem fineOpen_nonempty {K : Type} [Field K] [IsAlgClosed K] (hK : (N : K) ≠ 0) :
    Nonempty (geometricCurve N K) := by
  classical
  let W := WeierstrassCurve.ofJ (0 : K)
  let X : EllObj (baseField K) := ⟨Spec (.of K), 𝟙 _, W.toEllipticCurveGeom⟩
  obtain ⟨P,hP⟩ := W.toEllipticCurveGeom.exists_isOfNaiveExactOrder (N := N) hK
  obtain ⟨f,-⟩ := (EllObj.existsUnique_hom_yOne (X := X) hN hP).exists
  exact ⟨f.base default⟩

/-- At every geometric closed fibre the supersingular estimate holds on the compactification. -/
theorem geometricClosedGonality {K : Type} [Field K] [IsAlgClosed K]
    (g : Spec (.of K) ⟶ Spec (.of R)) (hg : g default = closedPoint R) :
    letI := (model_good N h3 hN he).2.2
    (primitiveCount N : ℚ) / 120 ≤
      (fieldMorphismGonality (pullback.fst g (modelStructure N h3)) : ℚ) := by
  let : CharP K 3 := charThree g hg
  obtain ⟨a,rfl⟩ := Spec.map_surjective g
  let c := fieldFibreStructure N h3 a.hom
  have hc : GeometricallyIntegral c := (fieldFibre_good N h3 a.hom hN he).2.2
  let _ : (fieldFibre N h3 a.hom).Over (baseField K) := ⟨c⟩
  have : IsIntegral (fieldFibre N h3 a.hom) := GeometricallyIntegral.isIntegral_of_subsingleton c
  have hK : (N : K) ≠ 0 := (not_congr (CharP.cast_eq_zero_iff K 3 N)).mpr h3
  let i := fieldFibreOpen N h3 a.hom hK
  have : IsOpenImmersion i := fieldFibreOpen_isOpenImmersion N h3 a.hom hN hK
  have := fineOpen_nonempty N hN hK
  have : IsIntegral (geometricCurve N K) := AlgebraicGeometry.isIntegral_of_isOpenImmersion i
  have : i.IsOver (baseField K) := ⟨fieldFibreOpen_comp N h3 a.hom hK⟩
  let e : (fieldFibre N h3 a.hom).functionField ≃ₐ[K] (geometricCurve N K).functionField :=
    AlgEquiv.ofRingEquiv (f := i.functionFieldEquiv) (i.functionFieldMap_algebraMap K)
  have H := jordanTotient_div_120_le_gonality_char_three (K := K) hN
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3)
  rw [← primitiveCount_eq_jordanTotient (n := N) (by omega)] at H
  change _ ≤ (gonality K (fieldFibre N h3 a.hom).functionField : ℚ)
  simpa only [e.gonality_eq, Int.cast_natCast] using H

private theorem exists_properDegreeDivisorRepresentative_of_comp
    {X : Scheme} (j : X ⟶ projectiveLine R) [IsFinite j]
    (f : X ⟶ Spec (.of R)) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyIntegral f] (h : j ≫ (projectiveLine R ↘ Spec (.of R)) = f) (d : ℕ) :
    ∃ H : Over (Spec (.of R)), IsProper H.hom ∧
      Nonempty ((relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H) := by
  subst f
  exact ⟨finiteToProjectiveDegreeDivisorScheme R j d, inferInstance,
    ⟨finiteToProjectiveDegreeDivisorSchemeRepresentableBy R j d⟩⟩


/-- All field fibres, including the geometric generic fibre, satisfy the strict bound. -/
theorem degree_lt_gonality_of_fieldPoint (d : ℕ) (hd : 120*d < primitiveCount N)
    {K : Type} [Field K] (g : Spec (.of K) ⟶ Spec (.of R)) :
    letI := (model_good N h3 hN he).2.2
    d < fieldMorphismGonality (pullback.fst g (modelStructure N h3)) := by
  let X := model N h3
  let c := modelStructure N h3
  let : X.Over (Spec (.of R)) := ⟨c⟩
  let j := modelJMap N h3
  have : IsFinite j := modelJMap_isFinite N h3 hN
  have : j.IsOver (Spec (.of R)) := ⟨modelJMap_comp N h3⟩
  obtain ⟨hs,hp,hi⟩ := model_good N h3 hN he
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of R)) := hs
  have : IsProper (X ↘ Spec (.of R)) := hp
  have : GeometricallyIntegral (X ↘ Spec (.of R)) := hi
  apply degree_lt_gonality_of_properDivisors_of_closedPoint j d _ _ g
  · intro e _
    exact exists_properDegreeDivisorRepresentative_of_comp j c (modelJMap_comp N h3) e
  · intro L _ _ b hb
    have H := geometricClosedGonality N h3 hN he b hb
    have hq : (120 : ℚ)*d < primitiveCount N := by exact_mod_cast hd
    exact_mod_cast (show (d : ℚ) < _ from lt_of_lt_of_le ((lt_div_iff₀ (by norm_num : (0:ℚ)<120)).mpr (by linarith)) H)

#print axioms geometricClosedGonality
#print axioms degree_lt_gonality_of_fieldPoint

end
end SectionFive.Ternary
