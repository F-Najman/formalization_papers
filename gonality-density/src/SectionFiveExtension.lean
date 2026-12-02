import ModularComplexParametrization
import RationalYOneCompactification
import Lemma43Intersection

/-! # Extending maps of rational modular opens to finite flat maps of curves -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open RationalYOneCompactification SporadicIsogenyDescent NajmanSupersingular.YOneModel

namespace SectionFive
noncomputable section

/-- Integrality of the rational fine moduli scheme in its product presentation. -/
theorem rationalOpenIntegral (N : ℕ) (hN : 4 ≤ N) : IsIntegral (rationalYOne N) := by
  let : NeZero N := ⟨by omega⟩
  have : GeometricallyIntegral (structureMap N ℚ) := geometricCurve_rat_geometricallyIntegral N hN
  have : IsIntegral (geometricCurve N ℚ) := GeometricallyIntegral.isIntegral_of_subsingleton (structureMap N ℚ)
  have : Nonempty (rationalYOne N) := Nonempty.map (productIso N (baseField ℚ)).hom inferInstance
  exact isIntegral_of_isOpenImmersion (productIso N (baseField ℚ)).inv

variable (N M : ℕ) (hN : 4 ≤ N) (hM : 4 ≤ M)
local instance openOver (L : ℕ) : (rationalYOne L).Over (Spec (.of ℚ)) := ⟨rationalStructureMap L⟩

/-- The normalized rational model of the paper's modular curve. -/
abbrev curve (L : ℕ) (hL : 4 ≤ L) := @normalizedCurve L hL (rationalOpenIntegral L hL)
abbrev inclusion (L : ℕ) (hL : 4 ≤ L) := @openToNormalizedCurve L hL (rationalOpenIntegral L hL)

theorem exists_finite_flat_extension
    (f : rationalYOne N ⟶ rationalYOne M) [IsDominant f]
    (hf : f ≫ rationalStructureMap M = rationalStructureMap N) :
    ∃! F : curve N hN ⟶ curve M hM,
      inclusion N hN ≫ F = f ≫ inclusion M hM ∧
      F ≫ (curve M hM ↘ Spec (.of ℚ)) = (curve N hN ↘ Spec (.of ℚ)) ∧
      IsDominant F ∧ IsFinite F ∧ Flat F := by
  let := rationalOpenIntegral N hN
  let := rationalOpenIntegral M hM
  let i := inclusion N hN
  let j := inclusion M hM
  have : i.IsOver (Spec (.of ℚ)) := ⟨openToNormalizedCurve_comp N hN⟩
  have : j.IsOver (Spec (.of ℚ)) := ⟨openToNormalizedCurve_comp M hM⟩
  have : f.IsOver (Spec (.of ℚ)) := ⟨hf⟩
  let a : (curve N hN).functionField ≃ₐ[ℚ] (rationalYOne N).functionField :=
    AlgEquiv.ofRingEquiv (f := i.functionFieldEquiv) (i.functionFieldMap_algebraMap ℚ)
  let ψ := a.symm.toAlgHom.comp ((f ≫ j).functionFieldAlgHom ℚ)
  let F := Scheme.homOfFunctionFieldAlgHom (Scheme.IsCurveOver.valuationRing_stalk ℚ (curve N hN)) ψ
  have hF : i ≫ F = f ≫ j := by
    apply Scheme.Hom.ext_of_functionFieldMap_eq (Spec (.of ℚ))
    rw [Scheme.Hom.functionFieldMap_comp, Scheme.functionFieldMap_homOfFunctionFieldAlgHom]
    exact CommRingCat.hom_ext (RingHom.ext fun z ↦ a.apply_symm_apply ((f ≫ j).functionFieldMap z))
  have : RelativeDimensionLE 1 (curve M hM ↘ Spec (.of ℚ)) :=
    (relativeDimensionLE_iff_of_field _).mpr (Scheme.IsCurveOver.topologicalKrullDim_eq_one ℚ).le
  refine ⟨F, ⟨hF, HomIsOver.comp_over, inferInstance, GonalityDensity.isFinite_dominant_curve (k := ℚ) F,
    F.flat_of_isDominant_of_smooth (curve M hM ↘ Spec (.of ℚ))⟩, ?_⟩
  rintro G ⟨hG, hover, hdom, _⟩
  have : IsDominant G := hdom
  have : G.IsOver (Spec (.of ℚ)) := ⟨hover⟩
  apply Scheme.Hom.ext_of_functionFieldMap_eq (Spec (.of ℚ))
  have heq : i ≫ G = i ≫ F := hG.trans hF.symm
  have he : (i ≫ G).functionFieldMap = (i ≫ F).functionFieldMap := by congr 1
  rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp] at he
  exact CommRingCat.hom_ext (RingHom.ext fun z ↦ a.injective (congrArg (fun t : CommRingCat.of (curve M hM).functionField ⟶ CommRingCat.of (rationalYOne N).functionField ↦ t z) he))

end
end SectionFive

#print axioms SectionFive.exists_finite_flat_extension
