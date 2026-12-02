import SectionFiveTernaryModel
import ModularCanonicalThreeTateSection
import DensityModularHenselFibreComparison

/-! # Sections of the three-local model and its ordinary Henselization -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry RationalYOneCompactification SporadicIsogenyDescent
open GonalityDensity NajmanSupersingular.YOneModel
open scoped PowerSeries LaurentSeries

namespace SectionFive.Ternary

noncomputable section

variable (N : ℕ) [NeZero N] (h3 : ¬ 3 ∣ N)

private abbrev LaurentRat := ℚ⸨X⸩
private abbrev FormalRat := ℚ⟦X⟧

set_option backward.isDefEq.respectTransparency false in
/-- The Laurent Tate curve with period `t^N` and marking `t` gives a rational point on the
proper generic curve by extending across `t = 0`. -/
theorem exists_generic_section (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    ∃ a : Spec (.of ℚ) ⟶ generic N h3, a ≫ genericStructure N h3 = 𝟙 _ := by
  let c := genericStructure N h3
  have : IsProper c := (fieldFibre_good N h3 (algebraMap modularThreeDVR ℚ) hN hEven).2.1
  let s := Spec.algebraMap ℚ FormalRat
  let sη := Spec.algebraMap FormalRat LaurentRat
  let s₀ := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : FormalRat →+* ℚ))
  obtain ⟨f⟩ := exists_tateLaurent_yOne_point N hN
  let f₀ : Spec (.of LaurentRat) ⟶ rationalYOne N := prod.lift (sη ≫ s) f
  let fη := f₀ ≫ genericOpen N h3
  have hfη : fη ≫ c = sη ≫ s := by
    change (f₀ ≫ genericOpen N h3) ≫ genericStructure N h3 = _
    rw [Category.assoc, genericOpen_comp]
    exact prod.lift_fst _ _
  let b := pullback.lift sη fη hfη.symm
  have hb : b ≫ pullback.fst s c = sη := pullback.lift_fst _ _ _
  obtain ⟨g, ⟨_, hg⟩, _⟩ := existsUnique_section_extension_over_dvr (pullback.fst s c) b hb
  refine ⟨s₀ ≫ g ≫ pullback.snd s c, ?_⟩
  change s₀ ≫ g ≫ pullback.snd s c ≫ c = _
  rw [← pullback.condition, ← Category.assoc g, hg, Category.id_comp]
  change Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : FormalRat →+* ℚ)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℚ FormalRat)) = 𝟙 _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hε : (PowerSeries.constantCoeff : FormalRat →+* ℚ).comp (algebraMap ℚ FormalRat) = RingHom.id ℚ :=
    RingHom.ext PowerSeries.constantCoeff_C
  rw [hε]
  exact Spec.map_id _

set_option backward.isDefEq.respectTransparency false in
/-- The rational point extends to a section of the arithmetic modular model at three. -/
theorem exists_model_section (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    ∃ a : Spec (.of modularThreeDVR) ⟶ model N h3, a ≫ modelStructure N h3 = 𝟙 _ := by
  obtain ⟨a, ha⟩ := exists_generic_section N h3 hN hEven
  let p := modelStructure N h3
  let b := a ≫ pullback.snd densityThreeGenericBase p
  have : IsProper p := (model_good N h3 hN hEven).2.1
  have hb : b ≫ p = densityThreeGenericBase := by
    change a ≫ pullback.snd densityThreeGenericBase p ≫ p = _
    rw [← pullback.condition, ← Category.assoc, ha, Category.id_comp]
  obtain ⟨x, ⟨_, hx⟩, _⟩ := existsUnique_section_extension_over_dvr p b hb
  exact ⟨x, hx⟩

abbrev henselModel := pullback densityThreeHenselBase (modelStructure N h3)

abbrev henselStructure : henselModel N h3 ⟶ Spec (.of modularThreeHenselDVR) := pullback.fst _ _

theorem henselModel_good (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    SmoothOfRelativeDimension 1 (henselStructure N h3) ∧
      IsProper (henselStructure N h3) ∧ GeometricallyIntegral (henselStructure N h3) := by
  obtain ⟨hs, hp, hi⟩ := model_good N h3 hN hEven
  have h := (IsPullback.of_hasPullback densityThreeHenselBase (modelStructure N h3)).flip
  exact ⟨MorphismProperty.of_isPullback h hs, MorphismProperty.of_isPullback h hp,
    MorphismProperty.of_isPullback h hi⟩

/-- Base change gives a section on the model over the ordinary Henselization. -/
theorem exists_henselModel_section (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    ∃ a : Spec (.of modularThreeHenselDVR) ⟶ henselModel N h3, a ≫ henselStructure N h3 = 𝟙 _ := by
  obtain ⟨a, ha⟩ := exists_model_section N h3 hN hEven
  exact ⟨pullback.lift (𝟙 _) (densityThreeHenselBase ≫ a)
    (by rw [Category.id_comp, Category.assoc, ha, Category.comp_id]), pullback.lift_fst _ _ _⟩

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary Henselian fibre over nine elements is the base change of the actual
three-local model by the same coefficient map. -/
def henselNineOverIso :
    Over.mk (pullback.fst densityThreeHenselNineBase (henselStructure N h3)) ≅
      Over.mk (fieldFibreStructure N h3 ((algebraMap (ZMod 3) TernaryNine).comp modularThreeResidueMap)) :=
  (Over.isoMk (f := Over.mk (pullback.fst densityThreeHenselNineBase (henselStructure N h3)))
      (g := Over.mk (pullback.fst (densityThreeHenselNineBase ≫ densityThreeHenselBase)
        (modelStructure N h3)))
      (pullbackRightPullbackFstIso densityThreeHenselBase (modelStructure N h3)
      densityThreeHenselNineBase)
      (pullbackRightPullbackFstIso_hom_fst densityThreeHenselBase (modelStructure N h3)
        densityThreeHenselNineBase)) ≪≫
    eqToIso (congrArg (fun z ↦ Over.mk (pullback.fst z (modelStructure N h3))) densityThreeHenselNineBase_comp)

#print axioms exists_generic_section
#print axioms exists_model_section
#print axioms henselModel_good
#print axioms exists_henselModel_section
#print axioms henselNineOverIso

end
end SectionFive.Ternary
