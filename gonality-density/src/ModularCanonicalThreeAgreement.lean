import ModularCanonicalThreeFamily
import ModularCanonicalDensityModel
import DensityTernaryModular

/-!
# Frobenius and diamond agreement on the actual special fibre over nine elements
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace NajmanSupersingular.YOneModel

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev ternaryNineReduction : modularThreeDVR →+* TernaryNine :=
  (algebraMap (ZMod 3) TernaryNine).comp modularThreeResidueMap

/-- The given extension of the residue map presents the actual DVR fibre over nine elements. -/
abbrev densityThreeNineBase : baseField TernaryNine ⟶ Spec (.of modularThreeDVR) :=
  Spec.map (CommRingCat.ofHom ternaryNineReduction)

abbrev densityModularThreeNine (k : ℕ) :=
  pullback densityThreeNineBase (densityModularThreeStructure k)

abbrev densityModularThreeNineStructure (k : ℕ) :
    densityModularThreeNine k ⟶ baseField TernaryNine :=
  pullback.fst _ _

/-- The actual fine open inside the nine-element fibre of the canonical DVR model. -/
def densityModularThreeNineOpen (k : ℕ) :
    geometricCurve (towerLevel k) TernaryNine ⟶ densityModularThreeNine k :=
  modularCanonicalThreeFiberOpen (towerLevel k) (primeThreeLevel_nonzero k)
    ternaryNineReduction (towerLevel_nonzero_char_three k TernaryNine)

theorem densityModularThreeNineOpen_isOpenImmersion (k : ℕ) :
    IsOpenImmersion (densityModularThreeNineOpen k) :=
  modularCanonicalThreeFiberOpen_isOpenImmersion (towerLevel k) (towerLevel_ge_four k)
    (primeThreeLevel_nonzero k) ternaryNineReduction (towerLevel_nonzero_char_three k TernaryNine)

@[reassoc (attr := simp)]
theorem densityModularThreeNineOpen_comp (k : ℕ) :
    densityModularThreeNineOpen k ≫ densityModularThreeNineStructure k =
      structureMap (towerLevel k) TernaryNine :=
  modularCanonicalThreeFiberOpen_comp (towerLevel k) (primeThreeLevel_nonzero k)
    ternaryNineReduction (towerLevel_nonzero_char_three k TernaryNine)

/-- The density argument uses one smooth proper curve with geometrically integral fibres
over the DVR at three. -/
theorem densityModularThreeStructure_good (k : ℕ) :
    SmoothOfRelativeDimension 1 (densityModularThreeStructure k) ∧
    IsProper (densityModularThreeStructure k) ∧
    GeometricallyIntegral (densityModularThreeStructure k) := by
  obtain ⟨hs, hp⟩ := densityModularThreeStructure_smooth_proper k
  exact ⟨hs, hp, modularCanonicalThree_primeThreeLevel_geometricallyIntegral k⟩

theorem densityModularThreeNineStructure_good (k : ℕ) :
    SmoothOfRelativeDimension 1 (densityModularThreeNineStructure k) ∧
    IsProper (densityModularThreeNineStructure k) ∧
    GeometricallyIntegral (densityModularThreeNineStructure k) := by
  obtain ⟨hs, hp, hi⟩ := densityModularThreeStructure_good k
  have h := (IsPullback.of_hasPullback densityThreeNineBase (densityModularThreeStructure k)).flip
  exact ⟨MorphismProperty.of_isPullback h hs, MorphismProperty.of_isPullback h hp,
    MorphismProperty.of_isPullback h hi⟩

private abbrev ternaryGeomReduction : modularThreeDVR →+* TernaryGeom :=
  (algebraMap (ZMod 3) TernaryGeom).comp modularThreeResidueMap

private theorem ternaryBaseChange_comp_densityThreeNineBase :
    ternaryBaseChange ≫ densityThreeNineBase = Spec.map (CommRingCat.ofHom ternaryGeomReduction) := by
  unfold ternaryBaseChange
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact (IsAlgClosed.lift : TernaryNine →ₐ[ZMod 3] TernaryGeom).commutes (modularThreeResidueMap x)

/-- The geometric fibre used in the ninth-power Frobenius argument is the actual canonical
modular curve over the algebraic closure of `𝔽₃`. -/
def densityModularThreeNineGeom_iso (k : ℕ) :
    pullback (densityModularThreeNineStructure k) ternaryBaseChange ≅
      modularJLineFiber (towerLevel k) TernaryGeom (towerLevel_nonzero_char_three k TernaryGeom) :=
  pullbackSymmetry _ _ ≪≫
    pullbackRightPullbackFstIso densityThreeNineBase (densityModularThreeStructure k) ternaryBaseChange ≪≫
    pullback.congrHom ternaryBaseChange_comp_densityThreeNineBase rfl ≪≫
    modularCanonicalThreeFiber_iso (towerLevel k) (primeThreeLevel_nonzero k)
      ternaryGeomReduction (towerLevel_nonzero_char_three k TernaryGeom)

@[reassoc (attr := simp)]
theorem densityModularThreeNineGeom_iso_comp (k : ℕ) :
    (densityModularThreeNineGeom_iso k).hom ≫ modularJLineFiberStructure (towerLevel k)
        TernaryGeom (towerLevel_nonzero_char_three k TernaryGeom) =
      pullback.snd (densityModularThreeNineStructure k) ternaryBaseChange := by
  unfold densityModularThreeNineGeom_iso
  simp [pullback.congrHom]

/-- On the actual canonical special fibre, the geometric ninth-power Frobenius and the
extending diamond operator agree at all the distinct sections indexed by the supersingular
level structures in Theorem 1.3(a). -/
theorem densityModularThreeNine_agreement (k : ℕ) :
    let c₀ := densityModularThreeNineStructure k
    let C := pullback c₀ ternaryBaseChange
    let p := pullback.snd c₀ ternaryBaseChange
    ∃ D : C ≅ C, D.hom ≫ p = p ∧
      ∃ x : ternaryAgreementPoints k → (baseField TernaryGeom ⟶ C),
        (∀ t, x t ≫ p = 𝟙 _) ∧
        Function.Injective (fun t ↦ x t (IsLocalRing.closedPoint TernaryGeom)) ∧
        ∀ t, x t ≫ GonalityDensity.baseChangedFrobenius ternaryBaseChange 2 ternaryNine_card c₀ =
          x t ≫ D.hom := by
  dsimp only
  let c₀ := densityModularThreeNineStructure k
  let i := densityModularThreeNineOpen k
  have : IsOpenImmersion i := densityModularThreeNineOpen_isOpenImmersion k
  have h := IsPullback.of_hasPullback c₀ ternaryBaseChange
  obtain ⟨hs, hp, hi⟩ := densityModularThreeNineStructure_good k
  have : SmoothOfRelativeDimension 1 (pullback.snd c₀ ternaryBaseChange) :=
    MorphismProperty.of_isPullback h hs
  have : IsProper (pullback.snd c₀ ternaryBaseChange) := MorphismProperty.of_isPullback h hp
  have : IsIntegral (pullback c₀ ternaryBaseChange) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ h
  exact ternaryCompactificationAgreement k c₀ i (densityModularThreeNineOpen_comp k)

#print axioms densityModularThreeNineOpen_comp
#print axioms densityModularThreeStructure_good
#print axioms densityModularThreeNineStructure_good
#print axioms densityModularThreeNineGeom_iso_comp
#print axioms densityModularThreeNine_agreement

end
end NajmanSupersingular.YOneModel
