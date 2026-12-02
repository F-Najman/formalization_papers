import ModularCanonicalThreeDVR
import RationalYOneCompactification

/-!
# Comparing the density model with the rational sporadicity endpoint

The canonical model localized at three has one generic fibre over `ℚ` and the
specified field fibres in characteristic three. Density transfers to the existing
rational endpoint across the common finite-boundary `Y₁` open.
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open RationalYOneCompactification GonalityIsogenyClass SporadicIsogenyDescent

namespace NajmanSupersingular.YOneModel

noncomputable section

private instance levelAtThree_neZero (k : ℕ) : NeZero (primeThreeLevel k) :=
  ⟨Nat.mul_ne_zero (by decide) (pow_ne_zero _ (by decide))⟩

private theorem levelAtThree_even (k : ℕ) : 2 ∣ primeThreeLevel k :=
  dvd_mul_of_dvd_right (dvd_pow_self 2 (Nat.succ_ne_zero k)) _

/-- The arithmetic canonical modular curve at three at the levels of Theorem 1.5. -/
abbrev densityModularThreeModel (k : ℕ) :=
  modularCanonicalThreeModel (primeThreeLevel k) (primeThreeLevel_nonzero k)

abbrev densityModularThreeStructure (k : ℕ) :
    densityModularThreeModel k ⟶ Spec (.of modularThreeDVR) :=
  modularCanonicalThreeStructure (primeThreeLevel k) (primeThreeLevel_nonzero k)

theorem densityModularThreeStructure_smooth_proper (k : ℕ) :
    SmoothOfRelativeDimension 1 (densityModularThreeStructure k) ∧
      IsProper (densityModularThreeStructure k) :=
  modularCanonicalThreeStructure_smooth_proper _ (four_le_primeThreeLevel k)
    (levelAtThree_even k) (primeThreeLevel_nonzero k)

/-- The map of the generic point of the arithmetic base, whose fraction field is `ℚ`. -/
abbrev densityThreeGenericBase : Spec (.of ℚ) ⟶ Spec (.of modularThreeDVR) :=
  Spec.map (CommRingCat.ofHom (algebraMap modularThreeDVR ℚ))

abbrev densityModularThreeGeneric (k : ℕ) :=
  pullback densityThreeGenericBase (densityModularThreeStructure k)

abbrev densityModularThreeGenericStructure (k : ℕ) :
    densityModularThreeGeneric k ⟶ Spec (.of ℚ) :=
  pullback.fst _ _

private theorem levelAtThree_rat_ne (k : ℕ) : (primeThreeLevel k : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (NeZero.ne _)

/-- The same rational fine open as used for the paper's degree-six points, in the generic
fibre of the canonical model at three. -/
def densityModularThreeGenericOpen (k : ℕ) :
    rationalYOne (level k) ⟶ densityModularThreeGeneric k :=
  (productIso (primeThreeLevel k) (baseField ℚ)).inv ≫
    modularCanonicalThreeFiberOpen (primeThreeLevel k) (primeThreeLevel_nonzero k)
      (algebraMap modularThreeDVR ℚ) (levelAtThree_rat_ne k)

theorem densityModularThreeGenericOpen_isOpenImmersion (k : ℕ) :
    IsOpenImmersion (densityModularThreeGenericOpen k) := by
  have := modularCanonicalThreeFiberOpen_isOpenImmersion (primeThreeLevel k)
    (four_le_primeThreeLevel k) (primeThreeLevel_nonzero k) (algebraMap modularThreeDVR ℚ)
    (levelAtThree_rat_ne k)
  unfold densityModularThreeGenericOpen
  infer_instance

theorem densityModularThreeGenericOpen_comp (k : ℕ) :
    densityModularThreeGenericOpen k ≫ densityModularThreeGenericStructure k =
      rationalStructureMap (level k) := by
  unfold densityModularThreeGenericOpen
  rw [Category.assoc, modularCanonicalThreeFiberOpen_comp]
  let e := productIso (primeThreeLevel k) (baseField ℚ)
  have h : e.hom ≫ prod.fst = structureMap (primeThreeLevel k) ℚ := prod.lift_fst _ _
  rw [← h, Iso.inv_hom_id_assoc]

theorem densityModularThreeGeneric_finite_boundary (k : ℕ) :
    (Set.range (densityModularThreeGenericOpen k))ᶜ.Finite := by
  let N := primeThreeLevel k
  let hK := levelAtThree_rat_ne k
  let h3 := primeThreeLevel_nonzero k
  let t := modularCanonicalThreeFiber_iso N h3 (algebraMap modularThreeDVR ℚ) hK
  let e := productIso N (baseField ℚ)
  let i := openToModularJLineFiber N ℚ hK
  have hf : (Set.range i)ᶜ.Finite :=
    modularJLineFiber_finite_boundary N (four_le_primeThreeLevel k) (levelAtThree_even k) ℚ hK
  refine (hf.preimage t.hom.homeomorph.injective.injOn).subset ?_
  intro x hx hx'
  obtain ⟨y, hy⟩ := hx'
  apply hx
  refine ⟨e.hom y, ?_⟩
  change ((e.hom ≫ e.inv ≫ i ≫ t.inv) y) = x
  rw [Iso.hom_inv_id_assoc]
  change t.inv (i y) = x
  have htx : t.inv (t.hom x) = x :=
    congrArg (fun f : densityModularThreeGeneric k ⟶ densityModularThreeGeneric k ↦ f x) t.hom_inv_id
  exact (congrArg t.inv hy).trans htx

/-- The actual generic fibre and the rational compactification in the sporadicity file
have finite degree-`d` sets simultaneously. -/
theorem densityModularThreeGeneric_finite_pointsOfDegree_iff (k d : ℕ) :
    (SporadicLifts.pointsOfDegree (densityModularThreeGenericStructure k) d).Finite ↔
      (SporadicLifts.pointsOfDegree (levelClosureStructure k) d).Finite := by
  have := densityModularThreeGenericOpen_isOpenImmersion k
  have h := (densityModularThreeStructure_smooth_proper k).2
  have hp : IsProper (densityModularThreeGenericStructure k) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip h
  have := LocallyOfFiniteType.jacobsonSpace (densityModularThreeGenericStructure k)
  have := LocallyOfFiniteType.jacobsonSpace (levelClosureStructure k)
  have hg := SporadicCompactification.finite_closedPoints_degree_iff
    (densityModularThreeGenericStructure k) (densityModularThreeGenericOpen k)
    (densityModularThreeGeneric_finite_boundary k) (· = d)
  have hr := SporadicCompactification.finite_closedPoints_degree_iff
    (levelClosureStructure k) (levelOpenImmersion k) (levelClosure_finite_boundary k) (· = d)
  rw [densityModularThreeGenericOpen_comp] at hg
  rw [openToProperClosure_comp] at hr
  exact hg.trans hr.symm

/-- Density bounds on the arithmetic model's generic fibre are exactly the bounds needed
at the existing rational sporadicity endpoint. -/
theorem densityModularThreeGeneric_densityBound_iff (k a c : ℕ) :
    SporadicLifts.DensityBound (densityModularThreeGenericStructure k) a c ↔
      SporadicLifts.DensityBound (levelClosureStructure k) a c :=
  ⟨fun h d hd ↦ (densityModularThreeGeneric_finite_pointsOfDegree_iff k d).mp (h d hd),
    fun h d hd ↦ (densityModularThreeGeneric_finite_pointsOfDegree_iff k d).mpr (h d hd)⟩

#print axioms densityModularThreeStructure_smooth_proper
#print axioms densityModularThreeGenericOpen_comp
#print axioms densityModularThreeGeneric_finite_pointsOfDegree_iff
#print axioms densityModularThreeGeneric_densityBound_iff

end
end NajmanSupersingular.YOneModel
