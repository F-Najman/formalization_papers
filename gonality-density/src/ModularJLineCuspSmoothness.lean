import ModularJLineFinite
import ModularJLineQuasiFinite
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Completed boundary charts on the canonical modular model

The relative normalization of the projective j-line is proper over the arithmetic base.
Over a perfect field, completed Tate root charts at the closed boundary points suffice
for smoothness of the canonical fibre.
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]

/-- Base change of the canonical modular normalization to a field in which the level is a unit. -/
abbrev modularJLineFiber (K : Type) [Field K] (h : (N : K) ≠ 0) :=
  pullback (modularNormalizationStructure N) (toLevelInvertBase N K h)

abbrev modularJLineFiberStructure (K : Type) [Field K] (h : (N : K) ≠ 0) :
    modularJLineFiber N K h ⟶ baseField K := pullback.snd _ _

private def modularJLineOverMap :
    Over.mk (levelStructure N (levelInvertBase N)) ⟶ Over.mk (modularNormalizationStructure N) :=
  Over.homMk (modularToJLineNormalization N) (modularToJLineNormalization_comp N)

/-- The actual noncuspidal modular open in the fibre of the canonical normalization. -/
def openToModularJLineFiber (K : Type) [Field K] (h : (N : K) ≠ 0) :
    geometricCurve N K ⟶ modularJLineFiber N K h :=
  (isPullback_levelInvertBase N K h).isoPullback.hom ≫
    ((Over.pullback (toLevelInvertBase N K h)).map (modularJLineOverMap N)).left

theorem openToModularJLineFiber_isOpenImmersion (hN : 4 ≤ N) (K : Type) [Field K]
    (h : (N : K) ≠ 0) : IsOpenImmersion (openToModularJLineFiber N K h) := by
  have hj : IsOpenImmersion (modularJLineOverMap N).left :=
    modularToJLineNormalization_isOpenImmersion N hN
  have : IsOpenImmersion
      ((Over.pullback (toLevelInvertBase N K h)).map (modularJLineOverMap N)).left :=
    MorphismProperty.of_isPullback
      (Over.isPullback_pullback_map_left (toLevelInvertBase N K h) (modularJLineOverMap N)).flip hj
  unfold openToModularJLineFiber
  infer_instance

theorem openToModularJLineFiber_comp (K : Type) [Field K] (h : (N : K) ≠ 0) :
    openToModularJLineFiber N K h ≫ modularJLineFiberStructure N K h = structureMap N K := by
  simp [openToModularJLineFiber, Category.assoc]

theorem modularJLineFiberStructure_isProper (hN : 4 ≤ N) (K : Type) [Field K]
    (h : (N : K) ≠ 0) : IsProper (modularJLineFiberStructure N K h) := by
  have := modularNormalizationStructure_isProper N hN
  infer_instance

/-- At every closed boundary point, it suffices to exhibit the completed stalk as a tame
root chart over a field. Then the whole canonical fibre over a perfect field is smooth. -/
theorem modularJLineFiber_smooth_of_completed_boundary (hN : 4 ≤ N) (K : Type) [Field K]
    [PerfectField K] (h : (N : K) ≠ 0)
    (hCharts : ∀ x : modularJLineFiber N K h, IsClosed ({x} : Set _) →
      x ∉ Set.range (openToModularJLineFiber N K h) →
        ∃ (L : Type) (_ : Field L) (e : ℕ), e ≠ 0 ∧
          Nonempty (AdicCompletion (IsLocalRing.maximalIdeal ((modularJLineFiber N K h).presheaf.stalk x))
            ((modularJLineFiber N K h).presheaf.stalk x) ≃+* cuspRootCover L e)) :
    Smooth (modularJLineFiberStructure N K h) := by
  let f := modularJLineFiberStructure N K h
  let i := openToModularJLineFiber N K h
  have : IsOpenImmersion i := openToModularJLineFiber_isOpenImmersion N hN K h
  have : IsProper f := modularJLineFiberStructure_isProper N hN K h
  have : IsLocallyNoetherian (modularJLineFiber N K h) := LocallyOfFiniteType.isLocallyNoetherian f
  have : JacobsonSpace (modularJLineFiber N K h) := LocallyOfFiniteType.jacobsonSpace f
  have hbase := smoothOfRelativeDimension_one_levelInvertBase N hN
  have : SmoothOfRelativeDimension 1 (structureMap N K) :=
    MorphismProperty.of_isPullback (isPullback_levelInvertBase N K h) hbase
  have : Smooth (i ≫ f) := by
    rw [openToModularJLineFiber_comp]
    exact SmoothOfRelativeDimension.smooth 1 _
  refine f.smoothLocus_eq_top_iff.mp ?_
  by_contra hn
  have hns : ((f.smoothLocus : Set (modularJLineFiber N K h))ᶜ).Nonempty := by
    by_contra he
    apply hn
    exact top_unique fun x _ ↦ not_not.mp (fun hx ↦ he ⟨x, hx⟩)
  obtain ⟨x, hx, hc⟩ := nonempty_inter_closedPoints hns f.smoothLocus.isOpen.isClosed_compl.isLocallyClosed
  have hx' : x ∉ Set.range i := by
    rintro ⟨y, rfl⟩
    apply hx
    change y ∈ i ⁻¹ᵁ f.smoothLocus
    rw [i.preimage_smoothLocus_eq f, (i ≫ f).smoothLocus_eq_top]
    trivial
  obtain ⟨L, _, e, he, ⟨chart⟩⟩ := hCharts x hc hx'
  have := regular_of_completed_specialCusp he chart
  exact hx f.mem_smoothLocus_of_isRegularLocalRing_stalk

private instance canonicalThreeLevel_neZero (k : ℕ) : NeZero (primeThreeLevel k) :=
  ⟨Nat.mul_ne_zero (by decide) (pow_ne_zero _ (by decide))⟩

abbrev modularJLineAtThree (k : ℕ) :=
  modularJLineFiber (primeThreeLevel k) (ZMod 3) (primeThreeLevel_nonzero k)

abbrev modularJLineAtThreeStructure (k : ℕ) : modularJLineAtThree k ⟶ baseField (ZMod 3) :=
  modularJLineFiberStructure (primeThreeLevel k) (ZMod 3) (primeThreeLevel_nonzero k)

abbrev openToModularJLineAtThree (k : ℕ) :
    geometricCurve (primeThreeLevel k) (ZMod 3) ⟶ modularJLineAtThree k :=
  openToModularJLineFiber (primeThreeLevel k) (ZMod 3) (primeThreeLevel_nonzero k)

/-- For level `37 · 2^(k+1)` the completed root charts at the closed boundary points are
sufficient for smoothness at `3`. Arithmetic finiteness is already available. -/
theorem modularJLineAtThree_smooth_of_completed_boundary (k : ℕ)
    (hCharts : ∀ x : modularJLineAtThree k, IsClosed ({x} : Set _) →
      x ∉ Set.range (openToModularJLineAtThree k) →
        ∃ (L : Type) (_ : Field L) (e : ℕ), e ≠ 0 ∧
          Nonempty (AdicCompletion (IsLocalRing.maximalIdeal ((modularJLineAtThree k).presheaf.stalk x))
            ((modularJLineAtThree k).presheaf.stalk x) ≃+* cuspRootCover L e)) :
    Smooth (modularJLineAtThreeStructure k) :=
  modularJLineFiber_smooth_of_completed_boundary (primeThreeLevel k) (four_le_primeThreeLevel k)
    (ZMod 3) (primeThreeLevel_nonzero k) hCharts

#print axioms openToModularJLineFiber_isOpenImmersion
#print axioms modularJLineFiberStructure_isProper
#print axioms modularJLineAtThree_smooth_of_completed_boundary

end
end NajmanSupersingular.YOneModel
