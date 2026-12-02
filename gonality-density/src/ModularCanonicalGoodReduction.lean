import ModularJLineFiniteChart
import TateCanonicalFieldRegularity
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber

/-!
# Smooth proper canonical modular models at even level

The fine moduli open covers the finite chart of the canonical normalization.
All other points lie over infinity, where the Tate charts give regularity
on every geometric fibre.
-/

open AlgebraicGeometry CategoryTheory Limits Polynomial
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]

local notation "B" => PrimeToLevelRing N

/-- The prime-to-level base algebra of a field in which the level is invertible. -/
abbrev modularJLineCoefficientAlgebra (K : Type) [Field K] (hK : (N : K) ≠ 0) : Algebra B K :=
  (IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom K)
    (by simpa only [map_natCast] using isUnit_iff_ne_zero.mpr hK)).toAlgebra

private theorem canonicalJLineModelOverField_isPullback (K : Type) [Field K]
    (hK : (N : K) ≠ 0) :
    let _ := modularJLineCoefficientAlgebra N K hK
    IsPullback
      (pullback.fst (modularNormalizationToJLine N) (projectiveLine.baseChangeProjection B K))
      (canonicalJLineMapOverField N K ≫ (projectiveLine K ↘ baseField K))
      (modularNormalizationStructure N) (toLevelInvertBase N K hK) := by
  let _ := modularJLineCoefficientAlgebra N K hK
  exact (IsPullback.of_hasPullback _ _).paste_vert (projectiveLine.isPullback_baseChangeProjection B K)

/-- The field model defined using the projective j-line is the corresponding fibre of the
arithmetic canonical model. -/
def canonicalJLineModelOverField_iso_fiber (K : Type) [Field K] (hK : (N : K) ≠ 0) :
    let _ := modularJLineCoefficientAlgebra N K hK
    canonicalJLineModelOverField N K ≅ modularJLineFiber N K hK :=
  (canonicalJLineModelOverField_isPullback N K hK).isoPullback

/-- The canonical fibre's map to the projective j-line over the coefficient field. -/
def modularJLineFiberJMap (K : Type) [Field K] (hK : (N : K) ≠ 0) :
    modularJLineFiber N K hK ⟶ projectiveLine K :=
  let _ := modularJLineCoefficientAlgebra N K hK
  (canonicalJLineModelOverField_iso_fiber N K hK).inv ≫ canonicalJLineMapOverField N K

theorem modularJLineFiberJMap_isFinite (hN : 4 ≤ N) (K : Type) [Field K]
    (hK : (N : K) ≠ 0) : IsFinite (modularJLineFiberJMap N K hK) := by
  let _ := modularJLineCoefficientAlgebra N K hK
  have : IsFinite (modularNormalizationToJLine N) := modularNormalizationToJLine_isFinite N hN
  unfold modularJLineFiberJMap
  infer_instance

private theorem modularJLineFiberJMap_comp (K : Type) [Field K] (hK : (N : K) ≠ 0) :
    let _ := modularJLineCoefficientAlgebra N K hK
    modularJLineFiberJMap N K hK ≫ projectiveLine.baseChangeProjection B K =
      pullback.fst (modularNormalizationStructure N) (toLevelInvertBase N K hK) ≫
        modularNormalizationToJLine N := by
  let _ := modularJLineCoefficientAlgebra N K hK
  let b := projectiveLine.baseChangeProjection B K
  let h := canonicalJLineModelOverField_isPullback N K hK
  change ((h.isoPullback.inv ≫ pullback.snd (modularNormalizationToJLine N) b) ≫ b) = _
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, h.isoPullback_inv_fst]

private theorem modularJLineFiber_fst_mem_range_iff (K : Type) [Field K] (hK : (N : K) ≠ 0)
    (x : modularJLineFiber N K hK) :
    pullback.fst (modularNormalizationStructure N) (toLevelInvertBase N K hK) x ∈
      Set.range (modularToJLineNormalization N) ↔ x ∈ Set.range (openToModularJLineFiber N K hK) := by
  let f := toLevelInvertBase N K hK
  let j : Over.mk (levelStructure N (levelInvertBase N)) ⟶ Over.mk (modularNormalizationStructure N) :=
    Over.homMk (modularToJLineNormalization N) (modularToJLineNormalization_comp N)
  let p := (Over.pullback f).map j
  let h := Over.isPullback_pullback_map_left f j
  have hg : openToModularJLineFiber N K hK = (isPullback_levelInvertBase N K hK).isoPullback.hom ≫
      p.left := rfl
  rw [hg]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback h x y hy.symm
    refine ⟨(isPullback_levelInvertBase N K hK).isoPullback.inv z, ?_⟩
    change ((isPullback_levelInvertBase N K hK).isoPullback.inv ≫
      (isPullback_levelInvertBase N K hK).isoPullback.hom ≫ p.left) z = x
    rwa [Iso.inv_hom_id_assoc]
  · rintro ⟨y, rfl⟩
    let z := (isPullback_levelInvertBase N K hK).isoPullback.hom y
    refine ⟨pullback.fst (levelStructure N (levelInvertBase N)) f z, ?_⟩
    change (pullback.fst (levelStructure N (levelInvertBase N)) f ≫ j.left) z =
      (p.left ≫ pullback.fst (modularNormalizationStructure N) f) z
    exact congrArg (fun m : (pullback (levelStructure N (levelInvertBase N)) f) ⟶
      normalizedModularJLine N ↦ m z) h.w.symm

/-- Every point outside the actual noncuspidal open of the canonical fibre maps to
j-infinity over that field. -/
theorem modularJLineFiber_boundary_above_infinity_of_finite [IsFinite (primeToLevelModularAffineJMap N)]
    (K : Type) [Field K] (hK : (N : K) ≠ 0) (x : modularJLineFiber N K hK)
    (hx : x ∉ Set.range (openToModularJLineFiber N K hK)) :
    (modularJLineFiberJMap N K hK) x ∈ Set.range (projectiveLine.infinitySection K) := by
  let _ := modularJLineCoefficientAlgebra N K hK
  rw [projectiveLine.range_infinitySection]
  rintro ⟨a, ha⟩
  apply hx
  apply (modularJLineFiber_fst_mem_range_iff N K hK x).mp
  rw [modularToJLineNormalization_range_eq_of_finite N]
  let m : Spec (.of K[X]) ⟶ Spec (.of B[X]) := Spec.map (CommRingCat.ofHom
    (Polynomial.mapRingHom (algebraMap B K)))
  refine ⟨m a, ?_⟩
  change (m ≫ projectiveLine.polynomialChartι B 0) a = _
  rw [← projectiveLine.polynomialChartι_comp_baseChangeProjection, Scheme.Hom.comp_apply, ha,
    ← Scheme.Hom.comp_apply, modularJLineFiberJMap_comp]
  rfl

theorem modularJLineFiber_boundary_above_infinity (hN : 4 ≤ N) (hEven : 2 ∣ N)
    (K : Type) [Field K] (hK : (N : K) ≠ 0) (x : modularJLineFiber N K hK)
    (hx : x ∉ Set.range (openToModularJLineFiber N K hK)) :
    (modularJLineFiberJMap N K hK) x ∈ Set.range (projectiveLine.infinitySection K) := by
  have := primeToLevelModularAffineJMap_isFinite N hN hEven
  exact modularJLineFiber_boundary_above_infinity_of_finite N K hK x hx

/-- The boundary of the actual noncuspidal open of any canonical field fibre is finite. -/
theorem modularJLineFiber_finite_boundary (hN : 4 ≤ N) (hEven : 2 ∣ N)
    (K : Type) [Field K] (hK : (N : K) ≠ 0) :
    (Set.range (openToModularJLineFiber N K hK))ᶜ.Finite := by
  let g := modularJLineFiberJMap N K hK
  have : IsFinite g := modularJLineFiberJMap_isFinite N hN K hK
  have h := g.finite_preimage_singleton (projectiveLine.infinity K)
  refine h.subset fun x hx ↦ ?_
  have e := modularJLineFiber_boundary_above_infinity N hN hEven K hK x hx
  rwa [projectiveLine.range_infinitySection, projectiveLine.compl_range_polynomialChartι] at e

/-- The scheme over any perfect field at even level at least four is smooth. All points
in the finite chart come from the smooth fine moduli scheme. -/
theorem modularJLineFiber_smooth_of_perfectField (hN : 4 ≤ N) (hEven : 2 ∣ N)
    (K : Type) [Field K] [PerfectField K] (hK : (N : K) ≠ 0) :
    Smooth (modularJLineFiberStructure N K hK) := by
  let _ := modularJLineCoefficientAlgebra N K hK
  let f := modularJLineFiberStructure N K hK
  let i := openToModularJLineFiber N K hK
  have : IsProper f := modularJLineFiberStructure_isProper N hN K hK
  have : IsOpenImmersion i := openToModularJLineFiber_isOpenImmersion N hN K hK
  have hbase := smoothOfRelativeDimension_one_levelInvertBase N hN
  have : SmoothOfRelativeDimension 1 (structureMap N K) :=
    MorphismProperty.of_isPullback (isPullback_levelInvertBase N K hK) hbase
  have : Smooth (i ≫ f) := by
    rw [openToModularJLineFiber_comp]
    exact SmoothOfRelativeDimension.smooth 1 _
  refine f.smoothLocus_eq_top_iff.mp (top_unique fun x _ ↦ ?_)
  by_cases hx : x ∈ Set.range i
  · obtain ⟨y, rfl⟩ := hx
    change y ∈ i ⁻¹ᵁ f.smoothLocus
    rw [i.preimage_smoothLocus_eq f, (i ≫ f).smoothLocus_eq_top]
    trivial
  · have h := modularJLineFiber_boundary_above_infinity N hN hEven K hK x hx
    let e := canonicalJLineModelOverField_iso_fiber N K hK
    have hxReg := canonicalJLine_regular_stalk_of_infinity_tame N K hN hEven (e.inv x) h
    have := (isRegularLocalRing_stalk_iff_of_isOpenImmersion e.inv x).mp hxReg
    exact f.mem_smoothLocus_of_isRegularLocalRing_stalk

#print axioms canonicalJLineModelOverField_iso_fiber
#print axioms modularJLineFiber_boundary_above_infinity
#print axioms modularJLineFiber_finite_boundary
#print axioms modularJLineFiber_smooth_of_perfectField

end
end NajmanSupersingular.YOneModel
