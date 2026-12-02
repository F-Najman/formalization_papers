import DensityYOneLocalization
import TauCeti.AlgebraicGeometry.Compactification.ProjectiveClosure

/-!
# Proper closures of the common prime-to-level fine open

The same proper model over Spec ℤ[1/N] contains the verified rational and
characteristic-three opens in its respective proper fibres. Smoothness of
the proper model along its boundary is a separate good-reduction input.
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]

omit [NeZero N] in
private theorem levelCast_ne_zero (x : levelInvertBase N) :
    (N : (levelInvertBase N).residueField x) ≠ 0 := by
  have := x.isPrime
  have h : IsUnit (N : Localization.Away (N : ℤ)) := by
    simpa only [map_natCast] using
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (N : ℤ)) (N : ℤ))
  let f := (Scheme.Spec.residueFieldIso (.of (Localization.Away (N : ℤ))) x).inv
  exact (show IsUnit (N : (levelInvertBase N).residueField x) by
    simpa only [map_natCast] using
      (h.map (algebraMap (Localization.Away (N : ℤ)) x.asIdeal.ResidueField)).map f.hom).ne_zero

/-- A proper closure of the common fine open over the entire prime-to-level base. -/
def primeToLevelProperClosure (hN : 4 ≤ N) :
    DenseCompactification (levelStructure N (levelInvertBase N)) := by
  have := EllObj.isAffine_yOne_base (levelInvertBase N) N (levelCast_ne_zero N)
  have := smoothOfRelativeDimension_one_levelInvertBase N hN
  have : Smooth (levelStructure N (levelInvertBase N)) :=
    SmoothOfRelativeDimension.smooth 1 _
  exact (nonempty_denseCompactification_of_isAffine (levelStructure N (levelInvertBase N))).some

/-- The proper fibre of the common closure at a field in which the level is
invertible. -/
abbrev primeToLevelProperFiber (hN : 4 ≤ N) (K : Type) [Field K] (h : (N : K) ≠ 0) :=
  pullback (primeToLevelProperClosure N hN).obj.p (toLevelInvertBase N K h)

abbrev primeToLevelProperFiberStructure (hN : 4 ≤ N) (K : Type) [Field K] (h : (N : K) ≠ 0) :
    primeToLevelProperFiber N hN K h ⟶ baseField K :=
  pullback.snd _ _

instance (hN : 4 ≤ N) (K : Type) [Field K] (h : (N : K) ≠ 0) :
    IsProper (primeToLevelProperFiberStructure N hN K h) := inferInstance

private def levelClosureOverMap (hN : 4 ≤ N) :
    Over.mk (levelStructure N (levelInvertBase N)) ⟶
      Over.mk (primeToLevelProperClosure N hN).obj.p :=
  Over.homMk (primeToLevelProperClosure N hN).obj.j
    (primeToLevelProperClosure N hN).obj.obj.ι_π

/-- The actual fine open over the field embeds in the proper fibre of the common closure. -/
def openToPrimeToLevelProperFiber (hN : 4 ≤ N) (K : Type) [Field K] (h : (N : K) ≠ 0) :
    geometricCurve N K ⟶ primeToLevelProperFiber N hN K h :=
  (isPullback_levelInvertBase N K h).isoPullback.hom ≫
    ((Over.pullback (toLevelInvertBase N K h)).map (levelClosureOverMap N hN)).left

instance (hN : 4 ≤ N) (K : Type) [Field K] (h : (N : K) ≠ 0) :
    IsOpenImmersion (openToPrimeToLevelProperFiber N hN K h) := by
  have hj : IsOpenImmersion ((levelClosureOverMap N hN).left) := by
    change IsOpenImmersion (primeToLevelProperClosure N hN).obj.j
    infer_instance
  have hbase : IsOpenImmersion
      ((Over.pullback (toLevelInvertBase N K h)).map (levelClosureOverMap N hN)).left :=
    MorphismProperty.of_isPullback
      (Over.isPullback_pullback_map_left (toLevelInvertBase N K h) (levelClosureOverMap N hN)).flip hj
  unfold openToPrimeToLevelProperFiber
  infer_instance

theorem openToPrimeToLevelProperFiber_comp (hN : 4 ≤ N) (K : Type) [Field K] (h : (N : K) ≠ 0) :
    openToPrimeToLevelProperFiber N hN K h ≫ primeToLevelProperFiberStructure N hN K h =
      structureMap N K := by
  simp [openToPrimeToLevelProperFiber, Category.assoc]

#print axioms primeToLevelProperClosure
#print axioms openToPrimeToLevelProperFiber_comp

end

end NajmanSupersingular.YOneModel
