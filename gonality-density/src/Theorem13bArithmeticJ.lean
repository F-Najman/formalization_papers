import Theorem13bArithmeticOpen
import ModularJLineQuasiFinite

/-! # Invariance of the arithmetic j-map under all changes of the full marking -/

open AlgebraicGeometry CategoryTheory Limits Polynomial
open TauCeti TauCeti.AlgebraicGeometry TheoremTwelve.ArithmeticFull SectionFive.GoodPrime
open NajmanSupersingular.YOneModel
open scoped MatrixGroups
namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private abbrev coordinates {X : Scheme} {R : CommRingCat} (f : X ⟶ Spec R) :
    R ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso R).inv ≫ f.appTop

private theorem coordinates_comp {X Y : Scheme} {R : CommRingCat} (a : X ⟶ Y) (f : Y ⟶ Spec R) :
    coordinates (a ≫ f) = coordinates f ≫ a.appTop := by simp [coordinates]

private theorem coordinates_specMap {X : Scheme} {R S : CommRingCat} (a : R ⟶ S) (f : X ⟶ Spec S) :
    coordinates (f ≫ Spec.map a) = a ≫ coordinates f := by
  simp only [coordinates, Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]

private theorem polynomial_ext {X : Scheme} {A : Type} [CommRing A] (f h : X ⟶ Spec (.of A[X]))
    (hc : f ≫ Spec.algebraMap A A[X] = h ≫ Spec.algebraMap A A[X])
    (hx : coordinates f Polynomial.X = coordinates h Polynomial.X) : f = h := by
  have he : coordinates f = coordinates h := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · have h' := congrArg coordinates hc
      change coordinates (f ≫ Spec.map _) = coordinates (h ≫ Spec.map _) at h'
      rw [coordinates_specMap, coordinates_specMap] at h'
      exact fun a ↦ congrArg (fun w : CommRingCat.of A ⟶ Γ(X,⊤) ↦ w a) h'
    · exact hx
  calc
    f = X.toSpecΓ ≫ Spec.map (coordinates f) := by
      rw [coordinates, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
    _ = X.toSpecΓ ≫ Spec.map (coordinates h) := by rw [he]
    _ = h := by
      rw [coordinates, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (hg : ¬ p ∣ N) (hl : 4 ≤ N)
local notation "R" => DVR p
local notation "B" => PrimeToLevelRing N
local notation "S" => Spec (CommRingCat.of (DVR p))
local notation "π₁" => levelProjection N (baseMap p N hg)
local notation "m" => goodPrimeAffineJ N p hg hl

private theorem primeToLevel_coordinate_j :
    coordinates (primeToLevelModularAffineJMap N) Polynomial.X = primeToLevelModularJ N := by
  let _ := (levelStructure N (levelInvertBase N)).sectionsAlgebra ⊤
  unfold primeToLevelModularAffineJMap
  rw [coordinates_specMap]
  simp [coordinates, Scheme.toSpecΓ_appTop]

private theorem arithmeticCoordinateJ : coordinates m Polynomial.X = (goodPrimeFamily N p hg hl).curve.j := by
  let a : CommRingCat.of B[X] ⟶ CommRingCat.of R[X] := CommRingCat.ofHom (Polynomial.mapRingHom (coefficientMap p N hg))
  have H := (isPullback_goodPrimeYOneAffineJ N p hg).w
  change π₁ ≫ primeToLevelModularAffineJMap N = goodPrimeYOneAffineJ N p hg ≫ Spec.map a at H
  have H' := congrArg (fun f ↦ coordinates f Polynomial.X) H
  rw [coordinates_specMap, coordinates_comp] at H'
  change (π₁).appTop (coordinates (primeToLevelModularAffineJMap N) Polynomial.X) =
    coordinates (goodPrimeYOneAffineJ N p hg) (a Polynomial.X) at H'
  rw [primeToLevel_coordinate_j N] at H'
  change (π₁).appTop (primeToLevelModularJ N) = coordinates (goodPrimeYOneAffineJ N p hg) (Polynomial.map _ Polynomial.X) at H'
  rw [Polynomial.map_X, primeToLevelModularJ, levelProjection_j] at H'
  rw [goodPrimeAffineJ, coordinates_comp, CommRingCat.comp_apply, ← H']
  let k := IgusaTameForgetOne.forgetFamilyHom
    (represents N (goodPrimeLevel N p hg) ((by decide : 3 ≤ 4).trans hl))
    (ModuliProblem.gammaOneNaiveRepresentableBy («B» := S) hl) (firstGenerator N (goodPrimeLevel N p hg))
  exact EllipticCurveGeom.appTop_j_of_isPullback k.isPullback k.zero_total

theorem arithmeticJ_invariant (G : Subgroup (GL (Fin 2) (ZMod N))) (g : Gᵐᵒᵖ) :
    ((arithmeticAction N (goodPrimeLevel N p hg) ((by decide : 3 ≤ 4).trans hl) G) g).asIso.hom ≫ m = m := by
  apply polynomial_ext
  · rw [Category.assoc, goodPrimeAffineJ_over]
    exact arithmeticAction_over N _ _ G g
  · rw [coordinates_comp, CommRingCat.comp_apply, arithmeticCoordinateJ]
    exact arithmeticAction_j N _ _ G g

#print axioms arithmeticJ_invariant
end
end Theorem13
