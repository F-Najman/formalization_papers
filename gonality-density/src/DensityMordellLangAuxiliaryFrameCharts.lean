import DensityMordellLangWeightedAuxiliaryFrame

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open scoped BigOperators

namespace GonalityDensity
universe u
noncomputable section

variable {k : Type u} [Field k] {N : ℕ}
local notation "V" => (Fin (N + 1) → k)
local notation "H" => homogeneousSubmodule k V
local notation "P" => Proj H
local notation "lin" => _root_.SymmetricAlgebra.ι k V
local notation "b" => Pi.basisFun k (Fin (N + 1))

/-- The projective basic open used to divide by a coordinate. -/
abbrev standardFormChart (j : Fin (N + 1)) : (P).Opens :=
  Proj.basicOpen H (lin (b j))

private theorem coordinateDegree (j : Fin (N + 1)) : lin (b j) ∈ H 1 :=
  ι_mem_homogeneousSubmodule k V (b j)

/-- The regular homogeneous fraction F / X_j^d on the standard chart. -/
def homogeneousFormChartRatio (j : Fin (N + 1)) {d : ℕ} (F : H d) :
    Γ(P, standardFormChart (k := k) j) :=
  Proj.awayToSection H (lin (b j))
    (HomogeneousLocalization.Away.mk H (coordinateDegree j) d F
      (by simpa only [smul_eq_mul, mul_one] using F.property))

/-- The standard basis for the degree-d twist on the chart D₊(X_j),
pulled back to a source open. -/
def pulledBackFormChartGenerator {Y : Scheme.{u}} (g : Y ⟶ P) {U : Y.Opens}
    (j : Fin (N + 1)) (h : U ≤ g ⁻¹ᵁ standardFormChart (k := k) j) (d : ℕ) :
    Γ(((InvertibleSheaf.pullback g).obj (projectiveTwistingLine k N d)).obj, U) := by
  let W := (projectiveTwistingLine k N d).obj
  change Γ((Scheme.Modules.pullback g).obj W, U)
  exact g.pullbackSectionsLE W (standardFormChart j) U h
    (Proj.twistingSheaf.chartGenerator (d : ℤ) (lin (b j)) (coordinateDegree j)
      (standardFormChart j) le_rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The actual section of a homogeneous form restricts to its homogeneous
fraction times the standard basis on an arbitrary pullback of a coordinate chart. -/
theorem restrict_homogeneousForm_eq_chartRatio [Infinite k] {Y : Scheme.{u}} (g : Y ⟶ P)
    {U : Y.Opens} (j : Fin (N + 1)) (h : U ≤ g ⁻¹ᵁ standardFormChart (k := k) j)
    {d : ℕ} (F : H d) :
    ((InvertibleSheaf.pullback g).obj (projectiveTwistingLine k N d)).obj.presheaf.map U.leTop.op
      (restrictedHomogeneousFormSection g F) =
        g.appLE _ _ h (homogeneousFormChartRatio j F) • pulledBackFormChartGenerator g j h d := by
  let W := (projectiveTwistingLine k N d).obj
  let A := standardFormChart (k := k) j
  let M := (Scheme.Modules.pullback g).obj W
  let s := Proj.toTwistingSheaf H (rfl : (d : ℤ) = d) ⊤ F
  have ht : (⊤ : Y.Opens) ≤ g ⁻¹ᵁ (⊤ : (P).Opens) := by simp
  change M.presheaf.map U.leTop.op (g.pullbackSectionsLE W ⊤ ⊤ ht s) = _
  rw [g.presheaf_map_pullbackSectionsLE W ⊤ ⊤ ht U.leTop,
    ← g.pullbackSectionsLE_map W ⊤ U (U.leTop.le.trans ht) A.leTop h]
  have hr : W.presheaf.map A.leTop.op s = homogeneousFormChartRatio j F •
      Proj.twistingSheaf.chartGenerator (d : ℤ) (lin (b j)) (coordinateDegree j) A le_rfl := by
    change (Proj.twistingSheaf H (d : ℤ)).presheaf.map A.leTop.op
      (Proj.toTwistingSheaf H (rfl : (d : ℤ) = d) ⊤ F) = _
    rw [Proj.res_toTwistingSheaf, Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator]
    rfl
  rw [hr, map_smulₛₗ]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- An external product of actual homogeneous forms restricts to the product
of their homogeneous fractions, in the product of the standard chart bases. -/
theorem restrict_finTensorHomogeneousForms_eq_chartMonomial [Infinite k]
    {Y : Scheme.{u}} (n : ℕ) (g : Fin n → (Y ⟶ P))
    (d : Fin n → ℕ) (F : ∀ i, H (d i)) {U : Y.Opens}
    (j : Fin n → Fin (N + 1)) (hj : ∀ i, U ≤ (g i) ⁻¹ᵁ standardFormChart (k := k) (j i)) :
    let D (i : Fin n) := (InvertibleSheaf.pullback (g i)).obj (projectiveTwistingLine k N (d i))
    (finTensorLine n D).obj.presheaf.map U.leTop.op
      (finTensorSection n D ⊤ (fun i => restrictedHomogeneousFormSection (g i) (F i))) =
        (∏ i, (g i).appLE _ _ (hj i) (homogeneousFormChartRatio (j i) (F i))) •
          finTensorSection n D U (fun i => pulledBackFormChartGenerator (g i) (j i) (hj i) (d i)) := by
  dsimp only
  rw [finTensorSection_restrict, ← finTensorSection_smul]
  congr 1
  funext i
  exact restrict_homogeneousForm_eq_chartRatio (g i) (j i) (hj i) (F i)


set_option backward.isDefEq.respectTransparency false in
/-- Each chosen tensor representative is exactly the local numerator
obtained by multiplying the restricted auxiliary section by the restricted
plus frame in the specified external-line identification. -/
theorem restrict_auxiliaryNumerator_eq_tensor {Y : Scheme.{u}}
    (F M E : InvertibleSheaf Y) (e : F.obj ⊗ M.obj ≅ E.obj)
    (q : Γ(F.obj, ⊤)) (p : Γ(M.obj, ⊤)) (U : Y.Opens) :
    E.obj.presheaf.map U.leTop.op (e.hom.app ⊤ (tmulRight F.obj p q)) =
      e.hom.app U (tmulRight F.obj (M.obj.presheaf.map U.leTop.op p)
        (F.obj.presheaf.map U.leTop.op q)) := by
  have h := e.hom.mapPresheaf.naturality_apply U.leTop.op (tmulRight F.obj p q)
  change e.hom.app U ((F.obj ⊗ M.obj).presheaf.map U.leTop.op (tmulRight F.obj p q)) =
    E.obj.presheaf.map U.leTop.op (e.hom.app ⊤ (tmulRight F.obj p q)) at h
  rw [map_tmulRight] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- In a common trivialization, the actual numerator coordinate is the
product of the auxiliary-section coordinate and the plus-frame coordinate. -/
theorem restrict_auxiliaryNumerator_eq_mul_coordinates {Y : Scheme.{u}}
    (F M E : InvertibleSheaf Y) (e : F.obj ⊗ M.obj ≅ E.obj)
    (q : Γ(F.obj, ⊤)) (p : Γ(M.obj, ⊤)) {U : Y.Opens}
    (bF : Γ(F.obj, U)) (bM : Γ(M.obj, U)) (r s : Γ(Y, U))
    (hq : F.obj.presheaf.map U.leTop.op q = r • bF)
    (hp : M.obj.presheaf.map U.leTop.op p = s • bM) :
    E.obj.presheaf.map U.leTop.op (e.hom.app ⊤ (tmulRight F.obj p q)) =
      (r * s) • e.hom.app U (tmulRight F.obj bM bF) := by
  rw [restrict_auxiliaryNumerator_eq_tensor, hq, hp, tmulRight_smul,
    LinearMap.map_smul, smul_smul, mul_comm s r]
  exact e.hom.app_smul _ _

/-- A common chart unit in polynomial representatives of the frame cancels
from all pairwise compatibility equations. -/
theorem auxiliary_compatibility_common_unit_iff {R : Type*} [CommRing R] {I : Type*}
    (a p : I → R) (u : R) (hu : IsUnit u) :
    (∀ i j, p i * (u * a j) = p j * (u * a i)) ↔
      (∀ i j, p i * a j = p j * a i) := by
  constructor
  · intro h i j
    apply hu.mul_right_inj.mp
    simpa only [mul_left_comm] using h i j
  · intro h i j
    simpa only [mul_left_comm] using congrArg (u * ·) (h i j)

end
end GonalityDensity

#print axioms GonalityDensity.restrict_homogeneousForm_eq_chartRatio
#print axioms GonalityDensity.restrict_finTensorHomogeneousForms_eq_chartMonomial

#print axioms GonalityDensity.restrict_auxiliaryNumerator_eq_tensor
#print axioms GonalityDensity.auxiliary_compatibility_common_unit_iff
#print axioms GonalityDensity.restrict_auxiliaryNumerator_eq_mul_coordinates
