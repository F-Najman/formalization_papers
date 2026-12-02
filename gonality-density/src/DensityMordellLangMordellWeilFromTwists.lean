import DensityMordellLangProjectiveMordellWeil
import DensityMordellLangProjectiveFormulaFromSections
import DensityMordellLangProjectiveSegrePoint
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-! # Mordell–Weil from projective line-bundle comparison -/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k] [NumberField k] {σ : Type u} [Fintype σ] [Nontrivial σ]

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "UnitK" => 𝟙_ (Over (Spec (CommRingCat.of k)))
local notation "PGrad" => MvPolynomial.homogeneousSubmodule σ k
local notation "SGrad" => MvPolynomial.homogeneousSubmodule (σ × σ) k

omit [NumberField k] [Fintype σ] [Nontrivial σ] in
private theorem segreCoordinates_ne_zero {a b : σ → k} (ha : a ≠ 0) (hb : b ≠ 0) :
    segreCoordinates a b ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
  exact Function.ne_iff.mpr ⟨(i, j), mul_ne_zero hi hj⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Construct the Northcott quadratic height from the projective addition and subtraction
correspondence and compare it uniformly to the chosen projective coordinate height. -/
theorem exists_quadraticHeight_of_projectiveTwistComparison
    (A : AbelianVariety k) (i : A.toOver.left ⟶ Proj PGrad) [Mono i]
    (v : Additive (UnitK ⟶ A.toOver) → σ → k) (hv : ∀ x, v x ≠ 0)
    (hCoordinates : ∀ x, polynomialProjectivePoint (v x) (hv x) =
      (Additive.toMul x).left ≫ i)
    (I : (Proj SGrad).IdealSheafData) (g : I.subscheme ⟶ Proj SGrad)
    (hGraph : ∀ x y, ∃ q : Spec (.of k) ⟶ I.subscheme,
      q ≫ I.subschemeι = polynomialProjectivePoint (segreCoordinates (v x) (v y))
        (segreCoordinates_ne_zero (hv x) (hv y)) ∧
      q ≫ g = polynomialProjectivePoint (segreCoordinates (v (x + y)) (v (x - y)))
        (segreCoordinates_ne_zero (hv (x + y)) (hv (x - y))))
    (hTwists : ∀ m : ℕ, 0 < m →
      Nonempty ((Scheme.Modules.pullback I.subschemeι).obj (Proj.twistingSheaf SGrad ((2 * m : ℕ) : ℤ)) ≅
        (Scheme.Modules.pullback g).obj (Proj.twistingSheaf SGrad (m : ℤ)))) :
    ∃ (Q : QuadraticMap ℤ (Additive (UnitK ⟶ A.toOver)) ℝ) (D : ℝ),
      Northcott Q ∧ (∀ x, 0 ≤ Q x) ∧
        ∀ x, |Q x - Height.logHeight (v x)| ≤ D := by
  obtain ⟨m₀, hL⟩ := exists_surjective_homogeneousPullback_polynomial k (σ × σ) I
  let m := max 1 m₀.toNat
  have hm : 0 < m := by dsimp [m]; omega
  have hLarge : m₀ ≤ ((2 * m : ℕ) : ℤ) := by dsimp [m]; omega
  obtain ⟨e⟩ := hTwists m hm
  obtain ⟨p, hNoBasepoint, hp⟩ :=
    exists_projectivePowerForms_of_pulledBackTwistIso I g (Nat.mul_pos (by decide) hm)
      hm (hL (2 * m) hLarge) e
  let J := ProjectiveSpectrum.vanishingIdeal (Set.range I.subschemeι)
  have hInjective : Function.Injective (fun x ↦ Projectivization.mk k (v x) (hv x)) := by
    intro x y hxy
    have h := polynomialProjectivePoint_eq_of_projectivization_eq (hv x) (hv y) hxy
    rw [hCoordinates x, hCoordinates y] at h
    apply Additive.toMul.injective
    ext
    exact (cancel_mono i).mp h
  refine exists_quadraticHeight_of_projectivePowerPairFormula m hm v hv hInjective
    J.toIdeal J.isHomogeneous (fun j ↦ (p j).val)
    (fun j ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mp (p j).property)
    (hNoBasepoint (AlgebraicClosure k)) ?_ ?_
  · intro x y
    obtain ⟨q, hA, _⟩ := hGraph x y
    let a := segreCoordinates (v x) (v y)
    have ha : a ≠ 0 := segreCoordinates_ne_zero (hv x) (hv y)
    apply (mem_polynomial_vanishingIdeal_iff
      I.subschemeι.isClosedEmbedding.isClosed_range a ha).mpr
    rw [polynomialProjectivePointOver_self, ← hA]
    exact ⟨q (IsLocalRing.closedPoint k), rfl⟩
  · intro x y
    obtain ⟨q, hA, hB⟩ := hGraph x y
    let a := segreCoordinates (v x) (v y)
    let b := segreCoordinates (v (x + y)) (v (x - y))
    have ha : a ≠ 0 := segreCoordinates_ne_zero (hv x) (hv y)
    have hb : b ≠ 0 := segreCoordinates_ne_zero (hv (x + y)) (hv (x - y))
    exact hp k q a ha b hb
      (hA.trans (polynomialProjectivePointOver_self a ha).symm)
      (hB.trans (polynomialProjectivePointOver_self b hb).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The projective twist comparison gives Mordell–Weil via the canonical quadratic height. -/
theorem moduleFinite_rationalPointGroup_of_projectiveTwistComparison
    (A : AbelianVariety k) (i : A.toOver.left ⟶ Proj PGrad) [Mono i]
    (v : Additive (UnitK ⟶ A.toOver) → σ → k) (hv : ∀ x, v x ≠ 0)
    (hCoordinates : ∀ x, polynomialProjectivePoint (v x) (hv x) =
      (Additive.toMul x).left ≫ i)
    (I : (Proj SGrad).IdealSheafData) (g : I.subscheme ⟶ Proj SGrad)
    (hGraph : ∀ x y, ∃ q : Spec (.of k) ⟶ I.subscheme,
      q ≫ I.subschemeι = polynomialProjectivePoint (segreCoordinates (v x) (v y))
        (segreCoordinates_ne_zero (hv x) (hv y)) ∧
      q ≫ g = polynomialProjectivePoint (segreCoordinates (v (x + y)) (v (x - y)))
        (segreCoordinates_ne_zero (hv (x + y)) (hv (x - y))))
    (hTwists : ∀ m : ℕ, 0 < m →
      Nonempty ((Scheme.Modules.pullback I.subschemeι).obj (Proj.twistingSheaf SGrad ((2 * m : ℕ) : ℤ)) ≅
        (Scheme.Modules.pullback g).obj (Proj.twistingSheaf SGrad (m : ℤ)))) :
    Module.Finite ℤ (Additive (UnitK ⟶ A.toOver)) := by
  obtain ⟨Q, _, hNorthcott, hNonnegative, _⟩ :=
    exists_quadraticHeight_of_projectiveTwistComparison A i v hv hCoordinates I g hGraph hTwists
  exact moduleFinite_rationalPointGroup_of_quadraticNorthcott A Q hNonnegative

section ProjectiveTwistingClass

variable (F : Type u) [Field F] (J : Type u)

local notation "H" => MvPolynomial.homogeneousSubmodule J F

private theorem polynomialCoordinateDegreeOne (j : J) : (MvPolynomial.X j : MvPolynomial J F) ∈ H 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X F j)

private theorem polynomialCoordinateCover :
    ⨆ j, Proj.basicOpen H (MvPolynomial.X j) = ⊤ :=
  Proj.iSup_basicOpen_eq_top H (MvPolynomial.X : J → MvPolynomial J F)
    (MvPolynomial.irrelevant_eq_span_X J F).le

/-- The twisting sheaf on polynomial projective space, regarded as an invertible sheaf. -/
def polynomialProjectiveTwist (d : ℤ) : InvertibleSheaf (Proj H) :=
  ⟨Proj.twistingSheaf H d, Proj.isInvertible_twistingSheaf_of_iSup_eq_top
    MvPolynomial.X (polynomialCoordinateDegreeOne F J) (polynomialCoordinateCover F J) d⟩

set_option backward.isDefEq.respectTransparency false in
/-- The degree-m twisting class is the m-th power of the degree-one twisting class. -/
theorem polynomialProjectiveTwist_mk_natCast (m : ℕ) :
    LineBundleClass.mk (polynomialProjectiveTwist F J (m : ℤ)) =
      LineBundleClass.mk (polynomialProjectiveTwist F J 1) ^ m := by
  rw [← LineBundleClass.mk_tensorPow, LineBundleClass.mk_eq_mk_iff, InvertibleSheaf.tensorPow_obj]
  exact ⟨(Proj.tensorPowTwistingSheafIso MvPolynomial.X (polynomialCoordinateDegreeOne F J)
    (polynomialCoordinateCover F J) m).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- A quadratic relation of the degree-one projective classes gives the line-bundle
isomorphism needed for the homogeneous addition and subtraction formula in every degree. -/
theorem nonempty_projectiveTwistIso_of_degreeOneClass_relation
    {Y : Scheme.{u}} (f g : Y ⟶ Proj H)
    (h : LineBundleClass.pullback g (LineBundleClass.mk (polynomialProjectiveTwist F J 1)) =
      (LineBundleClass.pullback f (LineBundleClass.mk (polynomialProjectiveTwist F J 1))) ^ 2)
    (m : ℕ) :
    Nonempty ((Scheme.Modules.pullback f).obj (Proj.twistingSheaf H ((2 * m : ℕ) : ℤ)) ≅
      (Scheme.Modules.pullback g).obj (Proj.twistingSheaf H (m : ℤ))) := by
  let D := polynomialProjectiveTwist F J ((2 * m : ℕ) : ℤ)
  let E := polynomialProjectiveTwist F J (m : ℤ)
  have he : LineBundleClass.pullback f (LineBundleClass.mk D) =
      LineBundleClass.pullback g (LineBundleClass.mk E) := by
    dsimp only [D, E]
    rw [polynomialProjectiveTwist_mk_natCast, polynomialProjectiveTwist_mk_natCast,
      LineBundleClass.pullback_pow, LineBundleClass.pullback_pow, h, pow_mul]
  rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff] at he
  exact he

end ProjectiveTwistingClass

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The degree-one quadratic class relation on a closed projective model yields a
Northcott quadratic height with a uniform projective height comparison. -/
theorem exists_quadraticHeight_of_projectiveClassRelation
    (A : AbelianVariety k) (i : A.toOver.left ⟶ Proj PGrad) [Mono i]
    (v : Additive (UnitK ⟶ A.toOver) → σ → k) (hv : ∀ x, v x ≠ 0)
    (hCoordinates : ∀ x, polynomialProjectivePoint (v x) (hv x) =
      (Additive.toMul x).left ≫ i)
    {Y : Scheme.{u}} (f g : Y ⟶ Proj SGrad) [IsClosedImmersion f]
    (hGraph : ∀ x y, ∃ q : Spec (.of k) ⟶ Y,
      q ≫ f = polynomialProjectivePoint (segreCoordinates (v x) (v y))
        (segreCoordinates_ne_zero (hv x) (hv y)) ∧
      q ≫ g = polynomialProjectivePoint (segreCoordinates (v (x + y)) (v (x - y)))
        (segreCoordinates_ne_zero (hv (x + y)) (hv (x - y))))
    (hClass : LineBundleClass.pullback g (LineBundleClass.mk (polynomialProjectiveTwist k (σ × σ) 1)) =
      (LineBundleClass.pullback f (LineBundleClass.mk (polynomialProjectiveTwist k (σ × σ) 1))) ^ 2) :
    ∃ (Q : QuadraticMap ℤ (Additive (UnitK ⟶ A.toOver)) ℝ) (D : ℝ),
      Northcott Q ∧ (∀ x, 0 ≤ Q x) ∧
        ∀ x, |Q x - Height.logHeight (v x)| ≤ D := by
  let I := f.ker
  let u : Y ⟶ I.subscheme := f.toImage
  have hu : IsIso u := inferInstanceAs (IsIso f.toImage)
  have hF : u ≫ I.subschemeι = f := f.toImage_imageι
  let g' : I.subscheme ⟶ Proj SGrad := inv u ≫ g
  have hG : u ≫ g' = g := IsIso.hom_inv_id_assoc u g
  let ℒ := LineBundleClass.mk (polynomialProjectiveTwist k (σ × σ) 1)
  have hClass' : LineBundleClass.pullback g' ℒ =
      (LineBundleClass.pullback I.subschemeι ℒ) ^ 2 := by
    have hF' : inv u ≫ f = I.subschemeι := by rw [← hF, IsIso.inv_hom_id_assoc]
    change LineBundleClass.pullback (inv u ≫ g) ℒ =
      (LineBundleClass.pullback I.subschemeι ℒ) ^ 2
    rw [← LineBundleClass.pullback_comp, hClass, LineBundleClass.pullback_pow,
      LineBundleClass.pullback_comp, hF']
  refine exists_quadraticHeight_of_projectiveTwistComparison A i v hv hCoordinates I g'
    (fun x y ↦ ?_) (fun m _ ↦ nonempty_projectiveTwistIso_of_degreeOneClass_relation
      k (σ × σ) I.subschemeι g' hClass' m)
  obtain ⟨q, hqF, hqG⟩ := hGraph x y
  exact ⟨q ≫ u, (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) hF).trans hqF),
    (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) hG).trans hqG)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The degree-one class comparison gives Mordell–Weil via the canonical quadratic height. -/
theorem moduleFinite_rationalPointGroup_of_projectiveClassRelation
    (A : AbelianVariety k) (i : A.toOver.left ⟶ Proj PGrad) [Mono i]
    (v : Additive (UnitK ⟶ A.toOver) → σ → k) (hv : ∀ x, v x ≠ 0)
    (hCoordinates : ∀ x, polynomialProjectivePoint (v x) (hv x) =
      (Additive.toMul x).left ≫ i)
    {Y : Scheme.{u}} (f g : Y ⟶ Proj SGrad) [IsClosedImmersion f]
    (hGraph : ∀ x y, ∃ q : Spec (.of k) ⟶ Y,
      q ≫ f = polynomialProjectivePoint (segreCoordinates (v x) (v y))
        (segreCoordinates_ne_zero (hv x) (hv y)) ∧
      q ≫ g = polynomialProjectivePoint (segreCoordinates (v (x + y)) (v (x - y)))
        (segreCoordinates_ne_zero (hv (x + y)) (hv (x - y))))
    (hClass : LineBundleClass.pullback g (LineBundleClass.mk (polynomialProjectiveTwist k (σ × σ) 1)) =
      (LineBundleClass.pullback f (LineBundleClass.mk (polynomialProjectiveTwist k (σ × σ) 1))) ^ 2) :
    Module.Finite ℤ (Additive (UnitK ⟶ A.toOver)) := by
  obtain ⟨Q, _, hNorthcott, hNonnegative, _⟩ :=
    exists_quadraticHeight_of_projectiveClassRelation A i v hv hCoordinates f g hGraph hClass
  exact moduleFinite_rationalPointGroup_of_quadraticNorthcott A Q hNonnegative

/-- The Segre image of an ordered pair of rational points on the chosen projective model. -/
def rationalProjectiveSegrePair (A : AbelianVariety k) (i : A.toOver.left ⟶ Proj PGrad)
    (hi : i ≫ Proj.toSpecCoeff PGrad = A.toOver.hom)
    (x y : Additive (UnitK ⟶ A.toOver)) : Spec (.of k) ⟶ Proj SGrad :=
  pullback.lift ((Additive.toMul x).left ≫ i) ((Additive.toMul y).left ≫ i) (by
    rw [Category.assoc, Category.assoc, hi, Over.w, Over.w]) ≫ Proj.segre k

set_option backward.isDefEq.respectTransparency false in
omit [NumberField k] [Fintype σ] [Nontrivial σ] in
/-- The actual rational Segre pair has the products of the chosen projective coordinates. -/
private theorem rationalProjectiveSegrePair_eq
    (A : AbelianVariety k) (i : A.toOver.left ⟶ Proj PGrad)
    (hi : i ≫ Proj.toSpecCoeff PGrad = A.toOver.hom)
    (x y : Additive (UnitK ⟶ A.toOver))
    (v w : σ → k) (hv : v ≠ 0) (hw : w ≠ 0)
    (hx : polynomialProjectivePoint v hv = (Additive.toMul x).left ≫ i)
    (hy : polynomialProjectivePoint w hw = (Additive.toMul y).left ≫ i) :
    rationalProjectiveSegrePair A i hi x y =
      polynomialProjectivePoint (segreCoordinates v w) (segreCoordinates_ne_zero hv hw) := by
  unfold rationalProjectiveSegrePair
  have h := polynomialProjectivePoint_segre v w hv hw (segreCoordinates_ne_zero hv hw)
  refine (congrArg (· ≫ Proj.segre k) ?_).trans h
  apply pullback.hom_ext
  · simpa only [pullback.lift_fst] using hx.symm
  · simpa only [pullback.lift_snd] using hy.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The degree-one projective class criterion chooses actual projective coordinates
and constructs a Northcott quadratic height uniformly close to their height. -/
theorem exists_coordinates_quadraticHeight_of_SegreClassRelation
    (A : AbelianVariety k) (i : A.toOver.left ⟶ Proj PGrad) [Mono i]
    (hi : i ≫ Proj.toSpecCoeff PGrad = A.toOver.hom)
    {Y : Scheme.{u}} (f g : Y ⟶ Proj SGrad) [IsClosedImmersion f]
    (hPair : ∀ x y, ∃ q : Spec (.of k) ⟶ Y,
      q ≫ f = rationalProjectiveSegrePair A i hi x y ∧
      q ≫ g = rationalProjectiveSegrePair A i hi (x + y) (x - y))
    (hClass : LineBundleClass.pullback g (LineBundleClass.mk (polynomialProjectiveTwist k (σ × σ) 1)) =
      (LineBundleClass.pullback f (LineBundleClass.mk (polynomialProjectiveTwist k (σ × σ) 1))) ^ 2) :
    ∃ (v : Additive (UnitK ⟶ A.toOver) → σ → k) (hv : ∀ x, v x ≠ 0),
      (∀ x, polynomialProjectivePoint (v x) (hv x) = (Additive.toMul x).left ≫ i) ∧
      ∃ (Q : QuadraticMap ℤ (Additive (UnitK ⟶ A.toOver)) ℝ) (D : ℝ),
        Northcott Q ∧ (∀ x, 0 ≤ Q x) ∧
          ∀ x, |Q x - Height.logHeight (v x)| ≤ D := by
  have h (x : Additive (UnitK ⟶ A.toOver)) :
      ((Additive.toMul x).left ≫ i) ≫ Proj.toSpecCoeff PGrad = 𝟙 _ := by
    rw [Category.assoc, hi, Over.w, Over.tensorUnit_hom]
    rfl
  choose v hv hCoordinates using fun x ↦ exists_polynomialProjectivePoint_of_hom _ (h x)
  refine ⟨v, hv, hCoordinates, ?_⟩
  apply exists_quadraticHeight_of_projectiveClassRelation A i v hv hCoordinates f g _ hClass
  intro x y
  obtain ⟨q, hf, hg⟩ := hPair x y
  exact ⟨q, hf.trans (rationalProjectiveSegrePair_eq A i hi x y _ _ _ _
      (hCoordinates x) (hCoordinates y)),
    hg.trans (rationalProjectiveSegrePair_eq A i hi (x + y) (x - y) _ _ _ _
      (hCoordinates (x + y)) (hCoordinates (x - y)))⟩

set_option backward.isDefEq.respectTransparency false in
/-- The Segre class comparison gives Mordell–Weil via the canonical quadratic height. -/
theorem moduleFinite_rationalPointGroup_of_SegreClassRelation
    (A : AbelianVariety k) (i : A.toOver.left ⟶ Proj PGrad) [Mono i]
    (hi : i ≫ Proj.toSpecCoeff PGrad = A.toOver.hom)
    {Y : Scheme.{u}} (f g : Y ⟶ Proj SGrad) [IsClosedImmersion f]
    (hPair : ∀ x y, ∃ q : Spec (.of k) ⟶ Y,
      q ≫ f = rationalProjectiveSegrePair A i hi x y ∧
      q ≫ g = rationalProjectiveSegrePair A i hi (x + y) (x - y))
    (hClass : LineBundleClass.pullback g (LineBundleClass.mk (polynomialProjectiveTwist k (σ × σ) 1)) =
      (LineBundleClass.pullback f (LineBundleClass.mk (polynomialProjectiveTwist k (σ × σ) 1))) ^ 2) :
    Module.Finite ℤ (Additive (UnitK ⟶ A.toOver)) := by
  obtain ⟨_, _, _, Q, _, hNorthcott, hNonnegative, _⟩ :=
    exists_coordinates_quadraticHeight_of_SegreClassRelation A i hi f g hPair hClass
  exact moduleFinite_rationalPointGroup_of_quadraticNorthcott A Q hNonnegative

#print axioms exists_quadraticHeight_of_projectiveTwistComparison
#print axioms exists_quadraticHeight_of_projectiveClassRelation
#print axioms exists_coordinates_quadraticHeight_of_SegreClassRelation

#print axioms moduleFinite_rationalPointGroup_of_SegreClassRelation

#print axioms moduleFinite_rationalPointGroup_of_projectiveClassRelation

#print axioms nonempty_projectiveTwistIso_of_degreeOneClass_relation

#print axioms moduleFinite_rationalPointGroup_of_projectiveTwistComparison

end
end GonalityDensity
