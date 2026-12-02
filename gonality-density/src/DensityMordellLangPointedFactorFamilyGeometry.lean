import DensityMordellLangPointedSelectedFactor
import DensityMordellLangActualProductFrameCharts
import DensityMordellLangCartierDegreeWitness
import DensityMordellLangRationalLiteralFrameHeight

/-! # The common rational tuple and polarization of the pointed factors -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory MonObj MvPolynomial Finset Height
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

variable {k α : Type u} [Field k] [NumberField k] [Fintype α] {N : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "S" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over S)
local notation "G" => homogeneousSubmodule α k

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1300000

/-- The state lift is rational over the same base as the original point. -/
noncomputable def PointedProjectiveFactor.rationalLift
    {idx : Fin (N+1) ≃ α} {Ambient : Over (Spec (CommRingCat.of k))}
    {i : Ambient.left ⟶ Proj (homogeneousSubmodule α k)} {x : U ⟶ Ambient}
    (v : PointedProjectiveFactor idx Ambient i x.left) : U ⟶ v.Y :=
  Over.homMk v.y (by
    rw [← Over.w v.incl,← Category.assoc,v.lift_point]
    exact Over.w x)

@[simp] theorem PointedProjectiveFactor.rationalLift_comp_incl
    {idx : Fin (N+1) ≃ α} {Ambient : Over (Spec (CommRingCat.of k))}
    {i : Ambient.left ⟶ Proj (homogeneousSubmodule α k)} {x : U ⟶ Ambient}
    (v : PointedProjectiveFactor idx Ambient i x.left) :
    v.rationalLift ≫ v.incl = x := by
  apply Over.OverMorphism.ext
  exact v.lift_point

/-- The retained Cartier chain is computed for the same projective
polarization as the actual auxiliary section. -/
theorem PointedProjectiveFactor.eulerDegreeBound
    {J : AbelianVariety k} (D : AbelianProjectiveHeightData J) [Fintype D.index] {N : ℕ}
    (idx : Fin (N+2) ≃ D.index) (Ambient : Over S) (e : Ambient ⟶ J.toOver)
    [IsClosedImmersion e.left] (x : U ⟶ Ambient)
    (v : PointedProjectiveFactor idx Ambient (e.left ≫ D.embedding) x.left)
    (cap : ℕ) (hcap : v.cap ≤ cap) :
    HasFactorEulerDegreeBound v.Y
      (LineBundleClass.pullback (v.incl ≫ e).left (LineBundleClass.pullback D.embedding
        (LineBundleClass.mk (polynomialProjectiveTwist k D.index 1)))) v.dim (cap : ℝ) := by
  let : IsClosedImmersion v.incl.left := v.closed
  let : IsClosedImmersion D.embedding := D.closedEmbedding
  letI := isClosedImmersion_polynomialProjToFinLinear (k := k) idx
  let f := (v.incl.left ≫ e.left ≫ D.embedding) ≫ polynomialProjToFinLinear (k := k) idx
  have hf : IsClosedImmersion f := by dsimp [f]; infer_instance
  have hbase : f ≫ TauCeti.SymmetricAlgebra.projToSpec k (Fin (N+2) → k) = v.Y.hom := by
    dsimp only [f]
    rw [Category.assoc,polynomialProjToFinLinear_over,Category.assoc,Category.assoc,D.overBase,
      Over.w,Over.w]
  have hEq : LineBundleClass.pullback f (LineBundleClass.mk (projectiveTwistingLine k (N+1) 1)) =
      LineBundleClass.pullback (v.incl ≫ e).left (LineBundleClass.pullback D.embedding
        (LineBundleClass.mk (polynomialProjectiveTwist k D.index 1))) := by
    dsimp only [f,Over.comp_left]
    rw [← LineBundleClass.pullback_comp,pullback_twist_polynomialProjToFinLinear,
      LineBundleClass.pullback_comp,Category.assoc]
  have h := hasFactorEulerDegreeBound_of_cartierCutChain v.Y f hbase _ v.degree_budget
  rw [hEq] at h
  obtain ⟨p,j,hj,hjO,hjB⟩ := h
  refine ⟨p,j,hj,hjO,hjB.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  apply (div_le_self (Nat.cast_nonneg _) _).trans (by exact_mod_cast hcap)
  exact_mod_cast Nat.factorial_pos v.dim

/-- Weighted differences of the state lifts are the original weighted
differences of the fixed rational tuple. -/
theorem weightedAbelianDifference_pointedFactor_rationalLift
    {J : AbelianVariety k} {n N : ℕ} (D : AbelianProjectiveHeightData J) [Fintype D.index]
    (idx : Fin (N+2) ≃ D.index) (Ambient : Over S) (e : Ambient ⟶ J.toOver)
    (x : Fin (n+1) → (U ⟶ Ambient))
    (v : ∀ i, PointedProjectiveFactor idx Ambient (e.left ≫ D.embedding) (x i).left)
    (a : Fin (n+1) → ℕ) :
    let Y (i : Fin (n+1)) := (v i).Y
    let j (i : Fin (n+1)) := (v i).incl ≫ e
    let q : U ⟶ ∏ᶜ Y := Pi.lift (fun i => (v i).rationalLift)
    q ≫ weightedAbelianDifference j a =
      Pi.lift x ≫ weightedAbelianDifference (fun _ => e) a := by
  intro Y j q
  apply Limits.Pi.hom_ext
  intro i
  simp only [Category.assoc,comp_weightedAbelianDifference_π]
  have h (l : Fin (n+1)) : q ≫ Pi.π Y l ≫ j l = x l ≫ e := by
    rw [← Category.assoc]
    change (Pi.lift _ ≫ Pi.π Y l) ≫ ((v l).incl ≫ e) = _
    rw [Pi.lift_comp_π,← Category.assoc,(v l).rationalLift_comp_incl]
  simp only [h,Pi.lift_comp_π_assoc]

#print axioms PointedProjectiveFactor.rationalLift_comp_incl
#print axioms PointedProjectiveFactor.eulerDegreeBound
#print axioms weightedAbelianDifference_pointedFactor_rationalLift

end GonalityDensity
