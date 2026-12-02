import DensityMordellLangProjectiveEulerPolynomial
import DensityMordellLangCartierSections
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Serre
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Hilbert polynomials of actual projective twists

Serre vanishing identifies high powers of the actual projective
twisting line bundle with the section-counting polynomial.
-/

open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

universe u

noncomputable section

variable (k : Type u) [Field k] (N : ℕ)

local notation "V" => (Fin (N + 1) → k)
local notation "H" => homogeneousSubmodule k V
local notation "P" => Proj H

/-- The actual invertible twisting sheaf 𝒪(m) on projective space. -/
def projectiveTwistingLine (m : ℤ) : InvertibleSheaf P :=
  ⟨Proj.twistingSheaf H m, inferInstance⟩

private theorem proj_cover :
    ⨆ c : V, Proj.basicOpen H (_root_.SymmetricAlgebra.ι k V c) = ⊤ :=
  iSup_basicOpen_ι_eq_top k V id (by simp)

theorem projectiveTwistingLine_globallyGenerated (m : ℕ) :
    (projectiveTwistingLine k N m).IsGloballyGenerated :=
  Proj.isGloballyGenerated_twistingSheaf (_root_.SymmetricAlgebra.ι k V)
    (ι_mem_homogeneousSubmodule k V) (proj_cover k N) m

theorem mk_projectiveTwistingLine (m : ℤ) :
    LineBundleClass.mk (projectiveTwistingLine k N m) =
      LineBundleClass.mk (projectiveTwistingLine k N 1) ^ m :=
  Proj.lineBundleClass_twistingSheaf_eq_zpow (_root_.SymmetricAlgebra.ι k V)
    (ι_mem_homogeneousSubmodule k V) (proj_cover k N) m

variable {k N} {X : Scheme.{u}} [X.Over (Spec (.of k))]

set_option backward.isDefEq.respectTransparency false in
/-- For sufficiently high twists by an actual projective embedding,
only degree-zero cohomology contributes to the Euler characteristic. -/
theorem exists_lineBundleSectionFinrank_eq_eulerCharBelow_projective_twist
    (e : X ⟶ P) [IsClosedImmersion e] (L : InvertibleSheaf X) :
    let C := LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))
    ∃ m₀ : ℤ, ∀ m ≥ m₀,
      (lineBundleSectionFinrank k (LineBundleClass.mk L * C ^ m) : ℤ) =
        LineBundleClass.eulerCharBelow k (LineBundleClass.mk L * C ^ m) (N + 1) := by
  obtain ⟨m₀, hM⟩ := e.exists_subsingleton_cohomology_tensor_pullback_twistingSheaf L.obj
  refine ⟨m₀, fun m hm => ?_⟩
  let T := (InvertibleSheaf.pullback e).obj (projectiveTwistingLine k N m)
  let W := L.tensorProduct T
  have hClass : LineBundleClass.mk W = LineBundleClass.mk L *
      LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1)) ^ m := by
    change LineBundleClass.mk (L.tensorProduct T) = _
    rw [LineBundleClass.mk_tensorProduct]
    change LineBundleClass.mk L * LineBundleClass.mk
      ((InvertibleSheaf.pullback e).obj (projectiveTwistingLine k N m)) = _
    rw [← LineBundleClass.pullback_mk, mk_projectiveTwistingLine, LineBundleClass.pullback_zpow]
  have E : W.obj ≅ L.obj ⊗ (Scheme.Modules.pullback e).obj (Proj.twistingSheaf H m) :=
    InvertibleSheaf.tensorProductObjIso _ _ ≪≫ whiskerLeftIso L.obj
      (eqToIso (InvertibleSheaf.pullback_obj_obj e (projectiveTwistingLine k N m)))
  have hv (j : ℕ) (hj : 0 < j) : Subsingleton (Cohomology W.obj j) :=
    (cohomologyBaseLinearEquivOfIso k E j).toEquiv.subsingleton_congr.mpr (hM m hm j hj)
  change (lineBundleSectionFinrank k (LineBundleClass.mk L * _ ^ m) : ℤ) = _
  rw [← hClass, lineBundleSectionFinrank_mk, LineBundleClass.eulerCharBelow_mk, eulerCharBelow_def,
    Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    have := hv j (Nat.pos_of_ne_zero hj)
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  · simp

private theorem natDegree_uniqueAlgEquiv_le_totalDegree (Q : MvPolynomial (Fin 1) ℚ) :
    (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1) Q).natDegree ≤ Q.totalDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [MvPolynomial.coeff_uniqueAlgEquiv]
  by_contra h
  have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
  rw [Finsupp.sum_single_index (by simp)] at this
  omega

set_option backward.isDefEq.respectTransparency false in
/-- A polynomial computes the Euler characteristics of all integer
powers of the actual projective twisting line. -/
theorem exists_projectiveTwist_eulerPolynomial [Infinite k]
    (e : X ⟶ P) [IsClosedImmersion e] [e.IsOver (Spec (.of k))]
    (d : ℕ) (hd : topologicalKrullDim X ≤ (d : WithBot ℕ∞)) :
    let C := LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))
    ∃ Q : Polynomial ℚ, Q.natDegree ≤ d ∧ ∀ m : ℤ,
      Q.eval (m : ℚ) = (LineBundleClass.eulerCharBelow k (C ^ m) (N + 1) : ℚ) := by
  classical
  let L := (InvertibleSheaf.pullback e).obj (projectiveTwistingLine k N 1)
  have hL : L.IsGloballyGenerated := (projectiveTwistingLine_globallyGenerated k N 1).pullback e
  obtain ⟨Q, hQ, hEval⟩ := exists_eulerPolynomial_globallyGenerated d e hd
    (fun _ : Fin 1 => L) (fun _ => hL)
  refine ⟨MvPolynomial.uniqueAlgEquiv ℚ (Fin 1) Q,
    (natDegree_uniqueAlgEquiv_le_totalDegree Q).trans hQ, fun m => ?_⟩
  rw [← Polynomial.eval₂_id, MvPolynomial.eval₂_const_uniqueAlgEquiv, MvPolynomial.eval₂_id,
    hEval (fun _ => m)]
  unfold eulerTwists
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
  rw [show LineBundleClass.mk L = _ from (LineBundleClass.pullback_mk e _).symm]

/-- The Hilbert function of the actual projective twisting line agrees
in all sufficiently large degrees with a rational polynomial of degree
at most the dimension of the scheme. -/
theorem exists_projectiveTwist_sectionPolynomial [Infinite k]
    (e : X ⟶ P) [IsClosedImmersion e] [e.IsOver (Spec (.of k))]
    (d : ℕ) (hd : topologicalKrullDim X ≤ (d : WithBot ℕ∞)) :
    let C := LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))
    ∃ Q : Polynomial ℚ, Q.natDegree ≤ d ∧ ∃ m₀ : ℤ, ∀ m ≥ m₀,
      Q.eval (m : ℚ) = (lineBundleSectionFinrank k (C ^ m) : ℚ) := by
  obtain ⟨Q, hQ, hEval⟩ := exists_projectiveTwist_eulerPolynomial e d hd
  obtain ⟨m₀, hM⟩ := exists_lineBundleSectionFinrank_eq_eulerCharBelow_projective_twist e
    (InvertibleSheaf.trivial X)
  refine ⟨Q, hQ, m₀, fun m hm => ?_⟩
  have hE := hM m hm
  simp only [LineBundleClass.mk_trivial, one_mul] at hE
  rw [hEval, ← hE, Int.cast_natCast]

end
end GonalityDensity

#print axioms GonalityDensity.exists_lineBundleSectionFinrank_eq_eulerCharBelow_projective_twist
#print axioms GonalityDensity.exists_projectiveTwist_eulerPolynomial
#print axioms GonalityDensity.exists_projectiveTwist_sectionPolynomial
