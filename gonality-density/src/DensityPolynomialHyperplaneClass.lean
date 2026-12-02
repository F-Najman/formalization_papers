import DensityPolynomialTwistingLineBasic
import DensityLinearHyperplaneCharts
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity

/-!
# Polarization of actual linear hyperplane cuts
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry Proj MvPolynomial
open AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

universe u

noncomputable section

open Scheme

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ : Type u} [Field K] [Fintype σ]

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every effective Cartier pullback of a genuine linear hyperplane to a
nonempty scheme has the ambient O(1) class as its polarization. -/
theorem polynomialLinearHyperplaneIdeal_pullback_class {Y : Scheme.{u}} [Nonempty Y]
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) (a : σ → K)
    (h : ((polynomialLinearHyperplaneIdeal a).comap f).IsEffectiveCartier) :
    (LineBundleClass.mk h.toInvertibleSheaf)⁻¹ =
      LineBundleClass.pullback f (LineBundleClass.mk (polynomialTwistingLine K σ)) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule σ K
  let X := Proj 𝒜
  let T := polynomialTwistingLine K σ
  let s : Γ(T.obj, ⊤) := toTwistingSheaf 𝒜 rfl ⊤ (polynomialLinearForm a)
  let φ : T.dual.obj ⟶ 𝟙_ X.Modules := sectionZeroFunctional T s
  have hI : polynomialLinearHyperplaneIdeal a = φ.imageIdealSheaf := rfl
  have hφ : φ ≠ 0 := by
    intro h0
    have hB : φ.imageIdealSheaf = ⊥ := by
      apply Scheme.IdealSheafData.ext
      funext U
      rw [Hom.imageIdealSheaf_ideal, Scheme.IdealSheafData.ideal_bot]
      apply le_antisymm _ bot_le
      intro x hx
      obtain ⟨t, rfl⟩ := (Hom.mem_imageIdeal φ).mp hx
      simp [h0]
    have hd := h.dense_support_compl
    rw [hI, hB, Scheme.IdealSheafData.comap_bot, Scheme.IdealSheafData.support_bot] at hd
    have he : closure (∅ : Set Y) = Set.univ := by simpa using hd.closure_eq
    rw [closure_empty] at he
    exact Set.univ_nonempty.ne_empty he.symm
  have hCov := iSup_basicOpen_eq_top 𝒜 (MvPolynomial.X : σ → MvPolynomial σ K)
    (MvPolynomial.irrelevant_eq_span_X σ K).le
  classical
  obtain ⟨i, -⟩ := Opens.mem_iSup.mp (hCov.ge (Set.mem_univ (f (Classical.choice ‹Nonempty Y›))))
  have hIrrel : HomogeneousIdeal.irrelevant 𝒜 ≠ ⊥ := by
    intro hb
    have hi : MvPolynomial.X i ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
      rw [MvPolynomial.irrelevant_eq_span_X]
      exact Ideal.subset_span ⟨i, rfl⟩
    rw [hb] at hi
    exact (MvPolynomial.X_ne_zero i) (Ideal.mem_bot.mp hi)
  have hInt : IsIntegral X := Proj.isIntegral_of_isDomain 𝒜 hIrrel
  have hmono : Mono φ := T.dual.mono_of_ne_zero_to_unit φ hφ
  let hCartier : (polynomialLinearHyperplaneIdeal a).IsEffectiveCartier :=
    hI ▸ T.dual.isEffectiveCartier_imageIdealSheaf φ
  have hClass : LineBundleClass.mk hCartier.toInvertibleSheaf = (LineBundleClass.mk T)⁻¹ := by
    exact (T.dual.mk_toInvertibleSheaf_imageIdealSheaf φ).trans (LineBundleClass.inv_mk T).symm
  rw [← hCartier.pullback_mk_toInvertibleSheaf h, hClass, ← LineBundleClass.pullback_inv, inv_inv]

end

end GonalityDensity

#print axioms GonalityDensity.polynomialLinearHyperplaneIdeal_pullback_class
