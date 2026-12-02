import DensityMordellLangFiniteOpenDimension
import DensityMordellLangDominantSectionGrowth
import DensityMordellLangEulerGrowthPositivity
import DensityMordellLangAmpleProjectivePower
import DensityMordellLangWeightedSectionGeometry
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Positive top Euler coefficient from a finite open in the image

A finite surjection on nonempty opens of the source and image
identifies their dimensions. The ample polarization restricted to
the scheme-theoretic image then supplies the full section growth
required by the Euler coefficient comparison.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace GonalityDensity

noncomputable section

universe u
set_option linter.style.haveILetI false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
local notation "S" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
theorem coeff_pos_of_finite_image_open [Infinite k] [IsIntegral X] {N d : ℕ}
    (E : X ⟶ Proj (homogeneousSubmodule k (Fin (N + 1) → k))) [IsClosedImmersion E] [E.IsOver S]
    [LocallyOfFiniteType (Y ↘ S)] (f : X ⟶ Y) [f.IsOver S] [IsProper f]
    (V : f.image.Opens) (hV : (V : Set f.image).Nonempty)
    [IsFinite (f.toImage ∣_ V)] [Surjective (f.toImage ∣_ V)]
    (hd : 0 < d) (hDim : topologicalKrullDim X = (d : WithBot ℕ∞))
    (L : InvertibleSheaf Y) (hLA : (LineBundleClass.mk L).IsAmple) (hL : L.IsGloballyGenerated)
    (H : InvertibleSheaf X) (hHA : (LineBundleClass.mk H).IsAmple) (hH : H.IsGloballyGenerated)
    (Q : Polynomial ℚ)
    (hQ : IsPowerEulerPolynomial (k := k) (N := N) (LineBundleClass.pullback f (LineBundleClass.mk L)) Q) :
    0 < Q.coeff d := by
  have hProj : X.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k E
  letI : f.image.Over S := ⟨f.imageι ≫ (Y ↘ S)⟩
  have hType : LocallyOfFiniteType (f.image ↘ S) :=
    inferInstanceAs (LocallyOfFiniteType (f.imageι ≫ (Y ↘ S)))
  have hBase : f.toImage.IsOver S := by
    constructor
    change f.toImage ≫ f.imageι ≫ (Y ↘ S) = X ↘ S
    rw [← Category.assoc, Scheme.Hom.toImage_imageι]
    exact comp_over f S
  have hToProper : IsProper f.toImage := by
    have : IsProper (f.toImage ≫ f.imageι) := by
      rw [Scheme.Hom.toImage_imageι]
      infer_instance
    exact IsProper.of_comp f.toImage f.imageι
  have hIDim : topologicalKrullDim f.image = (d : WithBot ℕ∞) :=
    (topologicalKrullDim_image_eq_of_finite_open (k := k) f V hV).trans hDim
  let M := (InvertibleSheaf.pullback f.imageι).obj L
  have hMA : (LineBundleClass.mk M).IsAmple := by
    rw [← LineBundleClass.pullback_mk]
    exact hLA.pullback f.imageι
  have hMG : M.IsGloballyGenerated := hL.pullback f.imageι
  obtain ⟨C, hC, n₀, hGrowth⟩ :=
    exists_section_growth_pullback_of_dominant (k := k) f.toImage d hd hIDim M hMA hMG
  let A := LineBundleClass.pullback f (LineBundleClass.mk L)
  have hClass : LineBundleClass.pullback f.toImage (LineBundleClass.mk M) = A := by
    rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, Scheme.Hom.toImage_imageι]
  rw [hClass] at hGrowth
  let F := (InvertibleSheaf.pullback f).obj L
  have hF : F.IsGloballyGenerated := hL.pullback f
  have hAC : LineBundleClass.mk F = A := (LineBundleClass.pullback_mk f L).symm
  obtain ⟨P, hP, hE⟩ := exists_isPairEulerPolynomial E d hDim.le F H hF hH
  rw [hAC] at hE
  have hRay (s : ℕ) (hs : 0 < s) : HasProjectivePower (k := k) (A ^ s * LineBundleClass.mk H) := by
    apply hasProjectivePower_of_isAmple (k := k)
    rw [← hAC, ← LineBundleClass.mk_tensorPow, mul_comm]
    exact hHA.mul_mk_of_isGloballyGenerated (hF.tensorPow s)
  have hLead := le_pure_eulerCoefficient_of_section_growth E H hH rfl hRay P hE d hP C n₀ hGrowth
  have hAxis : ![(1 : ℝ), 0] = (fun i => (![(1 : ℚ), 0] i : ℝ)) := by
    funext i
    fin_cases i <;> simp
  rw [hAxis, coeff_polynomialRay_real,
    powerEulerPolynomial_unique (isPowerEulerPolynomial_axis hE).1 hQ] at hLead
  exact_mod_cast hC.trans_le hLead

end
end GonalityDensity

#print axioms GonalityDensity.coeff_pos_of_finite_image_open
