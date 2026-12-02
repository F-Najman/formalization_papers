import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.IdealSheaf.EulerCharacteristic
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing

/-!
# Cartier differences of Euler characteristics on projective schemes

The dimension drops on each actual Cartier divisor. The ambient
projective space provides one cohomological cutoff that still works
after restricting to any of these divisors.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.SymmetricAlgebra

namespace GonalityDensity

universe u

noncomputable section

/-- A Cartier subscheme has smaller dimension whenever the ambient
scheme is nonempty and finite-dimensional. -/
theorem topologicalKrullDim_cartier_lt {X : Scheme.{u}} [Nonempty X] [NoetherianSpace X]
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier) (hDim : topologicalKrullDim X ≠ ⊤) :
    topologicalKrullDim I.subscheme < topologicalKrullDim X := by
  have h := I.support.isClosed.isOpen_compl.topologicalKrullDim_compl_lt hI.dense_support_compl hDim
  rw [compl_compl] at h
  let e : I.subscheme ≃ₜ I.support :=
    I.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.trans (.setCongr I.range_subschemeι)
  rw [e.isHomeomorph.topologicalKrullDim_eq]
  exact h

section Projective

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {N : ℕ}

local notation "P" => Proj (homogeneousSubmodule k (Fin (N + 1) → k))

set_option backward.isDefEq.respectTransparency false in
/-- Twisting by the ideal of a Cartier cut gives the corresponding
first difference of the Euler characteristic, with a common projective cutoff. -/
theorem lineBundleEulerDifference_of_cartier (e : X ⟶ P) [IsClosedImmersion e]
    [e.IsOver (Spec (.of k))] (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (a : LineBundleClass X) :
    LineBundleClass.eulerCharBelow k a (N + 1) -
      LineBundleClass.eulerCharBelow k (a * LineBundleClass.mk hI.toInvertibleSheaf) (N + 1) =
    LineBundleClass.eulerCharBelow k (LineBundleClass.pullback I.subschemeι a) (N + 1) := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let S := (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft E.obj)
  have hS : S.ShortExact := I.shortExact_tensor_toPushforwardSubscheme E.obj
  have hProj : X.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k e
  let K := L.tensorProduct hI.toInvertibleSheaf
  have e₁ : K.obj ≅ L.obj ⊗ I.sheaf := InvertibleSheaf.tensorProductObjIso _ _ ≪≫
    whiskerLeftIso _ (eqToIso hI.toInvertibleSheaf_obj)
  have hF₁ (q : ℕ) : FiniteDimensional k (Cohomology S.X₁ q) := by
    change FiniteDimensional k (Cohomology (L.obj ⊗ I.sheaf) q)
    exact (finiteDimensional_cohomology_congr k e₁ q).mp inferInstance
  have hF₂ (q : ℕ) : FiniteDimensional k (Cohomology S.X₂ q) :=
    (finiteDimensional_cohomology_congr k (ρ_ E.obj) q).mpr
      (inferInstanceAs (FiniteDimensional k (Cohomology L.obj q)))
  have hV : Subsingleton (Cohomology K.obj (N + 1)) :=
    e.subsingleton_cohomology_of_card_le_of_isAffineHom_to_projSymmetricAlgebra
      (Pi.basisFun k (Fin (N + 1))) (Module.Basis.span_eq _) K.obj _ (by simp)
  have hV₁ : Subsingleton (Cohomology S.X₁ (N + 1)) :=
    (cohomologyBaseLinearEquivOfIso k e₁ _).toEquiv.subsingleton_congr.mp hV
  have h := eulerCharBelow_eq_add k hS (N + 1) (fun q _ _ => hF₁ q)
    (fun q _ => hF₂ q) hV₁
  change eulerCharBelow k X (L.obj ⊗ 𝟙_ X.Modules) (N + 1) =
    eulerCharBelow k X (L.obj ⊗ I.sheaf) (N + 1) +
      eulerCharBelow k X (E.obj ⊗ I.pushforwardSubscheme) (N + 1) at h
  rw [eulerCharBelow_congr k (ρ_ L.obj), ← eulerCharBelow_congr k e₁,
    I.eulerCharBelow_tensor_pushforwardSubscheme k E] at h
  have e₂ : ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E).obj ≅
      ((InvertibleSheaf.pullback I.subschemeι).obj L).obj :=
    eqToIso (InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj I.subschemeι L)
  rw [eulerCharBelow_congr k e₂] at h
  rw [← LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mk]
  simp only [LineBundleClass.eulerCharBelow_mk]
  change _ - eulerCharBelow k X K.obj (N + 1) = _
  omega

end Projective
end
end GonalityDensity

#print axioms GonalityDensity.topologicalKrullDim_cartier_lt
#print axioms GonalityDensity.lineBundleEulerDifference_of_cartier
