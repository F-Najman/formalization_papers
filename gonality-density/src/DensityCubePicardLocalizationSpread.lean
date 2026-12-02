import DensityCubeBaseLocalizationBasis
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard

/-! # Spreading the triviality of an actual Picard class -/

open CommRing AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace GonalityDensity

noncomputable section

universe u

variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra B C] (S : Submonoid R)
    [IsLocalization (S.map (algebraMap R B)) C]

/-- A Picard class trivial after localizing at a set of base scalars is trivial
on one principal open defined by a scalar from that set. -/
theorem exists_pic_map_away_eq_one_of_mapAlgebra_eq_one (a : Pic B)
    (ha : Pic.mapAlgebra B C a = 1) :
    ∃ r ∈ S, Pic.mapAlgebra B (Localization.Away (algebraMap R B r)) a = 1 := by
  change Pic.mk C (C ⊗[B] a) = 1 at ha
  obtain ⟨e⟩ := Pic.mk_eq_one_iff.mp ha
  let b := (Module.Basis.singleton Unit C).map e.symm
  let f : a →ₗ[B] C ⊗[B] a := TensorProduct.mk B C a 1
  have hf : IsLocalizedModule (S.map (algebraMap R B)) f :=
    IsLocalization.tensorProduct_isLocalizedModule _ _
  have hFP : Module.FinitePresentation B a := Module.finitePresentation_of_projective B a
  obtain ⟨r, hr, ⟨b'⟩⟩ := exists_basis_localizedModule_away_fromBase S f b
  refine ⟨r, hr, ?_⟩
  have hFree : Module.Free (Localization.Away (algebraMap R B r))
      (LocalizedModule.Away (algebraMap R B r) a) := Module.Free.of_basis b'
  have hFree' : Module.Free (Localization.Away (algebraMap R B r))
      (Localization.Away (algebraMap R B r) ⊗[B] a) := Module.Free.of_equiv
      (LocalizedModule.equivTensorProduct (.powers (algebraMap R B r)) a)
  exact Pic.mk_eq_one _ _

/-- The same spreading theorem for actual line-bundle classes on affine schemes. -/
theorem exists_pullback_spec_away_eq_one_of_localization (a : LineBundleClass (Spec (.of B)))
    (ha : LineBundleClass.pullback (Spec.algebraMap B C) a = 1) :
    ∃ r ∈ S, LineBundleClass.pullback
      (Spec.algebraMap B (Localization.Away (algebraMap R B r))) a = 1 := by
  have hPic := congrArg (LineBundleClass.specEquivPic C) ha
  rw [Spec.algebraMap, LineBundleClass.specEquivPic_pullback, Pic.mapRingHom_algebraMap,
    map_one] at hPic
  obtain ⟨r, hr, hTriv⟩ := exists_pic_map_away_eq_one_of_mapAlgebra_eq_one S _ hPic
  refine ⟨r, hr, (LineBundleClass.specEquivPic _).injective ?_⟩
  rw [Spec.algebraMap, LineBundleClass.specEquivPic_pullback, Pic.mapRingHom_algebraMap, map_one]
  exact hTriv

#print axioms exists_pic_map_away_eq_one_of_mapAlgebra_eq_one
#print axioms exists_pullback_spec_away_eq_one_of_localization

end
end GonalityDensity
