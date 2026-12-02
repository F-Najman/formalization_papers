import Theorem13bLocalRationalLift
import Theorem13bLocalSchemeSmooth
import TauCeti.AlgebraicGeometry.Pullback.SpecMap

/-! # A coefficient-compatible completed disk above a closed smooth point -/

open AlgebraicGeometry CategoryTheory Limits
open IsLocalRing PowerSeries
open scoped TensorProduct PowerSeries
namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

universe u

variable {R A S : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [CommRing S] [Algebra R S]

/-- After an affine base extension a smooth relative curve is still smooth
of relative dimension one. -/
theorem affine_tensor_smoothOfRelativeDimension
    [SmoothOfRelativeDimension 1 (Spec.algebraMap R A)] :
    SmoothOfRelativeDimension 1 (Spec.algebraMap S (S ⊗[R] A)) := by
  let i := (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom
  have h : IsPullback (Spec.algebraMap S (S ⊗[R] A)) (Spec.map (CommRingCat.ofHom i))
      (Spec.algebraMap R S) (Spec.algebraMap R A) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R S A)
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) h.flip inferInstance

variable [IsDomain R] [IsDiscreteValuationRing R] [PerfectField (ResidueField R)]
  [Algebra.FiniteType R A] [SmoothOfRelativeDimension 1 (Spec.algebraMap R A)]

/-- A closed point of a smooth affine relative curve has a lift after finite
étale extension of the DVR whose completed local ring is a coefficient-
compatible one-variable disk over the completed extension DVR. -/
theorem exists_complete_disk_after_etale (P : Ideal A) [P.IsMaximal]
    (hP : P.comap (algebraMap R A) = maximalIdeal R) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R')
      (_ : Algebra R R') (_ : IsLocalHom (algebraMap R R')),
      Module.Finite R R' ∧ Algebra.Etale R R' ∧
        ∃ (P' : Ideal (R' ⊗[R] A)) (_ : P'.IsMaximal),
          P'.comap (Algebra.TensorProduct.includeRight : A →ₐ[R] R' ⊗[R] A).toRingHom = P ∧
          P'.comap (algebraMap R' (R' ⊗[R] A)) = maximalIdeal R' ∧
          let B := Localization.AtPrime P'
          ∃ e : (AdicCompletion (maximalIdeal R') R')⟦X⟧ ≃+* AdicCompletion (maximalIdeal B) B,
            ∀ a : R', e (C (AdicCompletion.of (maximalIdeal R') R' a)) =
              AdicCompletion.of (maximalIdeal B) B (algebraMap R' B a) := by
  obtain ⟨R', hring, hdom, hdvr, halg, hlocal, hf, he, P', hmax, h1, h2, h3⟩ :=
    exists_etale_rational_special_point (R := R) P hP
  have : SmoothOfRelativeDimension 1 (Spec.algebraMap R' (R' ⊗[R] A)) :=
    affine_tensor_smoothOfRelativeDimension (R := R) (A := A) (S := R')
  have h := exists_equiv_completion_of_smooth_spec_maximal (R := R')
    (A := R' ⊗[R] A) P' h2 h3
  exact ⟨R', hring, hdom, hdvr, halg, hlocal, hf, he, P', hmax, h1, h2, h⟩

#print axioms exists_complete_disk_after_etale
end
end Theorem13
