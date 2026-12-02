import Theorem13bLocalSmoothDisk
import TauCeti.RingTheory.Smooth.KrullDimension
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-! # The completed rational stalk of a smooth affine curve over a DVR -/

open Algebra IsLocalRing PowerSeries
open scoped PowerSeries TensorProduct
namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {R A : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing A] [Algebra R A] [Algebra.IsStandardSmoothOfRelativeDimension 1 R A]

private def equiv_fiber_local_principal (P : Ideal A) [P.IsPrime]
    (Q : Ideal ((maximalIdeal R).Fiber A)) [Q.IsPrime]
    (hQ : Q.comap (Algebra.TensorProduct.includeRight :
      A →ₐ[R] (maximalIdeal R).Fiber A).toRingHom = P)
    {r : R} (hr : Irreducible r) :
    Localization.AtPrime Q ≃+* (Localization.AtPrime P ⧸
      Ideal.span {algebraMap R (Localization.AtPrime P) r}) := by
  subst P
  let B := Localization.AtPrime (Q.comap (Algebra.TensorProduct.includeRight :
    A →ₐ[R] (maximalIdeal R).Fiber A).toRingHom)
  let e := (Ideal.Fiber.algEquivAux₂ (p := maximalIdeal R) Q).toRingEquiv
  have h : ((maximalIdeal R).map (algebraMap R A)).map (algebraMap A B) =
      Ideal.span {algebraMap R B r} := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R A B]
    calc
      (maximalIdeal R).map (algebraMap R B) =
          (Ideal.span {r}).map (algebraMap R B) :=
        congrArg (Ideal.map (algebraMap R B)) hr.maximalIdeal_eq
      _ = _ := by rw [Ideal.map_span, Set.image_singleton]
  exact e.trans (Ideal.quotEquivOfEq h)

/-- At a maximal ideal of a standard smooth curve over the closed point of a DVR,
the quotient of its affine local ring by the uniformizer is itself a DVR. -/
theorem affine_local_special_dvr (P : Ideal A) [P.IsMaximal]
    (hP : P.comap (algebraMap R A) = maximalIdeal R)
    {r : R} (hr : Irreducible r) :
    let B := Localization.AtPrime P
    ∃ (_ : IsDomain (B ⧸ Ideal.span {algebraMap R B r})),
      IsDiscreteValuationRing (B ⧸ Ideal.span {algebraMap R B r}) := by
  let B := Localization.AtPrime P
  let p := IsLocalRing.closedPoint R
  have : p.asIdeal.IsMaximal := maximalIdeal.isMaximal R
  let F := p.asIdeal.Fiber A
  let e := PrimeSpectrum.preimageEquivFiber R A p
  let y : PrimeSpectrum.comap (algebraMap R A) ⁻¹' ({p} : Set (PrimeSpectrum R)) :=
    ⟨⟨P, inferInstance⟩, Set.mem_singleton_iff.mpr (PrimeSpectrum.ext hP)⟩
  let Q := (e y).asIdeal
  have hQ : Q.comap (Algebra.TensorProduct.includeRight : A →ₐ[R] F).toRingHom = P :=
    congrArg (fun x ↦ x.val.asIdeal) (e.left_inv y)
  let i := (Algebra.TensorProduct.includeRight : A →ₐ[R] F).toRingHom
  have hi : Function.Surjective i :=
    Algebra.TensorProduct.includeRight_surjective A p.asIdeal.algebraMap_residueField_surjective
  have : Q.IsMaximal := by
    have hh : RingHom.ker i ≤ P := by rw [← hQ]; exact Ideal.comap_mono bot_le
    have h := Ideal.IsMaximal.map_of_surjective_of_ker_le hi hh
    rwa [← hQ, Ideal.map_comap_of_surjective i hi] at h
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 p.asIdeal.ResidueField F :=
    inferInstanceAs (Algebra.IsStandardSmoothOfRelativeDimension 1 p.asIdeal.ResidueField
      (p.asIdeal.ResidueField ⊗[R] A))
  have : Algebra.IsStandardSmooth p.asIdeal.ResidueField F :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  have : Algebra.Smooth p.asIdeal.ResidueField F := inferInstance
  have : IsRegularRing F := TauCeti.IsRegularRing.of_smooth (R := p.asIdeal.ResidueField)
  let D := Localization.AtPrime Q
  have : IsRegularLocalRing D := inferInstanceAs (IsRegularLocalRing (Localization.AtPrime Q))
  have hdim : ringKrullDim D = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q D,
      TauCeti.height_eq_of_isStandardSmoothOfRelativeDimension p.asIdeal.ResidueField 1 Q] <;> rfl
  have : IsDomain D := by
    exact TauCeti.IsRegularLocalRing.isDomain (R := D)
  have : IsDiscreteValuationRing D :=
    TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr hdim
  let V := B ⧸ Ideal.span {algebraMap R B r}
  let v : D ≃+* V := equiv_fiber_local_principal P Q hQ hr
  have : IsDomain V := v.symm.toMulEquiv.isDomain D
  have hDVR : IsDiscreteValuationRing V :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (A := D) (B := V) v
  exact ⟨‹IsDomain V›, hDVR⟩


/-- The arithmetic local ring of a special point of a standard smooth curve has
a relative parameter which, with the uniformizer, generates its maximal ideal. -/
theorem exists_parameter_of_affine_standardSmooth (P : Ideal A) [P.IsMaximal]
    (hP : P.comap (algebraMap R A) = maximalIdeal R)
    {r : R} (hr : Irreducible r) :
    let B := Localization.AtPrime P
    ∃ t : B, maximalIdeal B = Ideal.span {algebraMap R B r, t} ∧ 2 ≤ ringKrullDim B := by
  let B := Localization.AtPrime P
  have : Algebra.IsStandardSmooth R A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  have : Algebra.Smooth R A := inferInstance
  have : IsRegularRing R := inferInstance
  have : IsRegularRing A := TauCeti.IsRegularRing.of_smooth (R := R)
  have : IsRegularLocalRing B := inferInstanceAs (IsRegularLocalRing (Localization.AtPrime P))
  have : IsDomain B := TauCeti.IsRegularLocalRing.isDomain
  have : Module.Flat R B := Module.Flat.trans R A B
  have hreg : IsSMulRegular B r :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr.ne_zero)
  have hrB : algebraMap R B r ≠ 0 := by
    intro h
    exact one_ne_zero (hreg (show r • (1 : B) = r • 0 by simp [Algebra.smul_def, h]))
  obtain ⟨hDom, hDVR⟩ := affine_local_special_dvr P hP hr
  have : IsDomain (B ⧸ Ideal.span {algebraMap R B r}) := hDom
  have : IsDiscreteValuationRing (B ⧸ Ideal.span {algebraMap R B r}) := hDVR
  obtain ⟨t, ht, hd⟩ := exists_parameter_and_dim_of_closed_dvr (algebraMap R B r) hrB
  exact ⟨t, ht, hd⟩

/-- The completed affine stalk of a rational point of the closed fibre of a
standard smooth curve over a DVR is the one-variable disk over the completed base. -/
theorem exists_equiv_completion_of_affine_standardSmooth (P : Ideal A) [P.IsMaximal]
    (hP : P.comap (algebraMap R A) = maximalIdeal R)
    (hs : Function.Surjective
      ((residue (Localization.AtPrime P)).comp (algebraMap R (Localization.AtPrime P)))) :
    let B := Localization.AtPrime P
    ∃ e : (AdicCompletion (maximalIdeal R) R)⟦X⟧ ≃+* AdicCompletion (maximalIdeal B) B,
      ∀ a : R, e (C (AdicCompletion.of (maximalIdeal R) R a)) =
        AdicCompletion.of (maximalIdeal B) B (algebraMap R B a) := by
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨t, ht, hd⟩ := exists_parameter_of_affine_standardSmooth P hP hr
  have : Algebra.IsStandardSmooth R A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  have : Algebra.Smooth R A := inferInstance
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  obtain ⟨e, he, _⟩ := exists_equiv_completion_of_rational_parameter hs hr t ht hd
  exact ⟨e, he⟩

#print axioms affine_local_special_dvr
#print axioms exists_equiv_completion_of_affine_standardSmooth

end
end Theorem13
