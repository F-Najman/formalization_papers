import TauCeti.RingTheory.DiscreteValuationRing.Etale
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.FieldTheory.Perfect

/-! # Rationalizing a closed point of a DVR model by a finite étale base extension -/

open Algebra IsLocalRing
open scoped TensorProduct
namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

universe u

variable {R A : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing A] [Algebra R A] [Algebra.FiniteType R A] [PerfectField (ResidueField R)]

/-- A closed point of the special fibre over a perfect residue field becomes
rational at a maximal ideal after a finite étale extension of DVRs. -/
theorem exists_etale_rational_special_point (P : Ideal A) [P.IsMaximal]
    (hP : P.comap (algebraMap R A) = maximalIdeal R) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R')
      (_ : Algebra R R') (_ : IsLocalHom (algebraMap R R')),
      Module.Finite R R' ∧ Algebra.Etale R R' ∧
        ∃ (P' : Ideal (R' ⊗[R] A)) (_ : P'.IsMaximal),
          P'.comap (Algebra.TensorProduct.includeRight : A →ₐ[R] R' ⊗[R] A).toRingHom = P ∧
          P'.comap (algebraMap R' (R' ⊗[R] A)) = maximalIdeal R' ∧
          Function.Surjective ((residue (Localization.AtPrime P')).comp
            (algebraMap R' (Localization.AtPrime P'))) := by
  let k := ResidueField R
  let K := A ⧸ P
  let : Field K := Ideal.Quotient.field P
  let a := (Ideal.Quotient.mk P).comp (algebraMap R A)
  let d : k →+* K := Ideal.Quotient.lift (maximalIdeal R) a (by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change x ∈ P.comap (algebraMap R A)
    rwa [hP])
  let := d.toAlgebra
  have : IsScalarTower R k K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType R K := inferInstanceAs (Algebra.FiniteType R (A ⧸ P))
  have : Algebra.FiniteType k K := Algebra.FiniteType.of_restrictScalars_finiteType R k K
  have : FiniteDimensional k K := finite_of_finite_type_of_isJacobsonRing k K
  obtain ⟨R', _, _, _, _, _, hf, he, _, ⟨e⟩⟩ :=
    TauCeti.IsDiscreteValuationRing.exists_etale_residueField_algEquiv R K
  let b₀ := e.toRingEquiv.toRingHom.comp (residue R')
  have hb₀ : Function.Surjective b₀ := e.surjective.comp residue_surjective
  let b : R' →ₐ[R] K :=
    { toRingHom := b₀
      commutes' := fun x ↦ by
        change e (residue R' (algebraMap R R' x)) = algebraMap R K x
        rw [← ResidueField.algebraMap_residue, e.commutes]
        rfl }
  let c := Ideal.Quotient.mkₐ R P
  let φ := (Algebra.TensorProduct.lift b c fun _ _ ↦ .all _ _).toRingHom
  have hφL (x : R') : φ (algebraMap R' (R' ⊗[R] A) x) = b₀ x := by
    change (Algebra.TensorProduct.lift b c _ : R' ⊗[R] A →ₐ[R] K) (x ⊗ₜ[R] (1 : A)) = _
    simp [b]
  have hφR (x : A) : φ ((Algebra.TensorProduct.includeRight : A →ₐ[R] R' ⊗[R] A) x) =
      Ideal.Quotient.mk P x := by
    change (Algebra.TensorProduct.lift b c _ : R' ⊗[R] A →ₐ[R] K) ((1 : R') ⊗ₜ[R] x) = _
    simp [c] <;> rfl
  have hφ : Function.Surjective φ := by
    intro x
    obtain ⟨y, rfl⟩ := hb₀ x
    exact ⟨algebraMap R' (R' ⊗[R] A) y, hφL y⟩
  let P' := RingHom.ker φ
  have : P'.IsMaximal := RingHom.ker_isMaximal_of_surjective φ hφ
  refine ⟨R', ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hf, he, P', ‹_›, ?_, ?_, ?_⟩
  · ext x
    change φ ((Algebra.TensorProduct.includeRight : A →ₐ[R] R' ⊗[R] A) x) = 0 ↔ x ∈ P
    rw [hφR, Ideal.Quotient.eq_zero_iff_mem]
  · ext x
    change φ (algebraMap R' (R' ⊗[R] A) x) = 0 ↔ x ∈ maximalIdeal R'
    rw [hφL]
    change e (residue R' x) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective, residue_eq_zero_iff]
  · intro y
    obtain ⟨x, hx⟩ := P'.algebraMap_residueField_surjective y
    obtain ⟨z, hz⟩ := hb₀ (φ x)
    refine ⟨z, ?_⟩
    change residue (Localization.AtPrime P')
      (algebraMap R' (Localization.AtPrime P') z) = y
    rw [IsScalarTower.algebraMap_apply R' (R' ⊗[R] A)]
    change algebraMap (R' ⊗[R] A) P'.ResidueField (algebraMap R' (R' ⊗[R] A) z) = y
    rw [← hx, ← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
    change φ (algebraMap R' (R' ⊗[R] A) z - x) = 0
    rw [map_sub, hφL, hz, sub_self]

#print axioms exists_etale_rational_special_point
end
end Theorem13
