import Theorem13bStabilizerCompletedCoefficients
import Theorem13bStabilizerBaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import Mathlib.RingTheory.Unramified.LocalRing
import TauCeti.RingTheory.RegularLocalRing.Descent
import Mathlib.RingTheory.Flat.Localization

/-! # The finite affine quotient of a smooth relative curve has regular special fibre -/
open TauCeti AlgebraicGeometry PowerSeries IsLocalRing
open scoped TensorProduct PowerSeries Pointwise

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {R A S G : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [PerfectField (ResidueField R)] [CommRing A] [CommRing S]
  [Algebra R A] [Algebra A S] [Algebra R S] [IsScalarTower R A S]
  [Group G] [Finite G] [MulSemiringAction G S] [SMulCommClass G R S] [SMulCommClass G A S]
  [Algebra.IsInvariant A S G] [FaithfulSMul A S]
  [Algebra.FiniteType R A] [Algebra.FiniteType R S]
  [SmoothOfRelativeDimension 1 (Spec.algebraMap R S)]

include G

/-- A closed stalk of the quotient special fibre is regular, including in characteristics
dividing the order of the finite group. -/
theorem invariant_fibre_localization_regular_of_etale_disks
    (hDiskLift : ∀ (m : Ideal S) [m.IsMaximal],
      m.comap (algebraMap R S) = maximalIdeal R →
      ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : IsDiscreteValuationRing T)
        (_ : Algebra R T) (_ : IsLocalHom (algebraMap R T)),
        Module.Finite R T ∧ Algebra.Etale R T ∧
          ∃ (m' : Ideal (T ⊗[R] S)) (_ : m'.IsMaximal),
            m'.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] T ⊗[R] S).toRingHom = m ∧
            m'.comap (algebraMap T (T ⊗[R] S)) = maximalIdeal T ∧
            let L := Localization.AtPrime m'
            ∃ e : (AdicCompletion (maximalIdeal T) T)⟦X⟧ ≃+* AdicCompletion (maximalIdeal L) L,
              ∀ t : T, e (C (AdicCompletion.of (maximalIdeal T) T t)) =
                AdicCompletion.of (maximalIdeal L) L (algebraMap T L t))
    (p : Ideal A) [p.IsMaximal] (hp : p.comap (algebraMap R A) = maximalIdeal R)
    {r : R} (hr : Irreducible r) :
    IsRegularLocalRing (Localization.AtPrime p ⧸
      Ideal.span {algebraMap A (Localization.AtPrime p) (algebraMap R A r)}) := by
  have : Algebra.IsIntegral A S := Algebra.IsInvariant.isIntegral A S G
  let M : p.primesOver S := Classical.choice inferInstance
  let m := M.val
  have : m.IsPrime := M.property.1
  have hm : m.LiesOver p := M.property.2
  have : m.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under m (by
    rw [← hm.over]
    infer_instance)
  have hc : m.comap (algebraMap R S) = maximalIdeal R := by
    rw [IsScalarTower.algebraMap_eq R A S, ← Ideal.comap_comap, show m.comap (algebraMap A S) = p
      from hm.over.symm, hp]
  obtain ⟨T, _, _, _, _, _, _, hE, m', _, hOld, hNew, e, he⟩ :=
    hDiskLift m hc
  let A' := T ⊗[R] A
  let S' := T ⊗[R] S
  let f' := (Algebra.TensorProduct.map (AlgHom.id R T) (IsScalarTower.toAlgHom R A S)).toRingHom
  letI : Algebra A' S' := f'.toAlgebra
  letI : MulSemiringAction G S' := Algebra.TensorProduct.rightMulSemiringAction (K := R) T S G
  have : Module.Flat R T := inferInstance
  have : SMulCommClass G A' S' := invariant_baseChange_smulCommClass (G := G)
  have : Algebra.IsInvariant A' S' G := invariant_baseChange_isInvariant (G := G)
  have : FaithfulSMul A' S' :=
    (faithfulSMul_iff_algebraMap_injective A' S').mpr invariant_baseChange_injective
  have : IsScalarTower T A' S' := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun t ↦ by
    change (t ⊗ₜ[R] (1 : S)) = f' (t ⊗ₜ[R] (1 : A))
    simp [f'])
  have : Algebra.FiniteType T A' := inferInstanceAs (Algebra.FiniteType T (T ⊗[R] A))
  have : Algebra.FiniteType T S' := inferInstanceAs (Algebra.FiniteType T (T ⊗[R] S))
  have : Algebra.FiniteType A' S' := Algebra.FiniteType.of_restrictScalars_finiteType T A' S'
  have : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing T A'
  have : Algebra.IsIntegral A' S' := Algebra.IsInvariant.isIntegral A' S' G
  have : Module.Finite A' S' := Algebra.IsIntegral.finite
  let p' := m'.under A'
  have : p'.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal m'
  have : m'.LiesOver p' := ⟨rfl⟩
  have hp' : p'.comap (algebraMap T A') = maximalIdeal T := by
    change (m'.comap (algebraMap A' S')).comap (algebraMap T A') = _
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq T A' S']
    exact hNew
  let E := AdicCompletion.equivMaximalIdealOfAtPrime m' (Localization.AtPrime m')
  let d := e.trans E.toRingEquiv.symm
  have hd (a : T) : d (C (AdicCompletion.of (maximalIdeal T) T a)) =
      AdicCompletion.of m' S' (algebraMap A' S' (algebraMap T A' a)) := by
    apply E.injective
    change E (E.symm (e (C (AdicCompletion.of (maximalIdeal T) T a)))) = _
    rw [E.apply_symm_apply, he, AdicCompletion.equivMaximalIdealOfAtPrime_of,
      ← IsScalarTower.algebraMap_apply T A' S']
    rfl
  have hTr : Irreducible (algebraMap R T r) := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (by
    rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := R), hr.maximalIdeal_eq,
      Ideal.map_span, Set.image_singleton])
  have hreg := invariant_fibre_localization_regular_of_coeff_completion_disk
    (G := G) p' m' hp' hTr d hd
  let inclA : A →ₐ[R] A' := Algebra.TensorProduct.includeRight
  let inclS : S →ₐ[R] S' := Algebra.TensorProduct.includeRight
  have hinc : f'.comp inclA.toRingHom = inclS.toRingHom.comp (algebraMap A S) := by
    ext x
    rfl
  letI : Algebra A A' := Algebra.TensorProduct.rightAlgebra
  have hpold : p'.comap (algebraMap A A') = p := by
    change (m'.comap f').comap inclA.toRingHom = p
    rw [Ideal.comap_comap, hinc, ← Ideal.comap_comap, hOld]
    exact hm.over.symm
  letI : p'.LiesOver p := ⟨hpold.symm⟩
  letI := Localization.AtPrime.algebraOfLiesOver p p'
  let L := Localization.AtPrime p
  let L' := Localization.AtPrime p'
  have hflat : Module.Flat A A' := RingHom.flat_algebraMap_iff.mp
    (RingHom.Flat.isStableUnderBaseChange R T A (T ⊗[R] A)
      (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat R T)))
  have : Module.Flat L L' := inferInstanceAs (Module.Flat (Localization.AtPrime p) (Localization.AtPrime p'))
  have : IsLocalHom (algebraMap L L') := inferInstanceAs
    (IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime p')))
  have : Module.FaithfullyFlat L L' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let x := algebraMap A L (algebraMap R A r)
  let y := algebraMap A' L' (algebraMap T A' (algebraMap R T r))
  have hxy : algebraMap L L' x = y := by
    change algebraMap L L' (algebraMap A L (algebraMap R A r)) = _
    rw [← IsScalarTower.algebraMap_apply A L L', IsScalarTower.algebraMap_apply A A' L']
    congr 1
    change (1 : T) ⊗ₜ[R] (algebraMap R A r) = (algebraMap R T r) ⊗ₜ[R] (1 : A)
    calc
      _ = (1 : T) ⊗ₜ[R] (r • (1 : A)) := by rw [Algebra.smul_def, mul_one]
      _ = (r • (1 : T)) ⊗ₜ[R] (1 : A) := TensorProduct.tmul_smul _ _ _
      _ = _ := by rw [Algebra.smul_def, mul_one]
  let I : Ideal L := Ideal.span {x}
  let J := I.map (algebraMap L L')
  have hJ : J = Ideal.span {y} := by
    change (Ideal.span {x}).map (algebraMap L L') = _
    rw [Ideal.map_span, Set.image_singleton, hxy]
  exact regular_quotient_of_faithfullyFlat I (hJ ▸ hreg)

#print axioms invariant_fibre_localization_regular_of_etale_disks
end
end Theorem13
