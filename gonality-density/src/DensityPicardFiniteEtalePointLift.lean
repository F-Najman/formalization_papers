import DensityPicardHenselianLifting
import TauCeti.RingTheory.Henselian.FiniteEtale
import TauCeti.RingTheory.Etale.Field
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient

/-!
# Lifting a smooth point after finite étale change of residue field

Finite separable residue extensions lift to finite étale Henselian
local algebras. A smooth point defined over such a residue extension
then gives an actual point over the finite étale base.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing TensorProduct
open TauCeti Scheme

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- A finite separable extension of the residue field is the residue
field of a finite étale Henselian local algebra. The comparison is
over the original ring. -/
theorem exists_finiteEtale_henselianLocalRing_residueEquiv
    (R : Type u) [CommRing R] [HenselianLocalRing R]
    (K : Type u) [Field K] [Algebra R K] [Algebra (ResidueField R) K]
    [IsScalarTower R (ResidueField R) K] [Algebra.IsSeparable (ResidueField R) K]
    [Module.Finite (ResidueField R) K] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B)
      (_ : Algebra.Etale R B) (_ : Module.Finite R B) (_ : HenselianLocalRing B),
      Nonempty (ResidueField B ≃ₐ[R] K) := by
  let m := maximalIdeal R
  let : Algebra (R ⧸ m) K := ‹Algebra (ResidueField R) K›
  let : IsScalarTower R (R ⧸ m) K := ‹IsScalarTower R (ResidueField R) K›
  have : Module.Finite (R ⧸ m) K := ‹Module.Finite (ResidueField R) K›
  have : Algebra.Etale (R ⧸ m) K := Algebra.Etale.of_isSeparable (ResidueField R) K
  obtain ⟨B, _, _, hEt, hFin, ⟨e₀⟩⟩ :=
    TauCeti.HenselianRing.exists_etale_and_finite_and_tensorProduct_algEquiv m K
  have : Module.Finite R B := hFin
  let J := m.map (algebraMap R B)
  let e : (B ⧸ J) ≃ₐ[R] K :=
    ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor B m).trans e₀).restrictScalars R
  let q : B →ₐ[R] K := e.toAlgHom.comp (Ideal.Quotient.mkₐ R J)
  have hq : Function.Surjective q := e.surjective.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker q.toRingHom = J := by
    ext b
    change e (Ideal.Quotient.mk J b) = 0 ↔ b ∈ J
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h ↦ e.injective (h.trans (map_zero e).symm), fun h ↦ h ▸ map_zero e⟩
  have hJ : J.IsMaximal := hker ▸ RingHom.ker_isMaximal_of_surjective q.toRingHom hq
  have hJac : J ≤ Ring.jacobson B := by
    have : HenselianRing B J := inferInstance
    exact HenselianRing.jac
  have : IsLocalRing B := IsLocalRing.of_unique_max_ideal ⟨J, hJ, fun I hI ↦ by
    let : I.IsMaximal := hI
    exact (hJ.eq_of_le hI.ne_top (hJac.trans (Ring.jacobson_le_of_isMaximal I))).symm⟩
  have : HenselianLocalRing B := TauCeti.HenselianLocalRing.of_isIntegral R B
  exact ⟨B, inferInstance, inferInstance, hEt, hFin, inferInstance,
    ⟨residueFieldAlgEquivOfSurjective hq⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- A point on a smooth special fibre defined over a finite separable
extension lifts through a finite étale local base change. -/
theorem exists_finiteEtale_lift_of_smooth_residuePoint
    (R : Type u) [CommRing R] [HenselianLocalRing R]
    (K : Type u) [Field K] [Algebra R K] [Algebra (ResidueField R) K]
    [IsScalarTower R (ResidueField R) K] [Algebra.IsSeparable (ResidueField R) K]
    [Module.Finite (ResidueField R) K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Smooth f]
    (x : Spec (.of K) ⟶ X) (hx : x ≫ f = Spec.algebraMap R K) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B)
      (_ : Algebra.Etale R B) (_ : Module.Finite R B) (_ : HenselianLocalRing B)
      (e : ResidueField B ≃ₐ[R] K) (a : Spec (.of B) ⟶ X),
        a ≫ f = Spec.algebraMap R B ∧
        CommRingCat.localClosedPoint (.of B) ≫ a = Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ x := by
  obtain ⟨B, _, _, hEt, hFin, _, ⟨e⟩⟩ :=
    exists_finiteEtale_henselianLocalRing_residueEquiv R K
  let p := Spec.algebraMap R B
  let s := CommRingCat.localClosedPoint (.of B)
  let t := Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ x
  have ht : s ≫ p = t ≫ f := by
    change Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)) ≫ Spec.algebraMap R B =
      (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ x) ≫ f
    rw [Category.assoc, hx, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext r
    exact (e.symm.commutes r).symm
  let b := pullback.lift s t ht
  have hb : b ≫ pullback.fst p f = s := pullback.lift_fst _ _ _
  obtain ⟨v, hv, hvs⟩ := exists_lift_localClosedPoint_of_smooth (.of B) (pullback.fst p f) b hb
  refine ⟨B, inferInstance, inferInstance, hEt, hFin, inferInstance, e,
    v ≫ pullback.snd p f, ?_, ?_⟩
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hv, Category.id_comp]
  · rw [← Category.assoc, hvs, pullback.lift_snd]

#print axioms exists_finiteEtale_henselianLocalRing_residueEquiv
#print axioms exists_finiteEtale_lift_of_smooth_residuePoint

end
end GonalityDensity
