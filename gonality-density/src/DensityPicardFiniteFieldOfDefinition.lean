import DensityPicardFiniteEtalePointLift
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Finite fields of definition for geometric points

A point defined over an algebraic field extension is defined over a
finite subextension when its scheme is locally of finite type. Over a
Henselian base with perfect residue field this gives a finite étale
base change that lifts a geometric point of a smooth special fibre.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open Scheme TauCeti

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem exists_finite_intermediateField_factor_of_algHom
    {k Ω A : Type u} [Field k] [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (a : A →ₐ[k] Ω) :
    ∃ K : IntermediateField k Ω, Module.Finite k K ∧
      ∃ b : A →ₐ[k] K, K.val.comp b = a := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out (R := k) (A := A))
  let T : Set Ω := a '' (s : Set A)
  let K := IntermediateField.adjoin k T
  have : Finite T := ((Set.toFinite (s : Set A)).image a).to_subtype
  have hK : Module.Finite k K := IntermediateField.finiteDimensional_adjoin
    fun x _ ↦ (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hm : Algebra.adjoin k (s : Set A) ≤ K.toSubalgebra.comap a := by
    apply Algebra.adjoin_le
    intro x hx
    exact IntermediateField.subset_adjoin k T ⟨x, hx, rfl⟩
  have ha (x : A) : a x ∈ K := hm (hs ▸ Set.mem_univ x)
  let b : A →ₐ[k] K :=
    { toFun := fun x ↦ ⟨a x, ha x⟩
      map_one' := Subtype.ext (map_one a)
      map_mul' := fun x y ↦ Subtype.ext (map_mul a x y)
      map_zero' := Subtype.ext (map_zero a)
      map_add' := fun x y ↦ Subtype.ext (map_add a x y)
      commutes' := fun x ↦ Subtype.ext (a.commutes x) }
  exact ⟨K, hK, b, rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Each field-valued point on a locally finite-type scheme over a field
is defined over a finite subextension of its algebraic field of definition. -/
theorem exists_finite_field_of_definition
    {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (t : Spec (.of Ω) ⟶ X) (ht : t ≫ f = Spec.algebraMap k Ω) :
    ∃ K : IntermediateField k Ω, Module.Finite k K ∧ ∃ b : Spec (.of K) ⟶ X,
      b ≫ f = Spec.algebraMap k K ∧ Spec.algebraMap K Ω ≫ b = t := by
  obtain ⟨U, hU, htU, _⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤)
    (x := t default) (Opens.mem_top _)
  have hr : Set.range t ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [U.range_ι, Subsingleton.elim x default]
    exact htU
  let z := IsOpenImmersion.lift U.ι t hr
  have hz : z ≫ U.ι = t := IsOpenImmersion.lift_fac _ _ _
  have : IsAffine U.toScheme := hU
  let A := Γ(U.toScheme, ⊤)
  let i : Spec A ⟶ X := U.toScheme.isoSpec.inv ≫ U.ι
  let z' : Spec (.of Ω) ⟶ Spec A := z ≫ U.toScheme.isoSpec.hom
  have hz' : z' ≫ i = t := by simp [i, z', hz]
  let c := Spec.preimage (i ≫ f)
  have hc : Spec.map c = i ≫ f := Spec.map_preimage _
  let : Algebra k A := c.hom.toAlgebra
  have hf : LocallyOfFiniteType (Spec.map c) := by rw [hc]; unfold i; infer_instance
  have : Algebra.FiniteType k A :=
    RingHom.finiteType_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hf)
  let a := Spec.preimage z'
  have ha : Spec.map a = z' := Spec.map_preimage _
  have hca : c ≫ a = CommRingCat.ofHom (algebraMap k Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ha, hc, ← Category.assoc, hz', ht]
  let a' : A →ₐ[k] Ω :=
    { a.hom with
      commutes' := fun x ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hca) x }
  obtain ⟨K, hK, b, hb⟩ := exists_finite_intermediateField_factor_of_algHom a'
  let b' : Spec (.of K) ⟶ X := Spec.map (CommRingCat.ofHom b.toRingHom) ≫ i
  refine ⟨K, hK, b', ?_, ?_⟩
  · rw [Category.assoc, ← hc, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x ↦ b.commutes x
  · have hba : CommRingCat.ofHom b.toRingHom ≫ CommRingCat.ofHom (algebraMap K Ω) = a :=
      CommRingCat.hom_ext (congrArg AlgHom.toRingHom hb)
    rw [← Category.assoc, ← Spec.map_comp, hba, ha, hz']

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- A geometric point of a smooth special fibre lifts over a finite
étale Henselian local extension when the residue field is perfect. -/
theorem exists_finiteEtale_lift_of_smooth_geometricSpecialPoint
    (R : Type u) [CommRing R] [HenselianLocalRing R] [PerfectField (ResidueField R)]
    (Ω : Type u) [Field Ω] [Algebra (ResidueField R) Ω] [Algebra.IsAlgebraic (ResidueField R) Ω]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Smooth f]
    (x : Spec (.of Ω) ⟶ X)
    (hx : x ≫ f = Spec.algebraMap (ResidueField R) Ω ≫ CommRingCat.localClosedPoint (.of R)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B)
      (_ : Algebra.Etale R B) (_ : Module.Finite R B) (_ : HenselianLocalRing B)
      (j : ResidueField B →+* Ω) (a : Spec (.of B) ⟶ X),
      a ≫ f = Spec.algebraMap R B ∧
      Spec.map (CommRingCat.ofHom j) ≫ CommRingCat.localClosedPoint (.of B) ≫ a = x := by
  let k := ResidueField R
  let c := CommRingCat.localClosedPoint (.of R)
  let Y := pullback c f
  let q := pullback.fst c f
  let p := pullback.snd c f
  let y := pullback.lift (Spec.algebraMap k Ω) x hx.symm
  have hy : y ≫ q = Spec.algebraMap k Ω := pullback.lift_fst _ _ _
  have : LocallyOfFiniteType q := inferInstanceAs (LocallyOfFiniteType (pullback.fst c f))
  obtain ⟨K, hK, t, ht, hty⟩ := exists_finite_field_of_definition q y hy
  let : Algebra R K := ((algebraMap k K).comp (IsLocalRing.residue R)).toAlgebra
  have : IsScalarTower R k K := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite k K := hK
  have : Algebra.IsAlgebraic k K := Algebra.IsAlgebraic.of_finite k K
  have : Algebra.IsSeparable k K := inferInstance
  have ht' : (t ≫ p) ≫ f = Spec.algebraMap R K := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, ht]
    exact (Spec.map_comp _ _).symm
  obtain ⟨B, _, _, hEt, hFin, _, e, b, hb, hsb⟩ :=
    exists_finiteEtale_lift_of_smooth_residuePoint R K f (t ≫ p) ht'
  let j : ResidueField B →+* Ω := (algebraMap K Ω).comp e.toRingHom
  refine ⟨B, inferInstance, inferInstance, hEt, hFin, inferInstance, j, b, hb, ?_⟩
  rw [hsb]
  have hj : Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom) =
      Spec.algebraMap K Ω := by
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun r ↦ congrArg (algebraMap K Ω) (e.apply_symm_apply r)
  rw [← Category.assoc, hj, ← Category.assoc, hty]
  exact pullback.lift_snd _ _ _

#print axioms exists_finite_field_of_definition
#print axioms exists_finiteEtale_lift_of_smooth_geometricSpecialPoint

end
end GonalityDensity
