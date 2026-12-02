import Theorem15CyclicTower
import SporadicIsogenyDescent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree

/-!
# Descent from the compatible geometric tower

The actual Galois action on torsion preserves the Vélu kernel over the first
fixed field. The dual kernel then supplies the generator for the second
fixed field.
-/

namespace GonalityIsogenyClass

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
open GonalityTwoPowerOrbit SporadicIsogenyDescent IntermediateField
open scoped WeierstrassCurve

section

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω]
variable (W : WeierstrassCurve K)

/-- The ambient Vélu kernel is stable under the stabilizer of the cyclic subgroup
of full torsion. -/
theorem veluKernel_stable {k : ℕ}
    (C : CyclicSubgroupsOfOrder
      (AddSubgroup.torsionBy (W⁄Ω).toAffine.Point ((2 ^ (k + 1) : ℕ) : ℤ))
      (2 ^ (k + 1))) (σ : Ω ≃ₐ[K] Ω)
    (hσ : σ ∈ affineTorsionCyclicStabilizer W (2 ^ (k + 1)) C)
    (P : (W⁄Ω).toAffine.Point)
    (hP : Point.equivBaseChangeSelf _ P ∈ twoPowerVeluKernel (W⁄Ω) C) :
    Point.equivBaseChangeSelf _ (Multiplicative.toAdd (W.pointGaloisAction σ) P) ∈
      twoPowerVeluKernel (W⁄Ω) C := by
  let n := 2 ^ (k + 1)
  let e := Point.equivBaseChangeSelf (W⁄Ω).toAffine
  let γ := Multiplicative.toAdd (W.torsionGaloisAction (n : ℤ) σ)
  have hpres : C.val.map γ.toAddMonoidHom = C.val := congrArg Subtype.val hσ
  obtain ⟨x, hx, he⟩ := hP
  have hxP : x.val = P := e.injective he
  have hγx : γ x ∈ C.val := by
    rw [← hpres]
    exact ⟨x, hx, rfl⟩
  refine ⟨γ x, hγx, ?_⟩
  change e (γ x).val = e (Multiplicative.toAdd (W.pointGaloisAction σ) P)
  apply e.injective
  rw [show (γ x).val = Multiplicative.toAdd (W.pointGaloisAction σ) x.val from
    W.torsionGaloisAction_apply_coe _ _ _, hxP]

end

section Dual

variable {Ω : Type*} [Field Ω] [CharZero Ω] [IsSepClosed Ω] [DecidableEq Ω]

omit [CharZero Ω] [IsSepClosed Ω] in
private theorem exists_generator_dual_kernel_of_heq
    {A B A' B' : WeierstrassCurve Ω} [A.IsElliptic] [B.IsElliptic]
    [A'.IsElliptic] [B'.IsElliptic] (hA : A = A') (hB : B = B')
    {φ : Isogeny A.toAffine B.toAffine} {φ' : Isogeny A'.toAffine B'.toAffine}
    (hφ : HEq φ φ') {n : ℕ}
    (h : ∃ q : B.toAffine.Point,
      (Hom.ofIsogeny φ.dual).pointMap q = 0 ∧ addOrderOf q = n) :
    ∃ q : B'.toAffine.Point,
      (Hom.ofIsogeny φ'.dual).pointMap q = 0 ∧ addOrderOf q = n := by
  subst A' B'
  simpa only [eq_of_heq hφ] using h

/-- After the first descent, the base change of the dual isogeny has a generator
of exact order `2^(k+1)`. -/
theorem exists_dual_generator_of_descended_velu {K : Type*} [Field K] [Algebra K Ω]
    (W : WeierstrassCurve K) [W.IsElliptic] {k : ℕ} (T : (W⁄Ω).toAffine.Point)
    (hT : addOrderOf T = 2 ^ (k + 1)) (L : IntermediateField K Ω)
    (C : AddSubgroup ((W⁄Ω)⁄Ω).toAffine.Point) [Finite C]
    (hC : C = AddSubgroup.zmultiples (Point.equivBaseChangeSelf (W⁄Ω).toAffine T))
    (V : WeierstrassCurve L) [V.IsElliptic] (hV : V⁄Ω = veluCurve (W⁄Ω).toAffine C)
    (ψ : Isogeny (W⁄L).toAffine V.toAffine)
    (hψ : HEq (ψ.map (algebraMap L Ω)) (veluIsogeny (W⁄Ω).toAffine C)) :
    ∃ q : (V⁄Ω).toAffine.Point,
      (Hom.ofIsogeny (ψ.map (algebraMap L Ω)).dual).pointMap q = 0 ∧
        addOrderOf q = 2 ^ (k + 1) := by
  apply exists_generator_dual_kernel_of_heq (W.baseChange_baseChange (A := L) Ω).symm
    hV.symm hψ.symm
  subst C
  let e := Point.equivBaseChangeSelf (W⁄Ω).toAffine
  let φ := veluIsogeny (W⁄Ω).toAffine (AddSubgroup.zmultiples (e T))
  have hd : φ.degree = 2 ^ (k + 1) := (degree_cyclic_velu _ (e T)).trans
    ((e.addOrderOf_eq T).trans hT)
  exact exists_full_order_point_dual_kernel φ Nat.prime_two hd hT
    (toPointHom_ker_cyclic_velu _ T)

end Dual

noncomputable section

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω]
variable (W : WeierstrassCurve K) [W.IsElliptic]

omit [W.IsElliptic] in
private theorem finite_veluKernel {k : ℕ} (T : (W⁄Ω).toAffine.Point)
    (hT : addOrderOf T = 2 ^ (k + 1)) :
    Finite (twoPowerVeluKernel (W⁄Ω) (cyclicSubgroupOfExactOrder T hT)) := by
  apply Nat.finite_of_card_ne_zero
  rw [twoPowerVeluKernel_eq, Nat.card_zmultiples, AddEquiv.addOrderOf_eq, hT]
  positivity

/-- The geometric Vélu curve at a chosen stage of the tower. -/
def geometricVeluCurve {k : ℕ} (T : (W⁄Ω).toAffine.Point)
    (hT : addOrderOf T = 2 ^ (k + 1)) : WeierstrassCurve Ω :=
  let _ := finite_veluKernel W T hT
  veluCurve (W⁄Ω).toAffine (twoPowerVeluKernel (W⁄Ω) (cyclicSubgroupOfExactOrder T hT))

instance {k : ℕ} (T : (W⁄Ω).toAffine.Point) (hT : addOrderOf T = 2 ^ (k + 1)) :
    (geometricVeluCurve W T hT).IsElliptic := by
  unfold geometricVeluCurve
  infer_instance

/-- The geometric Vélu isogeny at a chosen stage of the tower. -/
def geometricVeluIsogeny {k : ℕ} (T : (W⁄Ω).toAffine.Point)
    (hT : addOrderOf T = 2 ^ (k + 1)) :
    Isogeny (W⁄Ω).toAffine (geometricVeluCurve W T hT).toAffine :=
  let _ := finite_veluKernel W T hT
  veluIsogeny (W⁄Ω).toAffine (twoPowerVeluKernel (W⁄Ω) (cyclicSubgroupOfExactOrder T hT))

theorem degree_geometricVeluIsogeny {k : ℕ} (T : (W⁄Ω).toAffine.Point)
    (hT : addOrderOf T = 2 ^ (k + 1)) :
    (geometricVeluIsogeny W T hT).degree = 2 ^ (k + 1) := by
  let D := twoPowerVeluKernel (W⁄Ω) (cyclicSubgroupOfExactOrder T hT)
  let _ : Finite D := finite_veluKernel W T hT
  calc
    (geometricVeluIsogeny W T hT).degree = Nat.card D := degree_veluIsogeny _ D
    _ = 2 ^ (k + 1) := by
      dsimp only [D]
      rw [twoPowerVeluKernel_eq, Nat.card_zmultiples, AddEquiv.addOrderOf_eq, hT]

theorem ker_geometricVeluIsogeny [CharZero Ω] [IsSepClosed Ω] {k : ℕ}
    (T : (W⁄Ω).toAffine.Point) (hT : addOrderOf T = 2 ^ (k + 1)) :
    (geometricVeluIsogeny W T hT).toPointHom.ker = AddSubgroup.zmultiples T := by
  let D := twoPowerVeluKernel (W⁄Ω) (cyclicSubgroupOfExactOrder T hT)
  have hD : D = AddSubgroup.zmultiples (Point.equivBaseChangeSelf (W⁄Ω).toAffine T) :=
    twoPowerVeluKernel_eq _ _ _
  let _ : Finite D := finite_veluKernel W T hT
  have hf (C : AddSubgroup ((W⁄Ω)⁄Ω).toAffine.Point) [Finite C]
      (hC : C = AddSubgroup.zmultiples (Point.equivBaseChangeSelf (W⁄Ω).toAffine T)) :
      (veluIsogeny (W⁄Ω).toAffine C).toPointHom.ker = AddSubgroup.zmultiples T := by
    subst C
    exact toPointHom_ker_cyclic_velu _ T
  exact hf D hD

/-- The quotient over the first fixed field becomes the geometric Vélu curve.
Its dual over the splitting field has a generator of full order. -/
theorem exists_descended_velu_stage [IsGalois K Ω] [CharZero Ω] [IsSepClosed Ω]
    {k : ℕ} (T : (W⁄Ω).toAffine.Point) (hT : addOrderOf T = 2 ^ (k + 1)) :
    let C := cyclicSubgroupOfExactOrder T hT
    let H := affineTorsionCyclicStabilizer W (2 ^ (k + 1)) C
    let L := fixedField H
    ∃ (V : WeierstrassCurve L) (_ : V.IsElliptic)
      (ψ : Isogeny (W⁄L).toAffine V.toAffine) (Q : (V⁄Ω).toAffine.Point),
      V⁄Ω = geometricVeluCurve W T hT ∧
      ψ.degree = 2 ^ (k + 1) ∧
      (Hom.ofIsogeny (ψ.map (algebraMap L Ω)).dual).pointMap Q = 0 ∧
      addOrderOf Q = 2 ^ (k + 1) := by
  let C := cyclicSubgroupOfExactOrder T hT
  let H := affineTorsionCyclicStabilizer W (2 ^ (k + 1)) C
  let L := fixedField H
  let D := twoPowerVeluKernel (W⁄Ω) C
  let _ : Finite D := finite_veluKernel W T hT
  have hH : IsOpen (H : Set (Ω ≃ₐ[K] Ω)) :=
    isOpen_affineTorsionCyclicStabilizer W _ (by positivity) C
  obtain ⟨V, hVell, hV, ψ, hψ⟩ := exists_velu_quotient_over_fixedField W D H hH
    (veluKernel_stable W C)
  have hcard : Nat.card D = 2 ^ (k + 1) := by
    change Nat.card (twoPowerVeluKernel (W⁄Ω) C) = _
    rw [twoPowerVeluKernel_eq, Nat.card_zmultiples, AddEquiv.addOrderOf_eq, hT]
  obtain ⟨Q, hQ, hoQ⟩ := exists_dual_generator_of_descended_velu W T hT L D
    (twoPowerVeluKernel_eq _ _ _) V hV ψ hψ
  exact ⟨V, hVell, ψ, Q, hV, (degree_eq_card_of_velu_baseChange W L D V hV ψ hψ).trans hcard,
    hQ, hoQ⟩

end

/-- A field embedding preserves the order of an affine elliptic point. -/
theorem addOrderOf_mapAlong_field {K L : Type*} [Field K] [Field L]
    [DecidableEq K] [DecidableEq L] {W : WeierstrassCurve K} (P : W.toAffine.Point)
    (i : K →+* L) : addOrderOf (P.mapAlong i i.injective) = addOrderOf P := by
  let f : W.toAffine.Point →+ (W.map i).toAffine.Point :=
    { toFun := fun p ↦ p.mapAlong i i.injective
      map_zero' := Point.mapAlong_zero _ _
      map_add' := fun p q ↦ Point.mapAlong_add _ _ p q }
  exact addOrderOf_injective f (Point.mapAlong_injective i i.injective) P

#print axioms exists_descended_velu_stage
#print axioms ker_geometricVeluIsogeny
#print axioms veluKernel_stable
#print axioms exists_dual_generator_of_descended_velu

end GonalityIsogenyClass
