import IgusaChartActionResidual

/-! # The congruence action over the lower primitive divisor -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory MonObj IgusaOrdinaryScheme IgusaPrimitiveChart IgusaPrimitiveDivisor
open IgusaOrdinaryCongruence

namespace IgusaChartAction

noncomputable section

universe u

variable {S : Scheme.{u}} (E : EllipticCurveGeom S)
  (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- The actual forgetful morphism is a morphism over the elliptic base. -/
def residualForget (n : ℕ) : residualOver E p hS (n + 1) ⟶ residualOver E p hS n :=
  Over.homMk (primitiveForget E p hS n) (by
    let i : Over.mk (twist E p hS (n + 1 + 1)).structureMap ⟶
        Over.mk (twist E p hS (n + 1)).structureMap := (step E p hS (n + 1)).hom.hom.hom
    change primitiveForget E p hS n ≫ ((primitiveIdeal E p hS n).subschemeι ≫ _) = _
    rw [← Category.assoc, (primitiveForget_isPullback E p hS n).w, Category.assoc]
    change (primitiveIdeal E p hS (n + 1)).subschemeι ≫ (i.left ≫ _) = _
    have hwi : i.left ≫ (twist E p hS (n + 1)).structureMap =
        (twist E p hS (n + 1 + 1)).structureMap := Over.w i
    rw [hwi]
    rfl)

theorem residualForget_left (n : ℕ) :
    (residualForget E p hS n).left = primitiveForget E p hS n := rfl

/-- The two forgetful maps agree under the inclusion of the primitive divisor into the full
Verschiebung kernel. -/
@[reassoc] theorem residualForget_comp (n : ℕ) :
    residualForget E p hS n ≫ residualIncl E p hS n =
      residualIncl E p hS (n + 1) ≫ (forget E p hS (n + 1)).hom.hom := by
  let i := (kernel.ι (iterate E p hS (n + 1)).hom).hom.hom
  have : IsClosedImmersion i.left :=
    MorphismProperty.of_isPullback (GroupScheme.isPullback_kernel_left
      (iterate E p hS (n + 1)).hom).flip E.isClosedImmersion_zero
  apply Over.OverMorphism.ext
  apply (cancel_mono i.left).mp
  change (primitiveForget E p hS n ≫ toKernel E p hS n) ≫ i.left =
    (toKernel E p hS (n + 1) ≫ (forget E p hS (n + 1)).hom.hom.left) ≫ i.left
  rw [Category.assoc, Category.assoc, toKernel_comp_inclusion]
  rw [(isPullback_forget_left E p hS (n + 1)).w, ← Category.assoc, toKernel_comp_inclusion]
  exact (primitiveForget_isPullback E p hS n).w

section RelativeAction

variable (n : ℕ) [IsSchemeTheoreticallyDominant (fromGeneratorOpen E p hS (n + 1))]

/-- Every congruence unit acts over the lower level of the primitive tower. -/
@[reassoc] theorem residualUnits_congruence_forget (u : transitionKernel p n) :
    (residualUnits E p hS (n + 1) u.val).asIso.hom ≫ residualForget E p hS n =
      residualForget E p hS n := by
  apply (cancel_mono (residualIncl E p hS n)).mp
  rw [Category.assoc, residualForget_comp, ← Category.assoc, residualUnits_hom, residualUnit_comp,
    Category.assoc, kernelUnits_forget_congruence]

/-- The order-p congruence action by automorphisms over the lower primitive divisor. -/
def residualTransitionUnits : transitionKernel p n →*
    Aut (Over.mk (primitiveForget E p hS n)) := by
  let K := transitionKernel p n
  let U := (residualUnits E p hS (n + 1)).comp (K.subtype)
  let π := primitiveForget E p hS n
  let lift (u : K) : Over.mk π ⟶ Over.mk π :=
    Over.homMk ((U u).asIso.hom.left) (by
      have h := residualUnits_congruence_forget E p hS n u
      exact congrArg (fun t ↦ t.left) h)
  have hone : lift 1 = 𝟙 _ := by
    apply Over.OverMorphism.ext
    change (U 1).asIso.hom.left = 𝟙 _
    rw [map_one, Aut.one_asIso, Iso.refl_hom, Over.id_left]
  have hmul (u v : K) : lift (u * v) = lift v ≫ lift u := by
    apply Over.OverMorphism.ext
    change (U (u * v)).asIso.hom.left = ((U v).asIso.hom ≫ (U u).asIso.hom).left
    rw [map_mul, Aut.mul_asIso, Iso.trans_hom]
  exact { toFun := fun u ↦ .of { hom := lift u, inv := lift u⁻¹
                                 hom_inv_id := by rw [← hmul, inv_mul_cancel, hone]
                                 inv_hom_id := by rw [← hmul, mul_inv_cancel, hone] }
          map_one' := Aut.ext (Iso.ext hone)
          map_mul' := fun u v ↦ Aut.ext (Iso.ext (hmul u v)) }

@[simp] theorem residualTransitionUnits_hom_left (u : transitionKernel p n) :
    (residualTransitionUnits E p hS n u).asIso.hom.left =
      (residualUnits E p hS (n + 1) u.val).asIso.hom.left := rfl

/-- The action over the lower primitive level is faithful as soon as the upper
primitive divisor has one test point of full order. -/
theorem residualTransitionUnits_injective {Z : Over S}
    (x : Z ⟶ residualOver E p hS (n + 1))
    (hx : orderOf (x ≫ residualIncl E p hS (n + 1)) = p ^ (n + 2)) :
    Function.Injective (residualTransitionUnits E p hS n) := by
  intro u v huv
  apply Subtype.ext
  apply residualUnits_injective E p hS (n + 1) x hx
  apply Aut.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  exact congrArg (fun e ↦ e.asIso.hom.left) huv

end RelativeAction

end
end IgusaChartAction
