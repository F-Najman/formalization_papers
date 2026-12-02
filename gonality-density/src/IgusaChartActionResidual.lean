import IgusaChartActionKernel
import TauCeti.AlgebraicGeometry.IdealSheaf.SchemeTheoreticallyDominant

/-! # The unit action on the primitive divisor -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory MonObj IgusaOrdinaryScheme

namespace IgusaChartAction
set_option maxHeartbeats 60000

noncomputable section

universe u

variable {S : Scheme.{u}} (E : EllipticCurveGeom S)
  (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

open IgusaPrimitiveDivisor

private abbrev K (r : ℕ) := (levelKernel E p hS r).X

/-- The residual primitive divisor as a scheme over the base. -/
abbrev residualOver (n : ℕ) := Over.mk (structureMap E p hS n)

/-- The closed embedding of the primitive divisor into the full kernel, over the base. -/
def residualIncl (n : ℕ) : residualOver E p hS n ⟶ K E p hS (n + 1) :=
  Over.homMk (toKernel E p hS n) (by
    let i := (kernel.ι (iterate E p hS (n + 1)).hom).hom.hom
    change toKernel E p hS n ≫ (K E p hS (n + 1)).hom = structureMap E p hS n
    rw [← Over.w i, ← Category.assoc]
    rw [toKernel_comp_inclusion]
    rfl)

theorem residualIncl_left (n : ℕ) : (residualIncl E p hS n).left = toKernel E p hS n := rfl

instance residualIncl_mono (n : ℕ) : Mono (residualIncl E p hS n) := by
  have : Mono (residualIncl E p hS n).left := by
    change Mono (toKernel E p hS n)
    infer_instance
  exact Over.mono_of_mono_left _

/-- The comparison from the open generator scheme to the primitive divisor, over the base. -/
def generatorToResidual (n : ℕ) :
    Over.mk (generatorStructureMap E p hS n) ⟶ residualOver E p hS n :=
  Over.homMk (fromGeneratorOpen E p hS n) (fromGeneratorOpen_structureMap E p hS n)

@[reassoc] theorem generatorToResidual_comp (n : ℕ) :
    generatorToResidual E p hS n ≫ residualIncl E p hS n = generatorIncl E p hS n := by
  let i := (kernel.ι (iterate E p hS (n + 1)).hom).hom.hom
  have : IsClosedImmersion i.left :=
    MorphismProperty.of_isPullback (GroupScheme.isPullback_kernel_left
      (iterate E p hS (n + 1)).hom).flip E.isClosedImmersion_zero
  apply Over.OverMorphism.ext
  apply (cancel_mono i.left).mp
  change (fromGeneratorOpen E p hS n ≫ toKernel E p hS n) ≫ i.left = _
  rw [Category.assoc, toKernel_comp_inclusion]
  exact fromGeneratorOpen_ι E p hS n

section Dominance

variable (n : ℕ) [IsSchemeTheoreticallyDominant (fromGeneratorOpen E p hS n)]

private theorem ker_le_of_dominating_square {A B C : Scheme.{u}}
    (j : A ⟶ B) [IsSchemeTheoreticallyDominant j] (i : B ⟶ C)
    (a : A ⟶ A) (f : C ⟶ C) (h : j ≫ (i ≫ f) = (a ≫ j) ≫ i) :
    i.ker ≤ (i ≫ f).ker := by
  calc
    i.ker ≤ ((a ≫ j) ≫ i).ker := Scheme.Hom.le_ker_comp _ _
    _ = (j ≫ (i ≫ f)).ker := congrArg Scheme.Hom.ker h.symm
    _ = (i ≫ f).ker := j.ker_comp_of_isSchemeTheoreticallyDominant _

private theorem residualUnit_factors (u : (ZMod (p ^ (n + 1)))ˣ) :
    (toKernel E p hS n).ker ≤
      ((residualIncl E p hS n ≫ (kernelUnits E p hS (n + 1) u).asIso.hom).left).ker := by
  let k := (kernelUnits E p hS (n + 1) u).asIso.hom
  let j := generatorToResidual E p hS n
  let d := residualIncl E p hS n
  let a := generatorUnit E p hS n u
  have h : j ≫ (d ≫ k) = (a ≫ j) ≫ d := by
    dsimp only [j, d, k, a]
    rw [generatorToResidual_comp_assoc, Category.assoc, generatorToResidual_comp, generatorUnit_comp]
  change d.left.ker ≤ (d.left ≫ k.left).ker
  exact ker_le_of_dominating_square (fromGeneratorOpen E p hS n) d.left a.left k.left
    (congrArg (fun t ↦ t.left) h)

/-- The unit lift from the full kernel to the residual primitive divisor. -/
def residualUnit (u : (ZMod (p ^ (n + 1)))ˣ) :
    residualOver E p hS n ⟶ residualOver E p hS n := by
  let f := residualIncl E p hS n ≫ (kernelUnits E p hS (n + 1) u).asIso.hom
  let a := IsClosedImmersion.lift (toKernel E p hS n) f.left
    (residualUnit_factors E p hS n u)
  exact Over.homMk a (by
    change a ≫ (residualOver E p hS n).hom = _
    rw [← Over.w (residualIncl E p hS n), ← Category.assoc, residualIncl_left]
    dsimp only [a]
    rw [IsClosedImmersion.lift_fac]
    exact (Over.w f).trans (Over.w (residualIncl E p hS n)).symm)

@[reassoc] theorem residualUnit_comp (u : (ZMod (p ^ (n + 1)))ˣ) :
    residualUnit E p hS n u ≫ residualIncl E p hS n =
      residualIncl E p hS n ≫ (kernelUnits E p hS (n + 1) u).asIso.hom := by
  apply Over.OverMorphism.ext
  exact IsClosedImmersion.lift_fac (toKernel E p hS n) _ _

/-- The full unit action by automorphisms of the actual primitive divisor, over the base. -/
def residualUnits : (ZMod (p ^ (n + 1)))ˣ →* Aut (residualOver E p hS n) := by
  let j := residualIncl E p hS n
  let action := residualUnit E p hS n
  have hone : action 1 = 𝟙 _ := by
    apply (cancel_mono j).mp
    rw [residualUnit_comp, map_one, Aut.one_asIso, Iso.refl_hom, Category.comp_id, Category.id_comp]
  have hmul (u v) : action (u * v) = action v ≫ action u := by
    apply (cancel_mono j).mp
    rw [residualUnit_comp, map_mul, Aut.mul_asIso, Iso.trans_hom, Category.assoc,
      residualUnit_comp, ← Category.assoc, residualUnit_comp_assoc, Category.assoc]
  exact { toFun := fun u ↦ .of { hom := action u, inv := action u⁻¹
                                 hom_inv_id := by rw [← hmul, inv_mul_cancel, hone]
                                 inv_hom_id := by rw [← hmul, mul_inv_cancel, hone] }
          map_one' := Aut.ext (Iso.ext hone)
          map_mul' := fun u v ↦ Aut.ext (Iso.ext (hmul u v)) }

@[simp] theorem residualUnits_hom (u : (ZMod (p ^ (n + 1)))ˣ) :
    (residualUnits E p hS n u).asIso.hom = residualUnit E p hS n u := rfl

/-- The residual action restricts to the generator open action. -/
theorem generatorToResidual_residualUnit (u : (ZMod (p ^ (n + 1)))ˣ) :
    generatorToResidual E p hS n ≫ residualUnit E p hS n u =
      generatorUnit E p hS n u ≫ generatorToResidual E p hS n := by
  apply (cancel_mono (residualIncl E p hS n)).mp
  rw [Category.assoc, residualUnit_comp, generatorToResidual_comp_assoc,
    Category.assoc, generatorToResidual_comp, generatorUnit_comp]

/-- A single test point of full order makes the action on the residual divisor faithful. -/
theorem residualUnits_injective {Z : Over S} (x : Z ⟶ residualOver E p hS n)
    (hx : orderOf (x ≫ residualIncl E p hS n) = p ^ (n + 1)) :
    Function.Injective (residualUnits E p hS n) := by
  intro u v huv
  apply unit_eq_of_same_generator E p hS (n + 1) _ hx u v
  have h := congrArg (fun e : Aut (residualOver E p hS n) ↦ e.asIso.hom) huv
  simpa only [Category.assoc, ← residualUnit_comp, ← residualUnits_hom] using
    congrArg (fun f ↦ x ≫ f ≫ residualIncl E p hS n) h

end Dominance

end
end IgusaChartAction
