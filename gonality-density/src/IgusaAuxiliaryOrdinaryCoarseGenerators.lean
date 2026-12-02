import IgusaAuxiliaryOrdinaryCoarseSections

/-! # The ordinary primitive section is an actual generator of the Verschiebung kernel -/

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open IgusaOrdinaryScheme IgusaPrimitiveChart IgusaPrimitiveDivisor IgusaChartAction
open MonoidalCategory MonObj IsLocalRing

namespace IgusaAuxiliaryOrdinary

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

universe u

/-- An actual point of the iterated Verschiebung kernel having order `p^(n+1)`. -/
def FullGenerator {S : Scheme.{u}} (E : EllipticCurveGeom S) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ) : Type u :=
  {g : Over.mk (𝟙 S) ⟶ (levelKernel E p hS (n + 1)).X // orderOf g = p ^ (n + 1)}

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω]

variable (E : EllipticCurveGeom (Spec (.of Ω))) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(Spec (.of Ω), ⊤)) = 0)
variable (hOrd : IsGeometricallyOrdinary E p) (n : ℕ)

/-- On an ordinary geometric fibre the open scheme of generators classifies exactly
the points of full order. -/
def generatorOpenEquiv :
    (Over.mk (𝟙 (Spec (.of Ω))) ⟶ Over.mk (generatorStructureMap E p hS n)) ≃ FullGenerator E p hS n := by
  let j := generatorIncl E p hS n
  let i := (generatorOpen E p hS n).ι
  have hcrit (g : Over.mk (𝟙 (Spec (.of Ω))) ⟶ (levelKernel E p hS (n+1)).X) :
      g.left (closedPoint Ω) ∈ generatorOpen E p hS n ↔ orderOf g = p ^ (n + 1) :=
    mem_generatorOpen_iff_orderOf E p hS (step_etale_of_isGeometricallyOrdinary E p hS hOrd)
      (𝟙 (Spec (.of Ω))) n g
  let lift (g : FullGenerator E p hS n) : Over.mk (𝟙 (Spec (.of Ω))) ⟶ Over.mk (generatorStructureMap E p hS n) := by
    have hr : Set.range g.1.left ⊆ Set.range i := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      change (Spec (.of Ω) : Scheme) at y
      rw [Subsingleton.elim y (closedPoint Ω)]
      exact (hcrit g.1).mpr g.2
    exact Over.homMk (IsOpenImmersion.lift i g.1.left hr) (by
      change IsOpenImmersion.lift i g.1.left hr ≫ i ≫ ((levelKernel E p hS (n+1)).X).hom = _
      rw [← Category.assoc, IsOpenImmersion.lift_fac]
      exact Over.w g.1)
  have hlift (g : FullGenerator E p hS n) : lift g ≫ j = g.1 :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  exact {
    toFun := fun x ↦ ⟨x ≫ j, (hcrit (x ≫ j)).mp (x.left (closedPoint Ω)).property⟩
    invFun := lift
    left_inv := fun x ↦ (cancel_mono j).mp (hlift _)
    right_inv := fun x ↦ Subtype.ext (hlift _) }

private def ordinaryOverIso : Over.mk (generatorStructureMap E p hS n) ≅ residualOver E p hS n :=
  letI := isIso_fromGeneratorOpen E p hS hOrd n
  Over.isoMk (asIso (fromGeneratorOpen E p hS n)) (fromGeneratorOpen_structureMap E p hS n)

omit [IsAlgClosed Ω] in
private theorem ordinaryOverIso_hom :
    (ordinaryOverIso E p hS hOrd n).hom = generatorToResidual E p hS n :=
  Over.OverMorphism.ext rfl

/-- The primitive divisor section over an ordinary algebraically closed field is an
actual full-order generator, through the immersion into the Verschiebung kernel. -/
def ordinaryPrimitiveEquiv :
    (Over.mk (𝟙 (Spec (.of Ω))) ⟶ residualOver E p hS n) ≃ FullGenerator E p hS n :=
  (Iso.homCongr (.refl _) (ordinaryOverIso E p hS hOrd n).symm).trans
    (generatorOpenEquiv E p hS hOrd n)

/-- Through the generator equivalence, the chosen point of the kernel is the actual
primitive section composed with its closed immersion. -/
theorem ordinaryPrimitiveEquiv_value (x : Over.mk (𝟙 (Spec (.of Ω))) ⟶ residualOver E p hS n) :
    (ordinaryPrimitiveEquiv E p hS hOrd n x).1 = x ≫ residualIncl E p hS n := by
  let e := ordinaryOverIso E p hS hOrd n
  change ((𝟙 _ ≫ x) ≫ e.inv) ≫ generatorIncl E p hS n = _
  rw [Category.id_comp, ← generatorToResidual_comp, ← ordinaryOverIso_hom E p hS hOrd n,
    Category.assoc, Iso.inv_hom_id_assoc]

#print axioms generatorOpenEquiv
#print axioms ordinaryPrimitiveEquiv_value

end
end IgusaAuxiliaryOrdinary
