import IgusaTransverseFamily
import IgusaPrimitiveChartSchemeTower
import IgusaPrimitiveChartComparison
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass

/-! # The geometric primitive Igusa divisor on transverse supersingular discs

For every supersingular geometric equation there is a good deformation with
ordinary generic fibre. On that same disc, simultaneously at all levels, the
residual divisor is the spectrum of the totally ramified primitive DVR over the base.
-/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaPrimitiveChart PowerSeries
open scoped PowerSeries
namespace IgusaResidualDisc
noncomputable section
universe u

variable {A : Type u} [CommRing A]

def pointedModel (V : WeierstrassCurve A) [V.IsElliptic] :
    PointedModel V.toEllipticCurveGeom V :=
  ⟨V.toEllipticCurveGeomIso, V.toEllipticCurveGeomIso_hom_projModelOver,
    V.zero_toEllipticCurveGeomIso_hom⟩

variable [IsDomain A] (p : ℕ) [Fact p.Prime] [CharP A p]

omit [Fact p.Prime] in
/-- A nonzero Hasse coefficient makes the generic fibre of the family ordinary. -/
theorem ordinary_generic (V : WeierstrassCurve A) [V.IsElliptic]
    (h : coeff (p-1) V.formalGroup.invariantDifferential ≠ 0) :
    (V.map (algebraMap A (FractionRing A))).IsOrdinary p := by
  let : CharP (FractionRing A) p :=
    charP_of_injective_ringHom (IsFractionRing.injective A (FractionRing A)) p
  apply ((V.map _).isOrdinary_iff_coeff_invariantDifferential_formalGroup_ne_zero).mpr
  rw [V.map_formalGroup, ← FormalGroup.map_invariantDifferential, coeff_map]
  exact fun hz => h (IsFractionRing.injective A (FractionRing A) (hz.trans (map_zero _).symm))

/-- The scheme comparison preserves the structure morphism to the complete base. -/
theorem residual_over_base (V : WeierstrassCurve A) [V.IsElliptic]
    [IsDiscreteValuationRing A] [IsAdicComplete (maximalIdeal A) A] [CharP (ResidueField A) p]
    (hs : (V.map (residue A)).IsSupersingular p)
    (h : Irreducible (coeff (p-1) V.formalGroup.invariantDifferential)) (r : ℕ) :
    let B := ChartRing (primitive (verschiebungSeries V.formalGroup p) r)
    let hA := Scheme.natCast_spec_eq_zero (p := p) (.of A)
    Nonempty (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A B))) ≅
      Over.mk (IgusaPrimitiveDivisor.structureMap V.toEllipticCurveGeom p hA r)) := by
  dsimp only
  let hA := Scheme.natCast_spec_eq_zero (p := p) (.of A)
  obtain ⟨e, he⟩ := exists_weierstrass_residual_chart_iso p hA (pointedModel V) hs h r
  refine ⟨Over.isoMk e ?_⟩
  change e.hom ≫ _ ≫ _ = _
  rw [← Category.assoc, he, Category.assoc, PointedModel.point_over, ← Spec.map_comp]
  rfl

variable {K : Type u} [Field K] [IsAlgClosed K] [CharP K p]
local instance discChar : CharP K⟦X⟧ p := charP_of_injective_ringHom C_injective p
local instance residueChar : CharP (ResidueField K⟦X⟧) p :=
  charP_of_injective_ringHom (PowerSeries.residueFieldOfPowerSeries (k := K)).symm.toRingHom.injective p
local instance discComplete : IsAdicComplete (maximalIdeal K⟦X⟧) K⟦X⟧ := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  infer_instance

/-- An actual residual Igusa cover with ordinary generic fibre and totally ramified
closed fibre, through every supersingular geometric Weierstrass equation. -/
theorem exists_residual_disc (W : WeierstrassCurve K) [W.IsElliptic] (hs : W.IsSupersingular p) :
    ∃ (V : WeierstrassCurve K⟦X⟧) (_ : V.IsElliptic), V.map constantCoeff = W ∧
      (V.map (algebraMap K⟦X⟧ (FractionRing K⟦X⟧))).IsOrdinary p ∧ ∀ r : ℕ,
      let g := primitive (verschiebungSeries V.formalGroup p) r
      let hA := Scheme.natCast_spec_eq_zero (p := p) (.of K⟦X⟧)
      Chart g ((p-1)*p^r) ∧ Nonempty
        (Over.mk (Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (Ideal.span {g})).comp (C : K⟦X⟧ →+* K⟦X⟧⟦X⟧)))) ≅
          Over.mk (IgusaPrimitiveDivisor.structureMap V.toEllipticCurveGeom p hA r)) := by
  obtain ⟨V, hV, h⟩ := IgusaTransverseFamily.exists_family W p hs
  let : V.IsElliptic := IgusaSmallCharacteristic.elliptic_of_special W hV
  have hsV := IgusaSmallCharacteristic.supersingular_residue W hV p hs
  refine ⟨V, inferInstance, hV, ordinary_generic p V h.ne_zero, fun r => ⟨?_, ?_⟩⟩
  · exact primitive_chart_of_supersingular V p hsV h r
  · exact residual_over_base p V hsV h r

end
end IgusaResidualDisc
