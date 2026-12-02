import IgusaPrimitiveChartSchemeTower
import IgusaPrimitiveChartSchemeTransition
import IgusaPrimitiveChartTransition

/-! # Naturality of the formal charts along the actual Igusa tower -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory MonObj IgusaOrdinaryScheme IgusaPrimitiveDivisor IgusaPrimitiveChart
open scoped PowerSeries

namespace IgusaChartAction

noncomputable section

universe u

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  {E : EllipticCurveGeom (Spec (.of A))} {W : WeierstrassCurve A} [W.IsElliptic]
  (p : ℕ) [Fact p.Prime] [CharP A p] [CharP (IsLocalRing.ResidueField A) p]
  (hA : (p : Γ(Spec (.of A), ⊤)) = 0) (P : PointedModel E W)
  (hs : (W.map (IsLocalRing.residue A)).IsSupersingular p)
  (hh : Irreducible (PowerSeries.coeff (p - 1) W.formalGroup.invariantDifferential))

private abbrev v := verschiebungSeries W.formalGroup p
private abbrev v₀ := constantCoeff_verschiebungSeries W.formalGroup p
private abbrev g (n : ℕ) := primitive (v (W := W) p) n
private abbrev B (n : ℕ) := ChartRing (g (W := W) p n)

private abbrev quotientSpec (n : ℕ) : Spec (.of (B (W := W) p n)) ⟶ Spec (.of A⟦X⟧) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g (W := W) p n})))

private abbrev transitionSpec (n : ℕ) :
    Spec (.of (B (W := W) p (n + 1))) ⟶ Spec (.of (B (W := W) p n)) :=
  Spec.map (CommRingCat.ofHom (transition (v (W := W) p) (v₀ (W := W) p) n).toRingHom)

/-- The chart isomorphism furnished by the ambient projective formal point. -/
def residualChartIso (n : ℕ) :
    Spec (.of (B (W := W) p n)) ≅ (primitiveIdeal E p hA n).subscheme :=
  (exists_weierstrass_residual_chart_iso p hA P hs hh n).choose

@[reassoc] theorem residualChartIso_hom_ι (n : ℕ) :
    (residualChartIso p hA P hs hh n).hom ≫ (primitiveIdeal E p hA n).subschemeι =
      quotientSpec (W := W) p n ≫ (models p hA P (n + 1)).point :=
  (exists_weierstrass_residual_chart_iso p hA P hs hh n).choose_spec

omit [IsDomain A] [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [W.IsElliptic] [CharP (IsLocalRing.ResidueField A) p] in
private theorem quotientSpec_transition (n : ℕ) :
    transitionSpec (W := W) p n ≫ quotientSpec (W := W) p n =
      quotientSpec (W := W) p (n + 1) ≫
        Spec.map (CommRingCat.ofHom
          (PowerSeries.substAlgHom (R := A) (PowerSeries.HasSubst.of_constantCoeff_zero'
            (v₀ (W := W) p (n + 1)))).toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- The actual forgetful map of primitive divisors is formal Verschiebung substitution under
the chart identifications. The same chosen family of chart isomorphisms works at all levels. -/
theorem residualChartIso_forget (n : ℕ) :
    transitionSpec (W := W) p n ≫ (residualChartIso p hA P hs hh n).hom =
      (residualChartIso p hA P hs hh (n + 1)).hom ≫ primitiveForget E p hA n := by
  apply (cancel_mono (primitiveIdeal E p hA n).subschemeι).mp
  simp only [Category.assoc, residualChartIso_hom_ι, (primitiveForget_isPullback E p hA n).w,
    residualChartIso_hom_ι_assoc, point_step]
  rw [← Category.assoc, quotientSpec_transition, Category.assoc]

/-- Global functions on the actual finite primitive divisor in the chart coordinate. -/
def residualChartRingEquiv (n : ℕ) :
    Γ((primitiveIdeal E p hA n).subscheme, ⊤) ≃+* B (W := W) p n :=
  (Scheme.Γ.mapIso (residualChartIso p hA P hs hh n).op ≪≫
      Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv

/-- Pullback of functions by the actual forgetful morphism acts as the formal transition
on chart coordinates. -/
theorem residualChartRingEquiv_forget (n : ℕ)
    (x : Γ((primitiveIdeal E p hA n).subscheme, ⊤)) :
    residualChartRingEquiv p hA P hs hh (n + 1) ((primitiveForget E p hA n).appTop x) =
      transition (v (W := W) p) (v₀ (W := W) p) n (residualChartRingEquiv p hA P hs hh n x) := by
  have H := congrArg Scheme.Hom.appTop (residualChartIso_forget p hA P hs hh n)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at H
  change (((primitiveForget E p hA n).appTop ≫
      (residualChartIso p hA P hs hh (n + 1)).hom.appTop ≫ (Scheme.ΓSpecIso _).hom) x) =
    (((residualChartIso p hA P hs hh n).hom.appTop ≫ (Scheme.ΓSpecIso _).hom ≫
      CommRingCat.ofHom (transition (v (W := W) p) (v₀ (W := W) p) n).toRingHom) x)
  rw [← Category.assoc, ← H, Category.assoc, Scheme.ΓSpecIso_naturality]

end
end IgusaChartAction
