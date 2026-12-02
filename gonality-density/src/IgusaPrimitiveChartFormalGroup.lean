import IgusaPrimitiveChart
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular
import TauCeti.RingTheory.FormalGroup.Frobenius.Basic
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Order

/-!
# The Verschiebung series of the elliptic formal group

In characteristic `p`, formal Verschiebung is the unique Frobenius factor of `[p]`.
The supersingular height-two condition forces this factor to reduce to a series of order
`p`. Its first coefficient is the Hasse coefficient of the Weierstrass formal group.
-/

open TauCeti IsLocalRing
open scoped PowerSeries

namespace IgusaPrimitiveChart

noncomputable section

section Verschiebung

variable {A : Type*} [CommRing A] (F : FormalGroup A) [F.IsComm]
  (p : ℕ) [Fact p.Prime] [CharP A p]

omit [Fact p.Prime] in
private theorem tangent_p_series_zero : PowerSeries.coeff 1 (F.nsmulHom p).toPowerSeries = 0 := by
  rw [FormalGroup.nsmulHom_toPowerSeries, FormalGroup.coeff_one_nsmulSeries, CharP.cast_eq_zero A p]

/-- Formal Verschiebung, as the Frobenius factor of multiplication by the characteristic. -/
def formalVerschiebung :
    FormalGroupHom (F.map (frobenius A p)) F :=
  (F.nsmulHom p).frobeniusFactor (p := p) (tangent_p_series_zero F p)

/-- The formal Verschiebung series on each successive coefficient Frobenius twist. -/
def verschiebungSeries (r : ℕ) : A⟦X⟧ :=
  (PowerSeries.map (iterateFrobenius A p r)) (formalVerschiebung F p).toPowerSeries

private theorem expand_formalVerschiebung :
    PowerSeries.expand p (Fact.out : p.Prime).ne_zero
      (formalVerschiebung F p).toPowerSeries = F.nsmulSeries p := by
  have h := congrArg FormalGroupHom.toPowerSeries
    ((F.nsmulHom p).frobeniusFactor_comp_frobeniusHom (p := p) (tangent_p_series_zero F p))
  simpa only [formalVerschiebung, FormalGroupHom.comp_toPowerSeries,
    FormalGroup.frobeniusHom_toPowerSeries, FormalGroup.nsmulHom_toPowerSeries,
    ← PowerSeries.expand_apply p (Fact.out : p.Prime).ne_zero] using h

/-- After applying relative Frobenius to the input, the step series is multiplication by
`p` on the corresponding twist. -/
theorem expand_verschiebungSeries (r : ℕ) :
    PowerSeries.expand p (Fact.out : p.Prime).ne_zero (verschiebungSeries F p r) =
      (F.map (iterateFrobenius A p r)).nsmulSeries p := by
  rw [verschiebungSeries, ← PowerSeries.map_expand, expand_formalVerschiebung,
    FormalGroup.map_nsmulSeries]

/-- Compared in the same coordinate, the twisted series is also the Frobenius factor of the
twisted formal group, by uniqueness of the factorization. -/
theorem verschiebungSeries_eq_formalVerschiebung (r : ℕ) :
    verschiebungSeries F p r =
      (formalVerschiebung (F.map (iterateFrobenius A p r)) p).toPowerSeries := by
  apply PowerSeries.expand_injective p (Fact.out : p.Prime).ne_zero
  rw [expand_verschiebungSeries, expand_formalVerschiebung]

theorem constantCoeff_verschiebungSeries (r : ℕ) :
    PowerSeries.constantCoeff (verschiebungSeries F p r) = 0 := by
  rw [verschiebungSeries_eq_formalVerschiebung]
  exact (formalVerschiebung (F.map (iterateFrobenius A p r)) p).zero_constantCoeff

theorem coeff_one_verschiebungSeries_zero :
    PowerSeries.coeff 1 (verschiebungSeries F p 0) = PowerSeries.coeff p (F.nsmulSeries p) := by
  have h := congrArg (PowerSeries.coeff (p * 1)) (expand_verschiebungSeries F p 0)
  rw [PowerSeries.coeff_expand_mul, mul_one, iterateFrobenius_zero, FormalGroup.map_id] at h
  exact h

variable [IsLocalRing A] [CharP (ResidueField A) p]

/-- The Verschiebung series at every twist reduces to order `p` when the reduction of the
formal group has height two. -/
theorem residue_order_verschiebungSeries (hF : (F.map (residue A)).height p = 2) (r : ℕ) :
    ((verschiebungSeries F p r).map (residue A)).order = (p : ℕ∞) := by
  have hF' := (FormalGroup.height_eq_natCast_iff (F.map (residue A)) (h := 2)).mp hF
  apply PowerSeries.order_eq_of_order_expand_eq p (Fact.out : p.Prime).ne_zero
  rw [← PowerSeries.map_expand, expand_verschiebungSeries, FormalGroup.map_nsmulSeries,
    FormalGroup.map_comp, RingHom.iterateFrobenius_comm,
    ← FormalGroup.map_comp F (residue A) (iterateFrobenius (ResidueField A) p r),
    ← FormalGroup.map_nsmulSeries]
  rw [PowerSeries.order_map_of_injective (iterateFrobenius (ResidueField A) p r).injective, hF',
    pow_two]

end Verschiebung

section Weierstrass

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] (W : WeierstrassCurve A)
  (p : ℕ) [Fact p.Prime] [CharP A p] [CharP (ResidueField A) p]
  [(W.map (residue A)).IsElliptic]

/-- At a supersingular reduction, a simple Hasse coefficient yields a totally ramified primitive
chart at every level. -/
theorem primitive_chart_of_supersingular
    (hs : (W.map (residue A)).IsSupersingular p)
    (hHasse : Irreducible
      (PowerSeries.coeff (p - 1) (WeierstrassCurve.formalGroup W).invariantDifferential))
    (r : ℕ) :
    Chart (primitive (verschiebungSeries (WeierstrassCurve.formalGroup W) p) r)
      ((p - 1) * p ^ r) := by
  let F := WeierstrassCurve.formalGroup W
  have hF : (F.map (residue A)).height p = 2 := by
    rw [← W.map_formalGroup (residue A)]
    exact ((W.map (residue A)).isSupersingular_iff_height_formalGroup_eq_two).mp hs
  refine primitive_chart (verschiebungSeries F p) (constantCoeff_verschiebungSeries F p)
    p (Fact.out : p.Prime).one_lt (residue_order_verschiebungSeries F p hF) ?_ r
  rwa [coeff_one_verschiebungSeries_zero, W.coeff_nsmulSeries_formalGroup_eq_coeff_invariantDifferential
    (Fact.out : p.Prime)]

end Weierstrass

end
end IgusaPrimitiveChart
