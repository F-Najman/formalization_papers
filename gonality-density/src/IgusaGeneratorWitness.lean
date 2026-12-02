import IgusaIntegralCover

/-! # The ordinary generator open meets every transverse primitive chart -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData IgusaPrimitiveChart IgusaPrimitiveDivisor
open scoped PowerSeries
namespace IgusaGeneratorWitness
noncomputable section
universe u

/-- At the generic point of the primitive chart, the tail Verschiebung is nonzero.
Indeed its vanishing would force the Hasse coefficient to vanish there. -/
theorem tail_nonzero {A : Type u} [CommRing A] [IsDomain A]
    (V : ℕ → A⟦X⟧) (hV : ∀ i, PowerSeries.constantCoeff (V i) = 0)
    (n d : ℕ) (H : Chart (primitive V n) d) (hc : PowerSeries.coeff 1 (V 0) ≠ 0) :
    Ideal.Quotient.mk (Ideal.span {primitive V n}) (tail V n) ≠ 0 := by
  let B := ChartRing (primitive V n)
  have := H.domain
  have := H.free
  let q := Ideal.Quotient.mk (Ideal.span {primitive V n})
  let s := PowerSeries.substAlgHom (R := A) (PowerSeries.HasSubst.of_constantCoeff_zero'
    (constantCoeff_tail V hV n))
  let D := divideCoordinate (V 0)
  have hD : PowerSeries.constantCoeff D = PowerSeries.coeff 1 (V 0) := by
    dsimp only [D]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, divideCoordinate, PowerSeries.coeff_mk, zero_add]
  have hX : s PowerSeries.X = tail V n := by
    simp only [s, PowerSeries.coe_substAlgHom]
    exact PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_tail V hV n))
  have h0 : q (s D) = 0 := by
    simp only [s, PowerSeries.coe_substAlgHom]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (primitive V n))
  intro h
  have hh := congrArg (fun z => q (s z)) D.eq_X_mul_shift_add_const
  rw [h0, map_add, map_mul, map_add, map_mul, hX, h, zero_mul, zero_add] at hh
  have : algebraMap A B (PowerSeries.constantCoeff D) = 0 := by
    rw [IsScalarTower.algebraMap_apply A A⟦X⟧ B, PowerSeries.algebraMap_eq]
    change q (PowerSeries.C (PowerSeries.constantCoeff D)) = 0
    have hsC : s (PowerSeries.C (PowerSeries.constantCoeff D)) = PowerSeries.C (PowerSeries.constantCoeff D) :=
      s.commutes _
    rw [hsC] at hh
    exact hh.symm
  exact hc (hD ▸ FaithfulSMul.algebraMap_injective A B (this.trans (map_zero _).symm))

private theorem ideal_support {R : Type u} [CommRing R] (I : Ideal R) (x : Spec (.of R)) :
    x ∈ (idealOnSpec I).support ↔ I ≤ (show PrimeSpectrum R from x).asIdeal := by
  change x ∈ ((idealOnSpec I).support : Set (Spec (.of R))) ↔ _
  rw [idealOnSpec, coe_support_ofIdealTop, Spec_zeroLocus, ← Ideal.coe_comap,
    Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso _)]
  rfl

private theorem comap_mem {X Y : Scheme.{u}} (J : Y.IdealSheafData) (f : X ⟶ Y)
    (x : X) : x ∈ (J.comap f).support ↔ f x ∈ J.support := by
  rw [support_comap]
  rfl

open IgusaOrdinaryScheme
variable {S : Scheme.{u}} (E : EllipticCurveGeom S) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- A point of the full kernel away from the support of the smaller kernel is a generator. -/
theorem nonempty_of_support (n : ℕ) (x : (twist E p hS (n+1)).carrier)
    (hf : x ∈ (fullIdeal E p hS n).support) (hs : x ∉ (smallerIdeal E p hS n).support) :
    Nonempty (generators E p hS n) := by
  let f := (kernel.ι (iterate E p hS (n+1)).hom).hom.hom.left
  let t := (kernel.ι (IgusaOrdinaryScheme.tail E p hS n).hom).hom.hom.left
  let i := (smallerInclusion E p hS n).hom.hom.left
  have : IsClosedImmersion f := MorphismProperty.of_isPullback
    (GroupScheme.isPullback_kernel_left (iterate E p hS (n+1)).hom).flip E.isClosedImmersion_zero
  have htf : i ≫ f = t := by
    have H : smallerInclusion E p hS n ≫ kernel.ι (iterate E p hS (n+1)).hom =
      kernel.ι (IgusaOrdinaryScheme.tail E p hS n).hom := by simp [smallerInclusion]
    exact congrArg (fun m => m.hom.hom.left) H
  have hfr : Set.range f = (f.ker.support : Set _) := by
    rw [Scheme.Hom.support_ker, f.isClosedMap.isClosed_range.closure_eq]
  obtain ⟨z,rfl⟩ := hfr.symm ▸ (show x ∈ (f.ker.support : Set (twist E p hS (n+1)).toCommGrp.toGrp.toMon.X.left) from hf)
  refine ⟨⟨z, ?_⟩⟩
  rintro ⟨w,rfl⟩
  apply hs
  change (i ≫ f) w ∈ t.ker.support
  rw [htf]
  exact t.range_subset_ker_support ⟨w,rfl⟩

/-- One transverse supersingular comparison produces points of the generator open
at every positive level, including in characteristics two and three. -/
theorem nonempty_of_transverse {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharP A p] [CharP (IsLocalRing.ResidueField A) p]
    (g : Spec (.of A) ⟶ S) (W : WeierstrassCurve A) [W.IsElliptic]
    (P : FamilyPullback W.toEllipticCurveGeom E g) (hs : (W.map (IsLocalRing.residue A)).IsSupersingular p)
    (hc : Irreducible (PowerSeries.coeff (p-1) W.formalGroup.invariantDifferential)) (n : ℕ) :
    Nonempty (generators E p hS n) := by
  let V := verschiebungSeries W.formalGroup p
  let G := primitive V n
  let q := Ideal.Quotient.mk (Ideal.span {G})
  have H := primitive_chart_of_supersingular W p hs hc n
  have := H.domain
  let x : Spec (.of A⟦X⟧) := (⟨RingHom.ker q, RingHom.ker_isPrime q⟩ : PrimeSpectrum A⟦X⟧)
  let hA := Scheme.natCast_eq_zero_of_hom g hS
  let M := IgusaResidualDisc.pointedModel W
  let m := (models p hA M (n+1)).point
  let j := (P.tower p hS (n+1)).proj
  have hV := constantCoeff_verschiebungSeries W.formalGroup p
  have hc' : PowerSeries.coeff 1 (V 0) ≠ 0 := by
    dsimp only [V]
    rw [coeff_one_verschiebungSeries_zero,
      W.coeff_nsmulSeries_formalGroup_eq_coeff_invariantDifferential (Fact.out : p.Prime)]
    exact hc.ne_zero
  apply nonempty_of_support E p hS n (j (m x))
  · rw [← comap_mem, P.fullIdeal_comap p hS n, ← comap_mem _ m x, fullIdeal_comap_point p hA M n, ideal_support]
    rw [Ideal.span_singleton_le_iff_mem]
    change q ((V 0).subst (IgusaPrimitiveChart.tail V n)) = 0
    rw [kernel_eq_tail_mul_primitive V hV n, map_mul,
      show q (primitive V n) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), mul_zero]
  · rw [← comap_mem, P.smallerIdeal_comap p hS n, ← comap_mem _ m x, smallerIdeal_comap_point p hA M n, ideal_support]
    rw [Ideal.span_singleton_le_iff_mem]
    exact tail_nonzero V hV n _ H hc'

end
end IgusaGeneratorWitness
