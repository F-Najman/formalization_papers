import IgusaPrimitiveChartComparison
import IgusaPrimitiveDivisor
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic

/-!
# Comparing the formal chart with the residual divisor

A formal point taking the full and smaller kernel divisors to their coordinate equations induces
a morphism from the Eisenstein chart to the residual divisor itself. The chosen affine coordinate
makes it a monomorphism. It is finite over the separated residual divisor, so it is a closed
immersion. Comparing the finite flat ranks then gives an isomorphism.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData
open scoped PowerSeries

namespace IgusaPrimitiveChart

noncomputable section

universe u

variable {A C : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing C]

/-- The ideal sheaf on an affine spectrum associated to a ring ideal. -/
abbrev idealOnSpec {R : Type u} [CommRing R] (I : Ideal R) :
    (Spec (.of R)).IdealSheafData :=
  ofIdealTop (I.map (Scheme.ΓSpecIso (.of R)).inv.hom)

private def readIdeal {R : Type u} [CommRing R] (I : (Spec (.of R)).IdealSheafData) :
    Ideal R :=
  (equivOfIsAffine I).map (Scheme.ΓSpecIso (.of R)).hom.hom

private theorem readIdeal_mul {R : Type u} [CommRing R]
    (I J : (Spec (.of R)).IdealSheafData) :
    readIdeal (I * J) = readIdeal I * readIdeal J := by
  simp only [readIdeal, map_mul, Ideal.map_mul]

private theorem readIdeal_idealOnSpec {R : Type u} [CommRing R] (I : Ideal R) :
    readIdeal (idealOnSpec I) = I := by
  change (equivOfIsAffine (equivOfIsAffine.symm
    (I.map (Scheme.ΓSpecIso (.of R)).inv.hom))).map
      (Scheme.ΓSpecIso (.of R)).hom.hom = I
  rw [OrderRingIso.apply_symm_apply, Ideal.map_map, ← CommRingCat.hom_comp,
    Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id]

private theorem readIdeal_injective {R : Type u} [CommRing R] :
    Function.Injective (readIdeal (R := R)) := by
  intro I J h
  have hc : ∀ L : Ideal Γ(Spec (.of R), ⊤),
      (L.map (Scheme.ΓSpecIso (.of R)).hom.hom).map (Scheme.ΓSpecIso (.of R)).inv.hom = L := by
    intro L
    rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id,
      CommRingCat.hom_id, Ideal.map_id]
  change Ideal.map (Scheme.ΓSpecIso (.of R)).hom.hom (equivOfIsAffine I) =
    Ideal.map (Scheme.ΓSpecIso (.of R)).hom.hom (equivOfIsAffine J) at h
  have h' : equivOfIsAffine I = equivOfIsAffine J := by
    simpa only [hc] using congrArg (Ideal.map (Scheme.ΓSpecIso (.of R)).inv.hom) h
  exact equivOfIsAffine.injective h'

omit [IsDiscreteValuationRing A] in
/-- The completed primitive equation is obtained from the two pullback equations by cancelling
the nonzero smaller equation. -/
theorem residual_comap_eq {X : Scheme.{u}} (D F T : X.IdealSheafData)
    (hprod : F = D * T) (q : Spec (.of A⟦X⟧) ⟶ X) {t g : A⟦X⟧} (ht : t ≠ 0)
    (hF : F.comap q = idealOnSpec (Ideal.span {t * g}))
    (hT : T.comap q = idealOnSpec (Ideal.span {t})) :
    D.comap q = idealOnSpec (Ideal.span {g}) := by
  have h := congrArg (fun I : X.IdealSheafData ↦ readIdeal (I.comap q)) hprod
  simp only [comap_mul, readIdeal_mul, hF, hT, readIdeal_idealOnSpec] at h
  apply readIdeal_injective
  rw [readIdeal_idealOnSpec]
  have hr : IsLeftRegular t := fun _ _ hab ↦ mul_left_cancel₀ ht hab
  rw [← Ideal.span_mul_colon_singleton hr g, h, mul_comm]
  exact Ideal.span_singleton_mul_colon_singleton hr _ |>.symm

/-- The displayed chart is the finite flat residual divisor once the two kernel equations and
the coordinate pullback have been identified. The isomorphism respects its inclusion in the
ambient curve. -/
theorem exists_residual_chart_iso {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (D F T : X.IdealSheafData) (hprod : F = D * T)
    [IsFinite (D.subschemeι ≫ f)] [Flat (D.subschemeι ≫ f)]
    (j : Spec (.of C) ⟶ X) [IsOpenImmersion j] (φ : C →+* A⟦X⟧)
    (hφ : (Spec.map (CommRingCat.ofHom φ) ≫ j) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap A A⟦X⟧)))
    {t g : A⟦X⟧} (ht : t ≠ 0)
    (hF : F.comap (Spec.map (CommRingCat.ofHom φ) ≫ j) =
      idealOnSpec (Ideal.span {t * g}))
    (hT : T.comap (Spec.map (CommRingCat.ofHom φ) ≫ j) = idealOnSpec (Ideal.span {t}))
    (c : C) (hcoord : φ c = PowerSeries.X) {d : ℕ} (H : Chart g d)
    (hrank : (D.subschemeι ≫ f).finrank (closedPoint A) = d) :
    ∃ e : Spec (.of (ChartRing g)) ≅ D.subscheme, e.hom ≫ D.subschemeι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g}))) ≫
        Spec.map (CommRingCat.ofHom φ) ≫ j := by
  let ψ : A⟦X⟧ →+* ChartRing g := Ideal.Quotient.mk (Ideal.span {g})
  let q := Spec.map (CommRingCat.ofHom φ) ≫ j
  let η := Spec.map (CommRingCat.ofHom ψ)
  have heq : D.comap q = idealOnSpec (Ideal.span {g}) :=
    residual_comap_eq D F T hprod q ht hF hT
  have hker : D ≤ (η ≫ q).ker := by
    rw [← map_bot]
    apply le_map_iff_comap_le.mpr
    rw [comap_comp, heq]
    apply le_map_iff_comap_le.mp
    rw [map_bot, Ideal.ofIdealTop_le_ker_Spec_map_iff]
    change Ideal.span {g} ≤ RingHom.ker (Ideal.Quotient.mk (Ideal.span {g}))
    rw [Ideal.mk_ker]
  let l := IsClosedImmersion.lift D.subschemeι (η ≫ q) ((ker_subschemeι D).symm ▸ hker)
  have hl : l ≫ D.subschemeι = η ≫ q := IsClosedImmersion.lift_fac _ _ _
  let b := D.subschemeι ≫ f
  obtain ⟨B, β, e, he, hfin, hflat⟩ := b.exists_iso_Spec_of_isFinite
  have hb : Flat b := ‹Flat (D.subschemeι ≫ f)›
  let : Algebra A B := β.hom.toAlgebra
  have : Module.Finite A B := RingHom.finite_algebraMap.mp hfin
  have : Module.Flat A B := RingHom.flat_algebraMap_iff.mp (hflat hb)
  have : Module.Free A B := Module.free_of_flat_of_isLocalRing
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
    (IsFinite.SpecMap_iff _).mpr hfin
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
    Flat.SpecMap_iff.mpr (hflat hb)
  have hr : Module.finrank A B = d := by
    have e' : b = e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) := he.symm
    have h' : b.finrank (closedPoint A) = Module.finrank A B := by
      rw [e', Scheme.Hom.finrank_comp_left_of_isIso, Scheme.Hom.finrank_SpecMap_algebraMap,
        Module.rankAtStalk_eq_finrank_of_free]
      rfl
    exact h'.symm.trans hrank
  obtain ⟨ρ, hρ⟩ := Spec.homEquiv.symm.surjective (l ≫ e.hom)
  rw [Spec.homEquiv_symm_apply] at hρ
  have hw : β ≫ ρ = CommRingCat.ofHom (algebraMap A (ChartRing g)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hρ, Category.assoc, he, ← Category.assoc, hl, Category.assoc]
    rw [hφ, ← Spec.map_comp]
    rfl
  let ρ' : B →ₐ[A] ChartRing g :=
    ⟨ρ.hom, fun a ↦ congrArg (fun m : CommRingCat.of A ⟶ CommRingCat.of (ChartRing g) ↦ m a) hw⟩
  obtain ⟨βC, hβC⟩ := Spec.homEquiv.symm.surjective (j ≫ f)
  rw [Spec.homEquiv_symm_apply] at hβC
  let : Algebra A C := βC.hom.toAlgebra
  have hC : βC ≫ CommRingCat.ofHom (ψ.comp φ) =
      CommRingCat.ofHom (algebraMap A (ChartRing g)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hβC, CommRingCat.ofHom_comp, Spec.map_comp,
      Category.assoc, ← Category.assoc (Spec.map (CommRingCat.ofHom φ)), hφ, ← Spec.map_comp]
    rfl
  let γ : C →ₐ[A] ChartRing g := ⟨ψ.comp φ, fun a ↦ congrArg
    (fun m : CommRingCat.of A ⟶ CommRingCat.of (ChartRing g) ↦ m a) hC⟩
  have hgen : coordinate g ∈ γ.range := ⟨c, congrArg ψ hcoord⟩
  have hsurj : Function.Surjective γ :=
    (AlgHom.range_eq_top (f := γ)).mp (top_le_iff.mp
      (H.generated ▸ Algebra.adjoin_le (S := γ.range) (Set.singleton_subset_iff.mpr hgen)))
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (ψ.comp φ))) :=
    IsClosedImmersion.spec_of_surjective _ hsurj
  have hchart : η ≫ q = Spec.map (CommRingCat.ofHom (ψ.comp φ)) ≫ j := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  have : Mono (l ≫ D.subschemeι) := by
    rw [hl, hchart]
    infer_instance
  have : Mono l := mono_of_mono l D.subschemeι
  have hbase : l ≫ b = Spec.map (CommRingCat.ofHom (algebraMap A (ChartRing g))) := by
    rw [← he, ← Category.assoc, ← hρ, ← Spec.map_comp, hw]
  have : Module.Finite A (ChartRing g) := H.finite
  have : Module.Free A (ChartRing g) := H.free
  have : IsFinite (l ≫ b) := by
    rw [hbase]
    exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsFinite l := IsFinite.of_comp l b
  have : IsClosedImmersion l := (IsClosedImmersion.iff_isFinite_and_mono l).mpr
    ⟨inferInstance, inferInstance⟩
  have : IsClosedImmersion (Spec.map ρ) := by
    rw [hρ]
    exact (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨inferInstance, inferInstance⟩
  have happ := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map ρ)).2
  have hρsurj : Function.Surjective ρ := by
    have hcomp : Function.Surjective ((Spec.map ρ).appTop ≫ (Scheme.ΓSpecIso _).hom) :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (ChartRing g))).hom).surjective.comp
        happ
    rw [Scheme.ΓSpecIso_naturality] at hcomp
    change Function.Surjective (fun a ↦ ρ ((Scheme.ΓSpecIso B).hom a)) at hcomp
    exact hcomp.of_comp
  have hrho : IsIso ρ := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact OrzechProperty.bijective_of_surjective_of_finrank_le ρ'.toLinearMap hρsurj
      (by rw [hr, H.rank_eq])
  have hl' : IsIso (l ≫ e.hom) := hρ ▸ inferInstanceAs (IsIso (Spec.map ρ))
  have hliso : IsIso l := IsIso.of_isIso_comp_right l e.hom
  exact ⟨asIso l, hl⟩

/-- The actual residual Igusa divisor is isomorphic to the primitive chart when its two
Verschiebung kernels have the displayed formal equations. The affine chart in
the upper twist identifies the chosen formal coordinate. -/
theorem exists_igusa_residual_chart_iso
    [IsAdicComplete (maximalIdeal A) A] (E : EllipticCurveGeom (Spec (.of A)))
    (p : ℕ) [Fact p.Prime] (hA : (p : Γ(Spec (.of A), ⊤)) = 0)
    (V : ℕ → A⟦X⟧) (hV : ∀ i, PowerSeries.constantCoeff (V i) = 0)
    (hres : ∀ i, ((V i).map (residue A)).order = (p : ℕ∞))
    (hHasse : Irreducible (PowerSeries.coeff 1 (V 0))) (r : ℕ)
    (j : Spec (.of C) ⟶ (IgusaOrdinaryScheme.twist E p hA (r + 1)).carrier)
    [IsOpenImmersion j] (φ : C →+* A⟦X⟧)
    (hφ : (Spec.map (CommRingCat.ofHom φ) ≫ j) ≫
        (IgusaOrdinaryScheme.twist E p hA (r + 1)).structureMap =
      Spec.map (CommRingCat.ofHom (algebraMap A A⟦X⟧)))
    (hF : (IgusaPrimitiveDivisor.fullIdeal E p hA r).comap (Spec.map (CommRingCat.ofHom φ) ≫ j) =
      idealOnSpec (Ideal.span {(V 0).subst (tail V r)}))
    (hT : (IgusaPrimitiveDivisor.smallerIdeal E p hA r).comap
        (Spec.map (CommRingCat.ofHom φ) ≫ j) =
      idealOnSpec (Ideal.span {tail V r}))
    (c : C) (hcoord : φ c = PowerSeries.X) :
    ∃ e : Spec (.of (ChartRing (primitive V r))) ≅
        (IgusaPrimitiveDivisor.primitiveIdeal E p hA r).subscheme,
      e.hom ≫ (IgusaPrimitiveDivisor.primitiveIdeal E p hA r).subschemeι =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {primitive V r}))) ≫
          Spec.map (CommRingCat.ofHom φ) ≫ j := by
  obtain ⟨hfin, hflat⟩ := IgusaPrimitiveDivisor.finite_flat E p hA r
  have ht : tail V r ≠ 0 := by
    intro ht
    have hord := residue_order_tail V hV p hres r
    rw [ht, map_zero, PowerSeries.order_zero] at hord
    exact ENat.natCast_ne_top _ hord.symm
  have hchart := primitive_chart V hV p (Fact.out : p.Prime).one_lt hres hHasse r
  rw [kernel_eq_tail_mul_primitive V hV] at hF
  apply exists_residual_chart_iso _ _ _ _ (IgusaPrimitiveDivisor.fullIdeal_eq_product E p hA r)
    j φ hφ ht hF hT c hcoord hchart
  change (IgusaPrimitiveDivisor.structureMap E p hA r).finrank (closedPoint A) = _
  calc
    _ = (p ^ (r + 1)).totient := IgusaPrimitiveDivisor.finrank E p hA r (closedPoint A)
    _ = _ := by rw [Nat.totient_prime_pow_succ (Fact.out : p.Prime), Nat.mul_comm]

end
end IgusaPrimitiveChart
