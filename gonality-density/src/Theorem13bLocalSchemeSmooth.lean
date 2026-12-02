import Theorem13bLocalAffineSmooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-! # The complete local disk at a rational special point of a smooth relative curve -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IsLocalRing PowerSeries Opposite
open scoped PowerSeries
namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe u

/-- At a residue-rational point of the closed fibre of a smooth relative curve,
the completed structure stalk is a one-variable power series ring over the
completed DVR. The comparison preserves the original DVR's coefficient map. -/
theorem exists_equiv_completion_of_smooth_rational_point {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))]
    (x : X) (hx : IsClosed ({x} : Set X))
    (hxb : (X ↘ Spec (.of R)) x = closedPoint R)
    (hs : Function.Surjective (algebraMap R (X.residueField x))) :
    let B := X.presheaf.stalk x
    ∃ e : (AdicCompletion (maximalIdeal R) R)⟦X⟧ ≃+* AdicCompletion (maximalIdeal B) B,
      ∀ a : R, e (C (AdicCompletion.of (maximalIdeal R) R a)) =
        AdicCompletion.of (maximalIdeal B) B (algebraMap R B a) := by
  let f := X ↘ Spec (.of R)
  obtain ⟨U, hxU, hU⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension_appLE_top f 1 x
  let A := Γ(X, U.val)
  let B := X.presheaf.stalk x
  let a : R →+* A := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom
  have ha : a.IsStandardSmoothOfRelativeDimension 1 := by
    change ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.IsStandardSmoothOfRelativeDimension 1
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
    exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)).right _
      (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv hU
  let : Algebra R A := a.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 R A := ha.toAlgebra
  let y : U.val := ⟨x, hxU⟩
  let P := (U.property.primeIdealOf y).asIdeal
  have : P.IsMaximal := U.property.primeIdealOf_isMaximal_of_isClosed y hx
  let : Algebra A B := TopCat.Presheaf.algebra_section_stalk X.presheaf y
  have : IsScalarTower R A B := Scheme.isScalarTower_base_section_stalk R X y
  have : IsLocalization.AtPrime B P := by
    change IsLocalization.AtPrime (X.presheaf.stalk (y : X)) (U.property.primeIdealOf y).asIdeal
    exact U.property.isLocalization_stalk y
  have hbase : (maximalIdeal B).comap (algebraMap R B) = maximalIdeal R := by
    change (Spec.algebraMap R B (closedPoint B)).asIdeal = (closedPoint R).asIdeal
    rw [Spec.algebraMap, ← Scheme.fromSpecStalk_comp_over R X x, Scheme.Hom.comp_apply]
    change (f ((X.fromSpecStalk x) (closedPoint (X.presheaf.stalk x)))).asIdeal = _
    rw [Scheme.fromSpecStalk_closedPoint, hxb]
  have hP : P.comap (algebraMap R A) = maximalIdeal R := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal B P, Ideal.under_def, Ideal.comap_comap,
      ← IsScalarTower.algebraMap_eq R A B]
    exact hbase
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨t₀, ht₀, hd₀⟩ := exists_parameter_of_affine_standardSmooth P hP hr
  let e := IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) B
  have hcoeff (r : R) : e (algebraMap R (Localization.AtPrime P) r) = algebraMap R B r := by
    rw [IsScalarTower.algebraMap_apply R A (Localization.AtPrime P), e.commutes,
      IsScalarTower.algebraMap_apply R A B]
  have ht : maximalIdeal B = Ideal.span {algebraMap R B r, e t₀} := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective e.toRingEquiv.toRingHom e.surjective,
      ht₀, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    change Ideal.span {e (algebraMap R (Localization.AtPrime P) r), e t₀} = _
    rw [hcoeff]
  have hd : 2 ≤ ringKrullDim B := e.toRingEquiv.ringKrullDim ▸ hd₀
  have : Algebra.IsStandardSmooth R A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing P.primeCompl B ‹_›
  obtain ⟨w, hw, _⟩ := exists_equiv_completion_of_rational_parameter hs hr (e t₀) ht hd
  exact ⟨w, hw⟩


/-- The completed localization at a closed residue-rational point of a smooth
affine relative curve is the coefficient-compatible one-variable disk. -/
theorem exists_equiv_completion_of_smooth_spec_maximal {R A : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing A] [Algebra R A]
    [SmoothOfRelativeDimension 1 (Spec.algebraMap R A)] (P : Ideal A) [P.IsMaximal]
    (hP : P.comap (algebraMap R A) = maximalIdeal R)
    (hs : Function.Surjective
      ((residue (Localization.AtPrime P)).comp (algebraMap R (Localization.AtPrime P)))) :
    let B := Localization.AtPrime P
    ∃ e : (AdicCompletion (maximalIdeal R) R)⟦X⟧ ≃+* AdicCompletion (maximalIdeal B) B,
      ∀ a : R, e (C (AdicCompletion.of (maximalIdeal R) R a)) =
        AdicCompletion.of (maximalIdeal B) B (algebraMap R B a) := by
  let X := Spec (.of A)
  let f := Spec.algebraMap R A
  let : X.Over (Spec (.of R)) := ⟨f⟩
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of R)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Spec.algebraMap R A))
  let x : X := ⟨P, inferInstance⟩
  let B := Localization.AtPrime P
  let S := X.presheaf.stalk x
  let e := (Spec.stalkIso (.of A) x).commRingCatIsoToRingEquiv
  have he (r : R) : e (algebraMap R S r) = algebraMap R B r := by
    rw [Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply]
    change ((X.presheaf.germ ⊤ x trivial) ≫ (Spec.stalkIso (.of A) x).hom)
      (Scheme.Modules.baseRingToGlobalSections R X r) = _
    rw [Spec.germ_stalkMapIso_hom, CommRingCat.comp_apply,
      Scheme.Modules.baseRingToGlobalSections_apply]
    have h : ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) ≫ (Scheme.ΓSpecIso (.of A)).hom =
        CommRingCat.ofHom (algebraMap R A) := by
      rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    have hh := congrArg (fun t : CommRingCat.of R ⟶ CommRingCat.of A ↦ t.hom r) h
    change (Scheme.ΓSpecIso (.of A)).hom (f.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) =
      algebraMap R A r at hh
    change algebraMap A B ((Scheme.ΓSpecIso (.of A)).hom
      (f.appTop ((Scheme.ΓSpecIso (.of R)).inv r))) = algebraMap R B r
    rw [hh, IsScalarTower.algebraMap_apply R A B]
  have hmap : (maximalIdeal S).map e.toRingHom = maximalIdeal B :=
    IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective
  let k := Ideal.quotientEquiv (maximalIdeal S) (maximalIdeal B) e hmap.symm
  have hk (r : R) : k (algebraMap R (X.residueField x) r) = residue B (algebraMap R B r) := by
    change k (Ideal.Quotient.mk _ (algebraMap R S r)) = _
    rw [Ideal.quotientEquiv_mk, he]
    rfl
  have hsurj : Function.Surjective (algebraMap R (X.residueField x)) := by
    intro y
    obtain ⟨r, hr⟩ := hs (k y)
    exact ⟨r, k.injective ((hk r).trans hr)⟩
  have hx : IsClosed ({x} : Set X) := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr ‹_›
  have hxb : f x = closedPoint R := PrimeSpectrum.ext hP
  obtain ⟨w, hw⟩ := exists_equiv_completion_of_smooth_rational_point X x hx hxb hsurj
  let eR : S ≃ₐ[R] B := { e with commutes' := he }
  let w' := AdicCompletion.congrₐ eR hmap
  refine ⟨w.trans w'.toRingEquiv, fun r ↦ ?_⟩
  change w' (w (C (AdicCompletion.of _ _ r))) = _
  rw [hw]
  change AdicCompletion.congrₐ eR hmap
    (AdicCompletion.of (maximalIdeal S) S (algebraMap R S r)) =
      AdicCompletion.of (maximalIdeal B) B (algebraMap R B r)
  rw [AdicCompletion.congrₐ_of, eR.commutes]

#print axioms exists_equiv_completion_of_smooth_rational_point
#print axioms exists_equiv_completion_of_smooth_spec_maximal
end
end Theorem13
