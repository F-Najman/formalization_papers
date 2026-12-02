import Theorem11PencilClosedFiber
import DensityHorizontalCartierSelection
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant
import TauCeti.AlgebraicGeometry.Fibers

/-! # Closures of generic-fibre points on a smooth proper DVR model -/

open AlgebraicGeometry CategoryTheory Limits Order
open TauCeti TauCeti.AlgebraicGeometry Scheme.IdealSheafData

namespace Theorem11
noncomputable section
universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] [SmoothOfRelativeDimension 1 f]

include f in
/-- The good reduction model is a regular scheme of dimension at most two. -/
theorem regular_surface_of_goodModel :
    IsRegular X ∧ topologicalKrullDim X ≤ 2 := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsNoetherian X := isNoetherian_of_finiteType f
  refine ⟨IsRegular.of_smooth f, ?_⟩
  have h := topologicalKrullDim_le_add_of_relativeDimensionLE (d := 1) f
  simpa only [topologicalKrullDim_Spec, IsDiscreteValuationRing.ringKrullDim_eq_one,
    Nat.cast_one, one_add_one_eq_two] using h

/-- The reduced closure of each closed point of the generic fibre is an effective
Cartier divisor on the whole model. -/
theorem genericPointClosure_isEffectiveCartier (K : Type u) [Field K] [Algebra R K]
    [IsFractionRing R K] (z : (pullback f (Spec.algebraMap R K) : Scheme.{u})) (hz : IsClosed {z}) :
    (vanishingIdeal ⟨closure {pullback.fst f (Spec.algebraMap R K) z}, isClosed_closure⟩).IsEffectiveCartier := by
  have ⟨hreg, hdim⟩ := regular_surface_of_goodModel f
  have : IsOpenImmersion (pullback.fst f (Spec.algebraMap R K)) :=
    isOpenImmersion_genericFiberι R K f
  apply isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular
    (fun x ↦ WithBot.coe_le_coe.mp ((coheight_le_topologicalKrullDim x).trans hdim))
  rw [coheight_eq_of_isOpenImmersion (pullback.fst f (Spec.algebraMap R K))]
  exact coheight_eq_of_isClosed_of_smoothOfRelativeDimension
    (pullback.snd f (Spec.algebraMap R K)) hz


/-- The horizontal closure is finite and dominates the DVR. -/
theorem genericPointClosure_finite_dominant (K : Type u) [Field K] [Algebra R K]
    [IsFractionRing R K] (z : (pullback f (Spec.algebraMap R K) : Scheme.{u}))
    (hz : IsClosed {z}) :
    let I := vanishingIdeal ⟨closure {pullback.fst f (Spec.algebraMap R K) z}, isClosed_closure⟩
    IsFinite (I.subschemeι ≫ f) ∧ IsDominant (I.subschemeι ≫ f) := by
  let η := pullback.fst f (Spec.algebraMap R K) z
  let I := vanishingIdeal ⟨closure {η}, isClosed_closure⟩
  let a := I.subschemeι ≫ f
  have : IsNoetherian X := isNoetherian_of_finiteType f
  have : IsNoetherian I.subscheme := isNoetherian_of_finiteType I.subschemeι
  have : IsOpenImmersion (pullback.fst f (Spec.algebraMap R K)) := isOpenImmersion_genericFiberι R K f
  have hη : coheight η = 1 := (coheight_eq_of_isOpenImmersion (pullback.fst f (Spec.algebraMap R K))).trans
    (coheight_eq_of_isClosed_of_smoothOfRelativeDimension (pullback.snd f (Spec.algebraMap R K)) hz)
  have hdim : topologicalKrullDim I.subscheme ≤ 1 := by
    rw [← topologicalKrullDim_range_of_isPreimmersion I.subschemeι, range_subschemeι,
      coe_support_vanishingIdeal]
    refine topologicalKrullDim_closure_singleton_le_of_not_isMax (d := 1) ?_ (coheight_ne_zero.mp (by simp [hη]))
    exact fun x ↦ WithBot.coe_le_coe.mp ((coheight_le_topologicalKrullDim x).trans (regular_surface_of_goodModel f).2)
  have hgen : a (genericPoint I.subscheme) = genericPoint (Spec (.of R)) := by
    change f (I.subschemeι _) = _
    rw [subschemeι_genericPoint_vanishingIdeal_closure_singleton]
    have h := Set.mem_range_self (f := genericFiberι R K f) z
    rwa [range_genericFiberι] at h
  have hdom : IsDominant a := isDominant_iff_genericPoint_eq.mpr hgen
  refine ⟨?_, hdom⟩
  change IsFinite a
  have : IsProper a := inferInstanceAs (IsProper (I.subschemeι ≫ f))
  have : IsProper (a ≫ 𝟙 _) := by simpa
  apply GonalityDensity.isFinite_of_quasiFiniteAt_localClosedFibre a (𝟙 _)
  intro x hx
  change a x = IsLocalRing.closedPoint R at hx
  have hfinite : (a ⁻¹' {a x}).Finite := by
    rw [hx]
    apply Scheme.finite_of_isClosed_of_genericPoint_notMem hdim
      ((IsLocalRing.isClosed_singleton_closedPoint R).preimage a.continuous)
    change a (genericPoint I.subscheme) ≠ IsLocalRing.closedPoint R
    rw [hgen, genericPoint_eq_bot_of_affine]
    exact fun H ↦ IsDiscreteValuationRing.not_a_field R (congrArg PrimeSpectrum.asIdeal H).symm
  have : Finite (a.fiber (a x)) := (a.fiberHomeo (a x)).finite_iff.mpr hfinite
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)


/-- Every good model has a finite surjective relative effective Cartier divisor,
obtained by taking the closure of a closed point of its generic fibre. -/
theorem exists_finite_relativeEffectiveCartier [GeometricallyIntegral f] :
    ∃ I : X.IdealSheafData, I.IsRelativeEffectiveCartier f ∧
      IsFinite (I.subschemeι ≫ f) ∧ Surjective (I.subschemeι ≫ f) := by
  let K := FractionRing R
  let g := Spec.algebraMap R K
  let c := pullback.snd f g
  have : IsIntegral (pullback f g) := GeometricallyIntegral.isIntegral_of_subsingleton c
  have : CompactSpace (pullback f g : Scheme.{u}) := QuasiCompact.compactSpace_of_compactSpace c
  obtain ⟨z, _, hz⟩ := (isClosed_univ : IsClosed (Set.univ : Set (pullback f g : Scheme.{u}))).exists_closed_singleton Set.univ_nonempty
  let I := vanishingIdeal ⟨closure {pullback.fst f g z}, isClosed_closure⟩
  let a := I.subschemeι ≫ f
  obtain ⟨hfin, hdom⟩ := genericPointClosure_finite_dominant f K z hz
  have : IsFinite a := hfin
  have : IsDominant a := hdom
  have hy : ∀ y : Spec (.of R), ValuationRing ((Spec (.of R)).presheaf.stalk y) := fun y ↦
    IsRegularLocalRing.valuationRing_of_ringKrullDim_le_one <| by
      rw [ringKrullDim_stalk_eq_coheight]
      exact (coheight_le_topologicalKrullDim y).trans (by rw [topologicalKrullDim_Spec]; exact (IsDiscreteValuationRing.ringKrullDim_eq_one R).le)
  exact ⟨I, ⟨genericPointClosure_isEffectiveCartier f K z hz, a.flat_of_isDominant_of_valuationRing⟩,
    hfin, surjective_of_isDominant_of_isClosed_range a a.isClosedMap.isClosed_range⟩

#print axioms exists_finite_relativeEffectiveCartier
#print axioms genericPointClosure_finite_dominant
#print axioms regular_surface_of_goodModel
#print axioms genericPointClosure_isEffectiveCartier

end
end Theorem11
