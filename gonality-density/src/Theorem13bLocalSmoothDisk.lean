import Theorem13bLocalEvaluation
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing

/-! # A parameter criterion for the complete local ring of a smooth curve -/

open PowerSeries IsLocalRing
open scoped PowerSeries
namespace Theorem13
noncomputable section

/-- A complete local ring of dimension at least two with one relative parameter
over a complete DVR is its formal power series disk, if the residue fields
coincide and the uniformizer and parameter generate the maximal ideal. -/
theorem exists_equiv_complete_local_of_parameter {R A : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [CommRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    (s : R →+* A) (hs : Function.Surjective ((residue A).comp s))
    {r : R} (hr : Irreducible r) (t : A)
    (ht : maximalIdeal A = Ideal.span {s r, t}) (hd : 2 ≤ ringKrullDim A) :
    ∃ e : R⟦X⟧ ≃+* A, (∀ a, e (C a) = s a) ∧ e X = t := by
  have htI : t ∈ maximalIdeal A := by
    rw [ht]
    exact Ideal.subset_span (by simp)
  obtain ⟨f, hfC, hfX⟩ := exists_powerSeriesHom_adic (maximalIdeal A) s t htI
  have hmap : (maximalIdeal R⟦X⟧).map f = maximalIdeal A := by
    rw [TauCeti.PowerSeries.maximalIdeal_eq_span_C_X hr, Ideal.map_span,
      Set.image_insert_eq, Set.image_singleton, hfX, show f (C r) = s r from RingHom.congr_fun hfC r, ht]
  have hsurj : Function.Surjective f := by
    have : IsHausdorff ((maximalIdeal R⟦X⟧).map f) A := hmap.symm ▸ inferInstance
    apply surjective_of_mk_map_comp_surjective (I := maximalIdeal R⟦X⟧)
    rw [hmap]
    intro a
    obtain ⟨b, hb⟩ := hs a
    exact ⟨C b, by
      change residue A (f (C b)) = a
      rw [show f (C b) = s b from RingHom.congr_fun hfC b]
      exact hb⟩
  have hd' : ringKrullDim R⟦X⟧ ≤ ringKrullDim A := by
    rwa [TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing]
  have hinj := (RingHom.injective_iff_ringKrullDim_le_of_surjective f hsurj).mpr hd'
  exact ⟨RingEquiv.ofBijective f ⟨hinj, hsurj⟩, fun a ↦ RingHom.congr_fun hfC a, hfX⟩


/-- A nonzero principal element whose quotient is a DVR extends to a two-element
generating set for the maximal ideal and gives a lower bound of two on dimension. -/
theorem exists_parameter_and_dim_of_closed_dvr {A : Type*}
    [CommRing A] [IsDomain A] [IsLocalRing A] (p : A) (hp : p ≠ 0)
    [IsDomain (A ⧸ Ideal.span {p})] [IsDiscreteValuationRing (A ⧸ Ideal.span {p})] :
    ∃ t : A, maximalIdeal A = Ideal.span {p, t} ∧ 2 ≤ ringKrullDim A := by
  let I : Ideal A := Ideal.span {p}
  let Q := A ⧸ I
  let q := Ideal.Quotient.mk I
  have hI : I ≤ maximalIdeal A := IsLocalRing.le_maximalIdeal
    (Ideal.Quotient.nontrivial_iff.mp (inferInstance : Nontrivial Q))
  obtain ⟨z, hz⟩ := IsDiscreteValuationRing.exists_irreducible Q
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective z
  have himage : (maximalIdeal A).map q = (Ideal.span {p, t}).map q := by
    rw [IsLocalRing.map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective, hz.maximalIdeal_eq,
      Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    have hq : q (p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [hq]
    change Ideal.span {z} = Ideal.span {0, q t}
    rw [ht, Ideal.span_insert_zero]
  have hmax := congrArg (Ideal.comap q) himage
  have hI' : I ≤ Ideal.span {p, t} := by
    change Ideal.span {p} ≤ Ideal.span {p, t}
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (by simp)
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    show Ideal.comap (Ideal.Quotient.mk I) ⊥ = I from Ideal.mk_ker,
    sup_eq_left.mpr hI, sup_eq_left.mpr hI'] at hmax
  have hlt : (⊥ : Ideal A) < I :=
    bot_lt_iff_ne_bot.mpr (Ideal.span_singleton_eq_bot.not.mpr hp)
  have hd := TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt
  rw [show ringKrullDim (A ⧸ I) = 1 from IsDiscreteValuationRing.ringKrullDim_eq_one Q,
    (RingEquiv.quotientBot A).ringKrullDim] at hd
  exact ⟨t, hmax, hd⟩

/-- A local complete domain over a complete DVR is its formal power series disk
if its residue field is the same and its closed fibre is a discrete valuation ring. -/
theorem exists_equiv_complete_local_of_closed_dvr {R A : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [CommRing A] [IsDomain A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    (s : R →+* A) (hs : Function.Surjective ((residue A).comp s))
    {r : R} (hr : Irreducible r) (hsr : s r ≠ 0)
    [IsDomain (A ⧸ Ideal.span {s r})] [IsDiscreteValuationRing (A ⧸ Ideal.span {s r})] :
    ∃ e : R⟦X⟧ ≃+* A, ∀ a, e (C a) = s a := by
  obtain ⟨t, ht, hd⟩ := exists_parameter_and_dim_of_closed_dvr (s r) hsr
  obtain ⟨e, he, _⟩ := exists_equiv_complete_local_of_parameter s hs hr t ht hd
  exact ⟨e, he⟩

/-- Completion of a local curve chart at a rational point over a DVR is the
one-variable disk over the completed base, once a relative parameter is chosen. -/
theorem exists_equiv_completion_of_rational_parameter {R A : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [Algebra R A]
    (hs : Function.Surjective ((residue A).comp (algebraMap R A))) {r : R} (hr : Irreducible r)
    (t : A) (ht : maximalIdeal A = Ideal.span {algebraMap R A r, t}) (hd : 2 ≤ ringKrullDim A) :
    ∃ e : (AdicCompletion (maximalIdeal R) R)⟦X⟧ ≃+* AdicCompletion (maximalIdeal A) A,
      (∀ a : R, e (C (AdicCompletion.of (maximalIdeal R) R a)) =
        AdicCompletion.of (maximalIdeal A) A (algebraMap R A a)) ∧
        e X = AdicCompletion.of (maximalIdeal A) A t := by
  let R' := AdicCompletion (maximalIdeal R) R
  let A' := AdicCompletion (maximalIdeal A) A
  let a := Algebra.ofId R A
  have ha : maximalIdeal R ≤ (maximalIdeal A).comap a := by
    rw [hr.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, ht]
    exact Ideal.subset_span (by simp [a])
  let s := (AdicCompletion.mapₐ a ha).toRingHom
  have hscomp (x : R) : s (AdicCompletion.of (maximalIdeal R) R x) =
      AdicCompletion.of (maximalIdeal A) A (algebraMap R A x) :=
    AdicCompletion.mapₐ_of a ha x
  have hres : Function.Surjective ((residue A').comp s) := by
    intro x
    obtain ⟨y, rfl⟩ := (_root_.AdicCompletion.residueField_map_bijective A).surjective x
    obtain ⟨z, hz⟩ := hs y
    refine ⟨AdicCompletion.of (maximalIdeal R) R z, ?_⟩
    change residue A' (s (AdicCompletion.of (maximalIdeal R) R z)) = _
    rw [hscomp]
    change residue A' (algebraMap A A' (algebraMap R A z)) = _
    rw [← ResidueField.map_residue, show residue A (algebraMap R A z) = y from hz]
  have hr' : Irreducible (AdicCompletion.of (maximalIdeal R) R r) := by
    apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    change maximalIdeal R' = Ideal.span {algebraMap R R' r}
    calc
      maximalIdeal R' = (maximalIdeal R).map (algebraMap R R') :=
        _root_.AdicCompletion.maximalIdeal_eq_map
      _ = (Ideal.span {r}).map (algebraMap R R') :=
        congrArg (Ideal.map (algebraMap R R')) hr.maximalIdeal_eq
      _ = _ := by rw [Ideal.map_span, Set.image_singleton]
  have ht' : maximalIdeal A' =
      Ideal.span {s (AdicCompletion.of (maximalIdeal R) R r), (AdicCompletion.of (maximalIdeal A) A t : A')} := by
    rw [hscomp]
    change maximalIdeal A' = Ideal.span {algebraMap A A' (algebraMap R A r), algebraMap A A' t}
    calc
      maximalIdeal A' = (maximalIdeal A).map (algebraMap A A') :=
        _root_.AdicCompletion.maximalIdeal_eq_map
      _ = (Ideal.span {algebraMap R A r, t}).map (algebraMap A A') :=
        congrArg (Ideal.map (algebraMap A A')) ht
      _ = _ := by rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  have hd' : 2 ≤ ringKrullDim A' := by
    change 2 ≤ ringKrullDim (AdicCompletion (maximalIdeal A) A)
    rwa [TauCeti.AdicCompletion.ringKrullDim_eq le_rfl]
  obtain ⟨e, he, hx⟩ := exists_equiv_complete_local_of_parameter s hres hr'
    (AdicCompletion.of (maximalIdeal A) A t) ht' hd'
  exact ⟨e, fun z ↦ (he _).trans (hscomp z), hx⟩

#print axioms exists_equiv_complete_local_of_parameter
#print axioms exists_parameter_and_dim_of_closed_dvr
#print axioms exists_equiv_complete_local_of_closed_dvr
#print axioms exists_equiv_completion_of_rational_parameter
end
end Theorem13
