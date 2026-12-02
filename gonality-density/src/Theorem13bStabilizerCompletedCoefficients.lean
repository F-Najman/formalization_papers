import Theorem13bStabilizerReduction
import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing
import TauCeti.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.LocalRing

/-! # The invariant disk criterion with uncompleted arithmetic coefficients -/
open TauCeti PowerSeries IsLocalRing
open scoped Pointwise PowerSeries

namespace Theorem13
noncomputable section

variable {A S R G : Type*} [CommRing A] [CommRing S] [Algebra A S]
  [Group G] [MulSemiringAction G S] [SMulCommClass G A S]
  [Finite G] [FaithfulSMul A S] [IsNoetherianRing A] [Module.Finite A S]
  [Algebra.IsInvariant A S G]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R A]
variable (p : Ideal A) (m : Ideal S) [p.IsMaximal] [m.IsMaximal] [m.LiesOver p]

include G

/-- At a point whose upstairs formal disk is over the completed coefficient DVR,
the uncompleted downstairs local ring has regular closed fibre. -/
theorem invariant_fibre_localization_regular_of_coeff_completion_disk
    (hp : p.comap (algebraMap R A) = maximalIdeal R)
    {r : R} (hr : Irreducible r)
    (e : (AdicCompletion (maximalIdeal R) R)⟦X⟧ ≃+* AdicCompletion m S)
    (he : ∀ a : R, e (C (AdicCompletion.of (maximalIdeal R) R a)) =
      AdicCompletion.of m S (algebraMap A S (algebraMap R A a))) :
    IsRegularLocalRing (Localization.AtPrime p ⧸
      Ideal.span {algebraMap A (Localization.AtPrime p) (algebraMap R A r)}) := by
  let R' := AdicCompletion (maximalIdeal R) R
  let U := AdicCompletion m S
  let L := Localization.AtPrime p
  let a := AdicCompletion.mapₐ (Algebra.ofId R A) (show maximalIdeal R ≤
    p.comap (Algebra.ofId R A) from hp.ge)
  let F := (invariantCompletionMap p m).toRingHom
  let g : R' →+* U := e.toRingHom.comp C
  let h : R' →+* U := F.comp a.toRingHom
  have hg (x : R) : g (algebraMap R R' x) =
      algebraMap S U (algebraMap A S (algebraMap R A x)) := he x
  have ha (x : R) : a (algebraMap R R' x) =
      AdicCompletion.of p A (algebraMap R A x) := by
    exact AdicCompletion.mapₐ_of _ _ x
  have hh (x : R) : h (algebraMap R R' x) = g (algebraMap R R' x) := by
    rw [hg]
    change F (a (algebraMap R R' x)) = _
    rw [ha]
    exact AdicCompletion.mapₐ_of _ _ (algebraMap R A x)
  let M := m.map (algebraMap S U)
  have : IsNoetherianRing S := IsNoetherianRing.of_finite A S
  have hm : m.FG := IsNoetherian.noetherian m
  have : IsAdicComplete M U := AdicCompletion.isAdicComplete_self m hm
  have hle (k : R' →+* U) (hk : ∀ x : R, k (algebraMap R R' x) =
      algebraMap S U (algebraMap A S (algebraMap R A x))) :
      (maximalIdeal R).map (algebraMap R R') ≤ M.comap k := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    apply Ideal.mem_comap.mpr
    change k (algebraMap R R' x) ∈ M
    rw [hk]
    apply Ideal.mem_map_of_mem
    apply (m.mem_of_liesOver p (algebraMap R A x)).mp
    rwa [← Ideal.mem_comap, hp]
  have hgh : g = h := AdicCompletion.ringHom_ext (IsNoetherian.noetherian (maximalIdeal R))
    (hle g hg) (hle h (fun x ↦ (hh x).trans (hg x))) (RingHom.ext fun x ↦ (hh x).symm)
  obtain ⟨d, hd⟩ := exists_equiv_completed_invariant_disk_of_complete_coeff (G := G) p m
    a.toRingHom e (fun x ↦ RingHom.congr_fun hgh x)
  let E := AdicCompletion.equivMaximalIdealOfAtPrime p L
  let rr := algebraMap R R' r
  have hr' : Irreducible rr := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (by
    change maximalIdeal R' = Ideal.span {algebraMap R R' r}
    calc
      _ = (maximalIdeal R).map (algebraMap R R') := AdicCompletion.maximalIdeal_eq_map
      _ = (Ideal.span {r}).map (algebraMap R R') :=
        congrArg (Ideal.map (algebraMap R R')) hr.maximalIdeal_eq
      _ = _ := by rw [Ideal.map_span, Set.image_singleton])
  apply regular_fibre_of_completed_disk (R := R') (L := L)
    (algebraMap A L (algebraMap R A r)) hr' (d.trans E.toRingEquiv)
  · change E (d (C rr)) = _
    rw [hd]
    change E (a (algebraMap R R' r)) = _
    rw [ha, AdicCompletion.equivMaximalIdealOfAtPrime_of] <;> rfl

#print axioms invariant_fibre_localization_regular_of_coeff_completion_disk
end
end Theorem13
