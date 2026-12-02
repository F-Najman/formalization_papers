import Theorem13bLocalOpenReduced
import Theorem13bStabilizerSmoothAffine
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-! # Smoothness of the special fibre of an affine invariant chart -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry IsLocalRing
namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

variable {R C A : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [PerfectField (ResidueField R)] [CommRing C] [CommRing A] [Algebra R C] [Algebra R A]
  [Algebra C A] [IsScalarTower R C A] [FaithfulSMul C A]
  {H : Type} [Group H] [Finite H] [MulSemiringAction H A] [SMulCommClass H R A]
  [SMulCommClass H C A] [Algebra.IsInvariant C A H]
  [Algebra.FiniteType R C] [Algebra.FiniteType R A]
  [SmoothOfRelativeDimension 1 (Spec.algebraMap R A)]

include A H

local notation "κ" => ResidueField R

/-- A finite affine quotient of a smooth relative curve over a DVR has a
smooth special fibre over a perfect residue field. -/
theorem invariant_affine_special_smooth :
    Smooth (pullback.snd (Spec.algebraMap R C) (Spec.algebraMap R κ)) := by
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing R C
  let u := Spec.algebraMap R C
  let c := algebraMap R C
  let b := Spec.algebraMap R κ
  let s := pullback.snd u b
  have : LocallyOfFiniteType u := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : JacobsonSpace (pullback u b : Scheme) := LocallyOfFiniteType.jacobsonSpace s
  change Smooth s
  apply s.smooth_of_closedPoints_subset_smoothLocus
  intro x hx
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_irreducible R
  let I : Ideal C := Ideal.span {c r}
  obtain ⟨e⟩ : Nonempty (pullback u b ≅ Spec (.of (C ⧸ I))) := by
    exact specMap_closedFibre_iso c r (maximalIdeal R) hr.maximalIdeal_eq
  let y := e.hom x
  have hy : IsClosed ({y} : Set (Spec (.of (C ⧸ I)))) := by
    have hh := e.hom.homeomorph.isClosedMap ({x} : Set _) hx
    change IsClosed (e.hom '' ({x} : Set (pullback u b : Scheme))) at hh
    rwa [Set.image_singleton] at hh
  let P := y.asIdeal
  let Q := P.comap (Ideal.Quotient.mk I)
  have : P.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).mp hy
  have : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hQ : Q.comap (algebraMap R C) = maximalIdeal R := by
    refine le_antisymm (le_maximalIdeal (Ideal.comap_ne_top _ (inferInstance : Q.IsMaximal).ne_top)) ?_
    rw [hr.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem]
    change Ideal.Quotient.mk I (c r) ∈ P
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))]
    exact P.zero_mem
  let L := Localization.AtPrime Q
  let J := I.map (algebraMap C L)
  have hJ : J = Ideal.span {algebraMap C L (c r)} := by
    change (Ideal.span {c r}).map (algebraMap C L) = _
    rw [Ideal.map_span, Set.image_singleton]
  have hreg : IsRegularLocalRing (L ⧸ J) := hJ ▸
    invariant_fibre_localization_regular_of_smooth_affine (R := R) (A := C) (S := A) (G := H) Q hQ hr
  have : IsLocalization P.primeCompl (L ⧸ J) := by
    rw [← P.map_primeCompl_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    exact (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid (C ⧸ I) Q.primeCompl)
      (L ⧸ J))
  let d := IsLocalization.algEquiv P.primeCompl (L ⧸ J) (Localization.AtPrime P)
  let t := Spec.stalkIso (.of (C ⧸ I)) y
  have : IsRegularLocalRing ((Spec (.of (C ⧸ I))).presheaf.stalk y) :=
    IsRegularLocalRing.of_ringEquiv (R := L ⧸ J) (d.toRingEquiv.trans t.symm.commRingCatIsoToRingEquiv)
  have : IsRegularLocalRing ((pullback u b : Scheme).presheaf.stalk x) :=
    IsRegularLocalRing.of_ringEquiv ((asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv)
  exact s.mem_smoothLocus_of_isRegularLocalRing_stalk

#print axioms invariant_affine_special_smooth
end
end Theorem13
