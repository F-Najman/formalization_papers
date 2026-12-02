import IgusaPrescribedVertical
import IgusaPrescribedUniformizer
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-! # Specializing divisors on the actual projective Weierstrass equation -/
open AlgebraicGeometry CategoryTheory IsLocalRing Order TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
namespace IgusaPrescribedPairing
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (E : WeierstrassCurve R) [E.IsElliptic] (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]

private abbrev kj := E.projModelBaseChange (algebraMap R F)
private abbrev ki := E.projModelBaseChange (residue R)
private abbrev Eκ := E.map (residue R)
private abbrev EF := E.map (algebraMap R F)
private abbrev ξ := ki E (genericPoint (Eκ E).projModel)

private instance : IsOpenImmersion (kj E F) :=
  MorphismProperty.of_isPullback (E.isPullback_projModelBaseChange _).flip
    (isOpenImmersion_Spec_map_fractionRing R F)

private theorem eq_range_fst {U X S T : Scheme.{u}} {j : U ⟶ X} {r : U ⟶ T}
    {b : X ⟶ S} {c : T ⟶ S} (H : IsPullback j r b c) :
    Set.range j = Set.range (Limits.pullback.fst b c) := by
  rw [← H.isoPullback_hom_fst]
  change Set.range (Limits.pullback.fst b c ∘ H.isoPullback.hom) = _
  rw [Set.range_comp, Set.range_eq_univ.mpr H.isoPullback.hom.surjective, Set.image_univ]

omit [E.IsElliptic] in
/-- Every codimension-one point of the integral projective model is in its
generic fibre, except for the generic point of its special fibre. -/
theorem projModel_vertical_or_generic (v : CodimensionOnePoint E.projModel) :
    (v : E.projModel) = ξ E ∨ (v : E.projModel) ∈ Set.range (kj E F) := by
  let b := E.projModelOver
  have hs : Set.range (ki E) = b ⁻¹' {closedPoint R} :=
    (eq_range_fst (E.isPullback_projModelBaseChange (residue R))).trans (range_specialFiberι R b)
  have hg : Set.range (kj E F) = {x | b x ≠ closedPoint R} :=
    (eq_range_fst (E.isPullback_projModelBaseChange (algebraMap R F))).trans
      (range_genericFiberι_of_isDiscreteValuationRing R F b)
  by_cases hv : b v = closedPoint R
  · left
    have Hη : b (genericPoint E.projModel) ≠ closedPoint R := by
      rw [b.genericPoint_eq_of_isDominant, genericPoint_eq_bot_of_affine]
      exact fun he => IsDiscreteValuationRing.not_a_field R (congrArg PrimeSpectrum.asIdeal he).symm
    have hmax := (b.maximal_base_eq_closedPoint_iff (IsDiscreteValuationRing.not_a_field R) Hη).mpr ⟨hv,v.property⟩
    have hy : b (ξ E) = closedPoint R := by
      have h : ξ E ∈ Set.range (ki E) := ⟨_,rfl⟩
      rw [hs] at h
      exact h
    obtain ⟨z,hz⟩ : (v : E.projModel) ∈ Set.range (ki E) := hs.symm ▸ hv
    have H : ξ E ⤳ (v : E.projModel) := hz ▸ (genericPoint_specializes z).map (ki E).continuous
    exact (Specializes.antisymm (hmax.2 hy H) H).eq
  · right
    rw [hg]
    exact hv

/-- A unit of the vertical stalk whose generic-fibre divisor is the
difference of two horizontal relative Cartier divisors has that same
difference after reduction on the actual smooth special Weierstrass model. -/
theorem projModel_principal_specializes
    (I J : E.projModel.IdealSheafData) (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hIg : (I.comap (kj E F)).IsEffectiveCartier) (hJg : (J.comap (kj E F)).IsEffectiveCartier)
    (hIs : (I.comap (ki E)).IsEffectiveCartier) (hJs : (J.comap (ki E)).IsEffectiveCartier)
    (g : (E.projModel.presheaf.stalk (ξ E))ˣ)
    (hg : principalCartierDivisor (EF E F).projModel (Units.map
        ((kj E F).functionFieldMap.hom.comp (algebraMap _ E.projModel.functionField)).toMonoidHom g) =
      hIg.toCartierDivisor - hJg.toCartierDivisor) :
    principalCartierDivisor (Eκ E).projModel
      (Units.map ((ki E).stalkMap _).hom.toMonoidHom g) = hIs.toCartierDivisor - hJs.toCartierDivisor := by
  let : IsRegular E.projModel := IsRegular.of_smooth E.projModelOver
  let : IsRegular (Eκ E).projModel := IsRegular.of_smooth (Eκ E).projModelOver
  exact principalCartierDivisor_specializes_between_models (ki E) (kj E F)
    (projModel_vertical_or_generic E F) I J hI hJ hIg hJg hIs hJs g hg

#print axioms projModel_vertical_or_generic
#print axioms projModel_principal_specializes
end
end IgusaPrescribedPairing

