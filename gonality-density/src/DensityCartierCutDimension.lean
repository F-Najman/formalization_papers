import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.KrullDimension.Regular

/-!
# Expected dimension of a smooth Cartier cut
-/

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

open Scheme

set_option backward.isDefEq.respectTransparency false in
/-- On an integral locally Noetherian scheme, a Cartier cut lowers the dimension
of every ambient stalk at a point of the cut by one. -/
theorem ringKrullDim_cartier_subscheme_stalk_add_one {Y : Scheme.{u}}
    [IsIntegral Y] [IsLocallyNoetherian Y]
    {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier) (x : I.subscheme) :
    ringKrullDim (I.subscheme.presheaf.stalk x) + 1 =
      ringKrullDim (Y.presheaf.stalk (I.subschemeι x)) := by
  let y := I.subschemeι x
  let R := Y.presheaf.stalk y
  have hx : y ∈ I.support := by
    change y ∈ (I.support : Set Y)
    rw [← I.range_subschemeι]
    exact Set.mem_range_self x
  have e : R ⧸ I.stalkIdeal y ≃+* I.subscheme.presheaf.stalk x :=
    (Ideal.quotEquivOfEq (by rw [Scheme.Hom.ker_stalkMap_of_isClosedImmersion,
      IdealSheafData.ker_subschemeι])).trans
      (RingHom.quotientKerEquivOfSurjective (I.subschemeι.stalkMap_surjective x))
  obtain ⟨U, hyU, a, ha, hUa⟩ := (IdealSheafData.isEffectiveCartier_iff I).mp hI y
  let g : R := Y.presheaf.germ U.val y hyU a
  have hg : I.stalkIdeal y = Ideal.span {g} := by
    rw [I.stalkIdeal_eq_map U y hyU, hUa, Ideal.map_span, Set.image_singleton]
  have hnU : Nonempty U.val := ⟨⟨y, hyU⟩⟩
  have hanz : a ≠ 0 := fun h ↦ zero_ne_one (ha (by simp [h]))
  have hnz : g ≠ 0 := fun h ↦ hanz
    (germ_injective_of_isIntegral Y y hyU (h.trans (map_zero _).symm))
  have hmem : g ∈ IsLocalRing.maximalIdeal R :=
    IsLocalRing.le_maximalIdeal ((I.mem_support_iff_stalkIdeal_ne_top y).mp hx)
      (hg ▸ Ideal.mem_span_singleton_self g)
  have hd := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim
    (IsSMulRegular.of_ne_zero hnz) hmem
  rwa [← hg, ringKrullDim_eq_of_ringEquiv e] at hd

set_option backward.isDefEq.respectTransparency false in
/-- A smooth Cartier cut in an integral scheme smooth of relative dimension
n + 1 over a field is smooth of relative dimension n. -/
theorem smoothOfRelativeDimension_cartier_subscheme {K : Type u} [Field K]
    {Y : Scheme.{u}} [IsIntegral Y] (c : Y ⟶ Spec (.of K)) {n : ℕ}
    [SmoothOfRelativeDimension (n + 1) c] {I : Y.IdealSheafData}
    (hI : I.IsEffectiveCartier) [Smooth (I.subschemeι ≫ c)] :
    SmoothOfRelativeDimension n (I.subschemeι ≫ c) := by
  have hsc : Smooth c := SmoothOfRelativeDimension.smooth (n + 1) c
  have hNoeth : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian c
  refine (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ n).mpr
    ⟨inferInstance, fun x hx ↦ ?_⟩
  have hy : IsClosed ({I.subschemeι x} : Set Y) := by
    have h := I.subschemeι.isClosedEmbedding.isClosedMap _ hx
    simpa only [Set.image_singleton] using h
  have hd := ringKrullDim_cartier_subscheme_stalk_add_one hI x
  rw [((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq c (n+1)).mp inferInstance).2 _ hy,
    Nat.cast_add, Nat.cast_one] at hd
  exact le_antisymm
    ((ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp hd.le)
    ((ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp hd.ge)

end

end GonalityDensity

#print axioms GonalityDensity.ringKrullDim_cartier_subscheme_stalk_add_one
#print axioms GonalityDensity.smoothOfRelativeDimension_cartier_subscheme
