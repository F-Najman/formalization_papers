import Theorem11HorizontalDivisor
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic

/-! # A single line bundle of positive degree on every field fibre -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry Scheme.IdealSheafData

namespace Theorem11
noncomputable section
universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyIntegral f]

/-- A good reduction model carries a line bundle of positive degree on every
field fibre, even when the curve has no rational point. -/
theorem exists_lineBundle_positive_on_fieldFibres :
    ∃ L : LineBundleClass X, ∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ Spec (.of R)),
      letI : (pullback f s).Over (Spec (.of k)) := ⟨pullback.snd f s⟩
      0 < LineBundleClass.eulerDegree k (LineBundleClass.pullback (pullback.fst f s) L) := by
  obtain ⟨I, hI, hfin, hsurj⟩ := exists_finite_relativeEffectiveCartier f
  refine ⟨(LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹, ?_⟩
  intro k _ s
  let C := pullback f s
  let c := pullback.snd f s
  let j := pullback.fst f s
  let J := I.comap j
  let _ : C.Over (Spec (.of k)) := ⟨c⟩
  have : IsProper (C ↘ Spec (.of k)) := inferInstanceAs (IsProper c)
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) := inferInstanceAs (SmoothOfRelativeDimension 1 c)
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  have hJ := hI.comap_of_isPullback (IsPullback.of_hasPullback f s)
  let a := J.subschemeι ≫ c
  have hQ := (I.isPullback_comap_subschemeι j).paste_horiz (IsPullback.of_hasPullback f s).flip
  have : IsFinite a := MorphismProperty.of_isPullback (P := @IsFinite) hQ.flip hfin
  have : Surjective a := MorphismProperty.of_isPullback (P := @Surjective) hQ.flip hsurj
  have : Flat a := hJ.2
  have hr : 1 ≤ a.finrank := a.one_le_finrank_iff_surjective.mpr inferInstance
  rw [LineBundleClass.pullback_inv, hI.isEffectiveCartier.pullback_mk_toInvertibleSheaf hJ.1,
    hJ.1.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth k J default]
  exact_mod_cast hr (default : Spec (.of k))

#print axioms exists_lineBundle_positive_on_fieldFibres
end
end Theorem11
