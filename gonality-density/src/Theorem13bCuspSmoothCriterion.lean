import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

/-! Smoothness of proper flat morphisms over a local base from the closed fibre. -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry IsLocalRing

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private theorem mem_smoothLocus_of_smooth_fibre {R : Type} [CommRing R] {X : Scheme}
    (f : X ⟶ Spec (.of R)) [Flat f] [LocallyOfFinitePresentation f]
    (y : PrimeSpectrum R) [Smooth (f.fiberToSpecResidueField y)] (x : X) (hx : f x = y) :
    x ∈ f.smoothLocus := by
  wlog hX : ∃ S, X = Spec S generalizing X f x
  · let i := X.affineCover.idx x
    let j := X.affineCover.f i
    obtain ⟨z, hz₀⟩ := X.affineCover.covers x
    have hz : j z = x := hz₀
    have H : Smooth ((j ≫ f).fiberToSpecResidueField y) := by
      change Smooth (pullback.snd (j ≫ f) _)
      have hS : Smooth (pullback.snd f ((Spec (.of R)).fromSpecResidueField y)) :=
        inferInstanceAs (Smooth (f.fiberToSpecResidueField y))
      rw [← pullbackRightPullbackFstIso_inv_snd_snd]
      infer_instance
    have hz' : (j ≫ f) z = y := by simpa only [Scheme.Hom.comp_apply, hz] using hx
    have hs := this (j ≫ f) z hz' ⟨_, rfl⟩
    rw [← j.preimage_smoothLocus_eq f] at hs
    simpa only [Scheme.Hom.mem_preimage, hz] using hs
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  have hP : φ.hom.FinitePresentation := (LocallyOfFinitePresentation.SpecMap_iff φ).mp inferInstance
  simp only [Flat.SpecMap_iff] at *
  algebraize [φ.hom]
  have : Algebra.FinitePresentation R S := (RingHom.finitePresentation_algebraMap).mp hP
  have hS : Algebra.Smooth y.asIdeal.ResidueField (y.asIdeal.Fiber ↑S) := by
    rw [← RingHom.smooth_algebraMap]
    change (CommRingCat.ofHom (algebraMap y.asIdeal.ResidueField (y.asIdeal.Fiber ↑S))).hom.Smooth
    rw [← HasRingHomProperty.Spec_iff (P := @Smooth),
      ← MorphismProperty.arrow_mk_iso_iff (P := @Smooth)
        (Spec.fiberToSpecResidueFieldIso R S y)]
    infer_instance
  let z := PrimeSpectrum.comap φ.hom x
  have hz : z = y := hx
  let : x.asIdeal.LiesOver z.asIdeal := ⟨rfl⟩
  have h : Algebra.IsSmoothAt R x.asIdeal := by
    let : x.asIdeal.LiesOver y.asIdeal := ⟨congrArg PrimeSpectrum.asIdeal hz.symm⟩
    exact Algebra.IsSmoothAt.of_formallySmooth_fiber y.asIdeal x.asIdeal
  let := Localization.AtPrime.algebraOfLiesOver z.asIdeal x.asIdeal
  have hs : Algebra.FormallySmooth (Localization.AtPrime z.asIdeal) (Localization.AtPrime x.asIdeal) :=
    (Algebra.FormallySmooth.iff_restrictScalars (R := R)).mp h
  apply (RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff (Scheme.arrowStalkMapSpecIso φ x)).mpr
  rw [← RingHom.formallySmooth_algebraMap] at hs
  exact hs

private theorem smooth_of_closedFibre {R : Type} [CommRing R] [IsLocalRing R] {X : Scheme}
    (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [Smooth (f.fiberToSpecResidueField (IsLocalRing.closedPoint R))] : Smooth f := by
  apply f.smoothLocus_eq_top_iff.mp
  apply top_unique
  intro x _
  by_contra hx
  let Z : Set X := (f.smoothLocus : Set X)ᶜ
  have hZ : IsClosed (f '' Z) := f.isClosedMap Z f.smoothLocus.isOpen.isClosed_compl
  have hs : f x ⤳ IsLocalRing.closedPoint R := IsLocalRing.specializes_closedPoint _
  obtain ⟨z, hz, hz'⟩ := hZ.stableUnderSpecialization hs ⟨x, hx, rfl⟩
  exact hz (mem_smoothLocus_of_smooth_fibre f _ z hz')

/-- A proper flat morphism of finite presentation over a local ring is smooth
if its base change to the residue field is smooth. -/
theorem smooth_of_residueField_pullback {R : Type} [CommRing R] [IsLocalRing R] {X : Scheme}
    (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [Smooth (pullback.snd f (Spec.algebraMap R (ResidueField R)))] : Smooth f := by
  let y := IsLocalRing.closedPoint R
  let a₀ := maximalIdeal R
  let e := RingEquiv.ofBijective (algebraMap (R ⧸ a₀) a₀.ResidueField)
    (a₀.bijective_algebraMap_quotient_residueField)
  let a := CommRingCat.ofHom e.toRingHom ≫ (Scheme.Spec.residueFieldIso (.of R) y).inv
  have ha : Spec.map a ≫ Spec.algebraMap R (ResidueField R) = (Spec (.of R)).fromSpecResidueField y := by
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, show Spec.map a =
      Spec.map (Scheme.Spec.residueFieldIso (.of R) y).inv ≫ Spec.map (CommRingCat.ofHom e.toRingHom)
        from Spec.map_comp _ _, Category.assoc, ← Spec.map_comp]
    congr 2
  have : IsIso (Spec.map a) := by
    have : IsIso (CommRingCat.ofHom e.toRingHom) :=
      inferInstanceAs (IsIso e.toCommRingCatIso.hom)
    have : IsIso a := inferInstanceAs (IsIso (CommRingCat.ofHom e.toRingHom ≫
      (Scheme.Spec.residueFieldIso (.of R) y).inv))
    infer_instance
  have hs : Smooth (pullback.snd f (Spec.map a ≫ Spec.algebraMap R (ResidueField R))) :=
    (MorphismProperty.cancel_left_of_respectsIso @Smooth
      (pullbackLeftPullbackSndIso f (Spec.algebraMap R (ResidueField R)) (Spec.map a)).hom _).mp (by
        rw [pullbackLeftPullbackSndIso_hom_snd]
        infer_instance)
  rw [ha] at hs
  have : Smooth (Scheme.Hom.fiberToSpecResidueField f (IsLocalRing.closedPoint R)) := hs
  exact smooth_of_closedFibre f

#print axioms smooth_of_residueField_pullback

end
end Theorem13
