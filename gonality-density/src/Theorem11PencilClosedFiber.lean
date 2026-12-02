import DensityPicardProperChartCoverage
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Finiteness of relative pencils from the closed fibre -/

open AlgebraicGeometry CategoryTheory Limits

namespace GonalityDensity

universe u

/-- A morphism from a proper scheme to a separated scheme over a local ring is
finite if it is quasi-finite at all points of the closed fibre of the source. -/
theorem isFinite_of_quasiFiniteAt_localClosedFibre
    {R : Type u} [CommRing R] [IsLocalRing R] {X Y : Scheme.{u}}
    (g : X ⟶ Y) (q : Y ⟶ Spec (.of R)) [IsProper (g ≫ q)] [IsSeparated q]
    (h : ∀ x : X, q (g x) = IsLocalRing.closedPoint R → g.QuasiFiniteAt x) :
    IsFinite g := by
  have : IsProper g := .of_comp g q
  have : LocallyQuasiFinite g := by
    rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
    apply opens_eq_top_of_covers_localClosedFibre (g ≫ q)
    exact fun x hx ↦ g.mem_quasiFiniteLocus.mpr (h x hx)
  exact .of_isProper_of_locallyQuasiFinite g

/-- The pullback of a relative morphism along a base change. -/
noncomputable abbrev relativeBaseChangeMap {X Y S T : Scheme.{u}} (g : X ⟶ Y) (q : Y ⟶ S)
    (s : T ⟶ S) : pullback (g ≫ q) s ⟶ pullback q s :=
  pullback.lift (pullback.fst (g ≫ q) s ≫ g) (pullback.snd (g ≫ q) s)
    (by rw [Category.assoc, pullback.condition])

set_option backward.isDefEq.respectTransparency false in
/-- A relative morphism from a proper scheme to a separated scheme over a local
ring is finite if its restriction to the closed fibre is finite. -/
theorem isFinite_of_isFinite_localClosedFibre
    {R : Type u} [CommRing R] [IsLocalRing R] {X Y : Scheme.{u}}
    (g : X ⟶ Y) (q : Y ⟶ Spec (.of R)) [IsProper (g ≫ q)] [IsSeparated q]
    (h : IsFinite (relativeBaseChangeMap g q (CommRingCat.localClosedPoint (.of R)))) :
    IsFinite g := by
  apply isFinite_of_quasiFiniteAt_localClosedFibre g q
  intro x hx
  have : IsProper g := .of_comp g q
  let s := CommRingCat.localClosedPoint (.of R)
  have : IsClosedImmersion s := by
    dsimp [s, CommRingCat.localClosedPoint]
    exact IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  let t : Spec (.of (IsLocalRing.ResidueField R)) := default
  let m := relativeBaseChangeMap g q s
  have : IsFinite m := h
  have ht : s t = q (g x) := by rw [CommRingCat.localClosedPoint_apply, hx]
  obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback q s) (g x) t ht.symm
  have hfinite : (g ⁻¹' {g x}).Finite := by
    refine (m.finite_preimage_singleton y).image (pullback.fst (g ≫ q) s) |>.subset ?_
    intro z hz
    have hz' : g z = g x := hz
    have ht' : (g ≫ q) z = s t := by rw [Scheme.Hom.comp_apply, hz', ← ht]
    obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback (g ≫ q) s) z t ht'
    refine ⟨w, ?_, hw⟩
    change m w = y
    apply (pullback.fst q s).isClosedEmbedding.injective
    have hcomp : m ≫ pullback.fst q s = pullback.fst (g ≫ q) s ≫ g := pullback.lift_fst _ _ _
    rw [← Scheme.Hom.comp_apply, hcomp, Scheme.Hom.comp_apply, hw, hy, hz']
  have : Finite (g.fiber (g x)) := (g.fiberHomeo (g x)).finite_iff.mpr hfinite
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

#print axioms isFinite_of_isFinite_localClosedFibre

#print axioms isFinite_of_quasiFiniteAt_localClosedFibre

end GonalityDensity
