import DensityCubeAffineTriviality
import Mathlib.AlgebraicGeometry.Fiber

/-! # Comparing trivial fibres with their affine and open-chart models -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- Triviality in the scheme-theoretic fibre of a line bundle over an arbitrary base scheme. -/
def schemeTrivialFibreLocus {X Z : Scheme.{u}} (q : X ⟶ Z) (L : InvertibleSheaf X) : Set Z :=
  {z | LineBundleClass.pullback (q.fiberι z) (LineBundleClass.mk L) = 1}

theorem pullback_eq_one_iff_of_isIso {X Y : Scheme.{u}} (j : X ⟶ Y) [IsIso j]
    (a : LineBundleClass Y) : LineBundleClass.pullback j a = 1 ↔ a = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ LineBundleClass.pullback_one j⟩
  have hz := congrArg (LineBundleClass.pullback (inv j)) h
  rwa [LineBundleClass.pullback_comp, IsIso.inv_hom_id, LineBundleClass.pullback_id,
    LineBundleClass.pullback_one] at hz

set_option maxHeartbeats 1900000 in
/-- An affine base's ideal residue field and its scheme residue field detect exactly the
same triviality of the line bundle. -/
theorem mem_schemeTrivialFibreLocus_iff_mem_affine
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    (L : InvertibleSheaf X) (p : PrimeSpectrum R) :
    p ∈ schemeTrivialFibreLocus (X ↘ Spec (.of R)) L ↔
      p ∈ trivialInvertibleFibreLocus (R := R) L := by
  let q := X ↘ Spec (.of R)
  let b := Spec.algebraMap R p.asIdeal.ResidueField
  let e := Scheme.Spec.residueFieldIso (.of R) p
  let z := Spec.map e.inv
  have hz : z ≫ b = (Spec (.of R)).fromSpecResidueField p :=
    Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) p
  have h : IsPullback (q.fiberι p) (q.fiberToSpecResidueField p) q (z ≫ b) := by
    rw [hz]
    exact IsPullback.of_hasPullback _ _
  have H := h.of_right' (IsPullback.of_hasPullback q b)
  let d := (IsPullback.of_hasPullback q b).lift (q.fiberι p)
    (q.fiberToSpecResidueField p ≫ z) (by rw [Category.assoc, hz, Scheme.Hom.fiber_fac])
  have hd : d ≫ pullback.fst q b = q.fiberι p := (IsPullback.of_hasPullback q b).lift_fst _ _ _
  have hdIso : IsIso d := H.isIso_fst_of_isIso
  change LineBundleClass.pullback (q.fiberι p) (LineBundleClass.mk L) = 1 ↔
    LineBundleClass.mk ((InvertibleSheaf.pullback (pullback.fst q b)).obj L) = 1
  rw [← hd, ← LineBundleClass.pullback_comp, pullback_eq_one_iff_of_isIso,
    LineBundleClass.pullback_mk]

set_option maxHeartbeats 1800000 in
/-- The literal fibre-triviality locus is compatible with restriction to an open chart of
the base, using the native cartesian comparison of scheme fibres. -/
theorem preimage_schemeTrivialFibreLocus_of_openImmersion
    {X Z X' Z' : Scheme.{u}} {q : X ⟶ Z} {q' : X' ⟶ Z'} {a : X' ⟶ X} {b : Z' ⟶ Z}
    [IsOpenImmersion b] (H : IsPullback a q' q b) (L : InvertibleSheaf X) :
    b ⁻¹' schemeTrivialFibreLocus q L =
      schemeTrivialFibreLocus q' ((InvertibleSheaf.pullback a).obj L) := by
  ext z
  let Hf := isPullback_fiberToSpecResidueField_of_isPullback H z
  have heIso : IsIso (Spec.map (b.residueFieldMap z)) := inferInstance
  let d := pullback.map q' (Z'.fromSpecResidueField z) q (Z.fromSpecResidueField (b z))
    a (Spec.map (b.residueFieldMap z)) b H.w.symm (by simp)
  have hd : d ≫ q.fiberι (b z) = q'.fiberι z ≫ a := by
    simp [d, Scheme.Hom.fiberι, pullback.map]
  have hdIso : IsIso d := Hf.isIso_fst_of_isIso
  change LineBundleClass.pullback (q.fiberι (b z)) (LineBundleClass.mk L) = 1 ↔
    LineBundleClass.pullback (q'.fiberι z) (LineBundleClass.mk ((InvertibleSheaf.pullback a).obj L)) = 1
  rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, ← hd,
    ← LineBundleClass.pullback_comp d]
  exact (pullback_eq_one_iff_of_isIso d _).symm

#print axioms mem_schemeTrivialFibreLocus_iff_mem_affine
#print axioms preimage_schemeTrivialFibreLocus_of_openImmersion

end
end GonalityDensity
