import DensityPicardFibreCohomologyLocus
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Loci

/-!
# Semicontinuity on arbitrary bases for curves finite over the projective line
-/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

variable {R : Type u} [CommRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [Flat (C ↘ Spec (.of R))]

set_option backward.isDefEq.respectTransparency false in
/-- After arbitrary locally Noetherian base change, the fibre cohomology of a line bundle
on a proper flat family finite over the projective line is upper semicontinuous. -/
theorem upperSemicontinuous_fiberCohomologyFinrank_of_finite_to_projectiveLine_baseChange
    (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]
    {X T : Scheme.{u}} [IsLocallyNoetherian T] {q : X ⟶ T}
    {g : X ⟶ C} {v : T ⟶ Spec (.of R)}
    (h : IsPullback g q (C ↘ Spec (.of R)) v) (L : InvertibleSheaf X) (n : ℕ) :
    UpperSemicontinuous (fiberCohomologyFinrank L.obj q n) := by
  let f := C ↘ Spec (.of R)
  have hq : IsProper q := MorphismProperty.of_isPullback h inferInstance
  have hflat : Flat q := MorphismProperty.of_isPullback h inferInstance
  have hc (t : T) : CompactSpace (q.fiber t) :=
    QuasiCompact.compactSpace_of_compactSpace (q.fiberToSpecResidueField t)
  have hqs (t : T) : QuasiSeparatedSpace (q.fiber t) :=
    quasiSeparatedSpace_of_quasiSeparated (q.fiberToSpecResidueField t)
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro d
  let W := fiberCohomologyFinrank L.obj q n ⁻¹' Set.Iio d
  change IsOpen W
  refine isOpen_iff_mem_nhds.mpr fun t ht ↦ ?_
  obtain ⟨U, hU, htU, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := T) (U := ⊤) (x := t) (Opens.mem_top t)
  let A := ↥Γ(T, U)
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let v' : Spec (.of A) ⟶ T := hU.fromSpec
  have hv' : IsOpenImmersion v' := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have hrange : Set.range v' = (U : Set T) := hU.range_fromSpec
  obtain ⟨s, hs⟩ : t ∈ Set.range v' := hrange ▸ htU
  obtain ⟨a, ha⟩ := Spec.map_surjective (v' ≫ v)
  let : Algebra R A := a.hom.toAlgebra
  have ha' : v' ≫ v = Spec.algebraMap R A := ha.symm
  let Y := pullback q v'
  let g' : Y ⟶ X := pullback.fst q v'
  let q' : Y ⟶ Spec (.of A) := pullback.snd q v'
  let : Y.Over (Spec (.of A)) := ⟨q'⟩
  have hloc : IsPullback g' q' q v' := IsPullback.of_hasPullback q v'
  have hloc' : IsPullback (g' ≫ g) q' f (Spec.algebraMap R A) :=
    ha' ▸ hloc.paste_horiz h
  have : IsProper (Y ↘ Spec (.of A)) :=
    show IsProper q' from MorphismProperty.of_isPullback hloc hq
  have : Flat (Y ↘ Spec (.of A)) :=
    show Flat q' from MorphismProperty.of_isPullback hloc hflat
  obtain ⟨π', hπ', hφ'⟩ := exists_finite_to_projectiveLine_of_affine_baseChange
    (A := A) (Y := Y) hloc' π
  let L' := (InvertibleSheaf.pullback g').obj L
  have h' := upperSemicontinuous_fiberCohomologyFinrank_of_finite_to_projectiveLine π' L' n
  have hW' : IsOpen (v' ⁻¹' W) := by
    have hEq : fiberCohomologyFinrank L'.obj q' n =
        fiberCohomologyFinrank L.obj q n ∘ v' := by
      funext s
      exact hloc.fiberCohomologyFinrank_baseChange L.obj n s
    have hZ := h'.isOpen_preimage d
    change IsOpen (fiberCohomologyFinrank L'.obj q' n ⁻¹' Set.Iio d) at hZ
    rwa [hEq, Set.preimage_comp] at hZ
  have hQ : IsOpen (v' '' (v' ⁻¹' W)) := v'.isOpenMap _ hW'
  exact Filter.mem_of_superset (hQ.mem_nhds ⟨s, by simpa only [Set.mem_preimage, hs] using ht, hs⟩)
    (Set.image_preimage_subset v' W)

#print axioms upperSemicontinuous_fiberCohomologyFinrank_of_finite_to_projectiveLine_baseChange

end
end GonalityDensity
