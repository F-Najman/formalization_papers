import DensityPicardNonspecialUniversal
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Upper semicontinuity of the fibre cohomology of a relative line bundle

The semicontinuity theorem for line bundles on a flat curve finite over the
projective line computes the same dimensions as the usual residue fibres.
These dimensions agree with those on every geometric fibre.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry Scheme Scheme.Modules
open Module (finrank)

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
/-- On a field base the dimension of residue-fibre cohomology is the
dimension of cohomology of the entire curve. -/
theorem fiberCohomologyFinrank_eq_finrank_of_field
    {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] (M : Y.Modules) [M.IsQuasicoherent]
    (n : ℕ) (x : Spec (.of k)) :
    fiberCohomologyFinrank M (Y ↘ Spec (.of k)) n x = finrank k (Cohomology M n) := by
  let q := Y ↘ Spec (.of k)
  let K := (Spec (.of k)).residueField x
  obtain ⟨a, ha⟩ := Spec.map_surjective ((Spec (.of k)).fromSpecResidueField x)
  let : Algebra k K := a.hom.toAlgebra
  let _ := q.fiberOverSpecResidueField x
  have ha' : Spec.algebraMap k K = (Spec (.of k)).fromSpecResidueField x := ha
  have h : IsPullback (q.fiberι x) (q.fiber x ↘ Spec (.of K)) q (Spec.algebraMap k K) := by
    rw [ha']
    exact IsPullback.of_hasPullback q ((Spec (.of k)).fromSpecResidueField x)
  have : CompactSpace ↥Y := QuasiCompact.compactSpace_of_compactSpace q
  have : QuasiSeparatedSpace ↥Y := quasiSeparatedSpace_of_quasiSeparated q
  exact finrank_cohomology_pullback_eq_of_isPullback h M n

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- Fibre cohomology agrees with cohomology on a geometric field test. -/
theorem fiberCohomologyFinrank_eq_of_field_pullback
    {T Y Z : Scheme.{u}} {q : Y ⟶ T} [IsProper q]
    {K : Type u} [Field K] [Z.Over (Spec (.of K))] {a : Spec (.of K) ⟶ T}
    {m : Z ⟶ Y} (h : IsPullback m (Z ↘ Spec (.of K)) q a)
    (L : Y.Modules) [L.IsQuasicoherent] (n : ℕ) (t : Spec (.of K)) :
    fiberCohomologyFinrank L q n (a t) =
      finrank K (Cohomology ((Scheme.Modules.pullback m).obj L) n) := by
  let q' := Z ↘ Spec (.of K)
  have : IsProper q' := MorphismProperty.of_isPullback h inferInstance
  have : CompactSpace ↥(q.fiber (a t)) :=
    QuasiCompact.compactSpace_of_compactSpace
      (pullback.snd q (T.fromSpecResidueField (a t)))
  have : QuasiSeparatedSpace ↥(q.fiber (a t)) := quasiSeparatedSpace_of_quasiSeparated
    (pullback.snd q (T.fromSpecResidueField (a t)))
  rw [← h.fiberCohomologyFinrank_baseChange L n t]
  exact fiberCohomologyFinrank_eq_finrank_of_field ((Scheme.Modules.pullback m).obj L) n t

section FiniteCurve

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {Y : Scheme.{u}}
  [Y.Over (Spec (.of R))] [IsProper (Y ↘ Spec (.of R))] [Flat (Y ↘ Spec (.of R))]
  (π : Y ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]

local notation "q" => Y ↘ Spec (CommRingCat.of R)

include π in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- Upper semicontinuity of fibre cohomology dimensions for a line bundle
on a flat proper curve finite over the projective line. -/
theorem upperSemicontinuous_fiberCohomologyFinrank_of_finite_to_projectiveLine
    (L : InvertibleSheaf Y) (n : ℕ) :
    UpperSemicontinuous (fiberCohomologyFinrank L.obj q n) := by
  have : CompactSpace ↥Y := QuasiCompact.compactSpace_of_compactSpace q
  have : IsSeparated (terminal.from Y) := by
    rw [← terminal.comp_from q]
    infer_instance
  have hf (i : ℕ) : Module.Finite R (Cohomology L.obj i) :=
    finite_cohomology_of_isFinite_to_projectiveLine R π L.obj i
  have h := upperSemicontinuous_finrank_cohomology_fiber (R := R) L.obj
    (invertibleSheaf_flat_baseStalk L) hf n
  change UpperSemicontinuous (fun p : PrimeSpectrum R ↦ fiberCohomologyFinrank L.obj q n p)
  convert h using 1
  funext p
  let k := p.asIdeal.ResidueField
  let j := Spec.algebraMap R k
  let e := Scheme.Spec.residueFieldIso (.of R) p
  have hj : Spec.map e.hom ≫ (Spec (.of R)).fromSpecResidueField p = j := by
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) p,
      ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  have hpoint : j (default : Spec (.of k)) = p := by
    rw [← hj, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  let Z := pullback q j
  let : Z.Over (Spec (.of k)) := ⟨pullback.snd q j⟩
  have hpb : IsPullback (pullback.fst q j) (Z ↘ Spec (.of k)) q j := .of_hasPullback _ _
  have hdim := fiberCohomologyFinrank_eq_of_field_pullback hpb L.obj n (default : Spec (.of k))
  rw [hpoint] at hdim
  exact hdim

end FiniteCurve

#print axioms fiberCohomologyFinrank_eq_finrank_of_field
#print axioms fiberCohomologyFinrank_eq_of_field_pullback
#print axioms upperSemicontinuous_fiberCohomologyFinrank_of_finite_to_projectiveLine

end
end GonalityDensity
