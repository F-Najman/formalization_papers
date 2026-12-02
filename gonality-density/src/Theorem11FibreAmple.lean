import Theorem11FibreDegree
import Theorem11PencilField
import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
import TauCeti.AlgebraicGeometry.Curves.HighDegree
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.GlobalGeneration
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero

/-! # Positive degree and ampleness on the field fibres of good reduction -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Order TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open Module (finrank)

namespace Theorem11
noncomputable section
universe u

variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyIntegral (C ↘ Spec (.of k))]

/-- A positive-degree line bundle on a smooth proper geometrically integral curve is
ample over any field. At each closed point, a power provides enough degree for
interpolation at its residue field, even when the point is not rational. -/
theorem isAmple_of_pos_eulerDegree (a : LineBundleClass C)
    (ha : 0 < LineBundleClass.eulerDegree k a) : a.IsAmple := by
  obtain ⟨hI, hDVR, hdim, hF, hk⟩ :=
    InvertibleSheaf.high_degree_hypotheses_of_smooth (k := k) (X := C)
  let : IsIntegral C := hI
  let : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) := hDVR
  let : Fact (∀ x : C, coheight x ≤ 1) := ⟨hdim⟩
  let : Smooth (C ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  let : C.IsCurveOver k := Scheme.IsCurveOver.of_smooth k C
  let : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of k))
  let : CompactSpace C := compactSpace_of_universallyClosed (C ↘ Spec (.of k))
  let : IsNoetherian C := {}
  have := finiteDimensional_cohomology_one_trivial_of_smooth k C
  obtain ⟨g, hg, _⟩ := GonalityDensity.exists_finite_to_projectiveLine_of_isCurveOver k C
  let : IsFinite g := hg
  let B : LineBundleClass (projectiveLine k) :=
    LineBundleClass.mk ⟨Proj.twistingSheaf
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) 1, inferInstance⟩
  have hB : B.IsAmple :=
    TauCeti.SymmetricAlgebra.isAmple_twistingSheaf k (Fin 2 → k) Nat.one_pos
  apply (LineBundleClass.isAmple_iff_forall_isClosed_singleton a).mpr
  intro x hx
  obtain ⟨_, _, A, _, s, hsx, hsA⟩ := (hB.pullback g).exists_isAffineOpen_nonvanishingLocus x
  let y : CodimensionOnePoint C :=
    ⟨x, coheight_eq_of_isClosed_of_smoothOfRelativeDimension (C ↘ Spec (.of k)) hx⟩
  let bound : ℤ := 2 * (finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ)
    - 2 + (C ↘ Spec (.of k)).residueDegree y + LineBundleClass.eulerDegree k (LineBundleClass.mk A)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 bound)
  have hn₀ : 0 < n := by omega
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (a ^ n * (LineBundleClass.mk A)⁻¹)
  have hdeg : L.eulerDegree k =
      n * LineBundleClass.eulerDegree k a - LineBundleClass.eulerDegree k (LineBundleClass.mk A) := by
    rw [← LineBundleClass.eulerDegree_mk, hL, LineBundleClass.eulerDegree_mul_of_smooth,
      ← zpow_natCast, LineBundleClass.eulerDegree_zpow, LineBundleClass.eulerDegree_inv k hdim,
      sub_eq_add_neg]
  have hmul : (n : ℤ) ≤ n * LineBundleClass.eulerDegree k a := by
    exact le_mul_of_one_le_right (by positivity) (by omega)
  obtain ⟨D, ⟨e⟩⟩ := SchemeWeilDivisor.exists_nonempty_iso_sheaf hdim L
  have hD : 2 * (finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
      SchemeWeilDivisor.relativeDegree (C ↘ Spec (.of k)) D - (C ↘ Spec (.of k)).residueDegree y := by
    rw [← InvertibleSheaf.eulerDegree_eq_relativeDegree k hdim e, hdeg]
    dsimp only [bound] at hn
    omega
  obtain ⟨t, htx⟩ := SchemeWeilDivisor.exists_section_mem_nonvanishingLocus_of_high_degree
    k hdim hF hk D y hD
  let N := SchemeWeilDivisor.toInvertibleSheaf hdim D
  let e' : N.obj ≅ L.obj := eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hdim D) ≪≫ e.symm
  let t' := e'.hom.app ⊤ t
  have hxt : x ∈ L.obj.nonvanishingLocus t' := by
    rw [Scheme.Modules.nonvanishingLocus_hom_app]
    exact htx
  let v := Scheme.Modules.tmulRight A.obj t' s
  have hv : (A ⊗ L).obj.nonvanishingLocus v =
      A.obj.nonvanishingLocus s ⊓ L.obj.nonvanishingLocus t' :=
    Scheme.Modules.nonvanishingLocus_tmulRight s t'
  refine ⟨n, hn₀, A ⊗ L, ?_, v, hv ▸ ⟨hsx, hxt⟩, hv ▸ hsA.inf_nonvanishingLocus le_top t'⟩
  rw [LineBundleClass.mk_tensorObj, hL]
  rw [← mul_assoc, mul_comm (LineBundleClass.mk A) (a ^ n), mul_assoc, mul_inv_cancel, mul_one]

/-- A good reduction model over a DVR carries a line bundle ample on every field fibre. -/
theorem exists_lineBundle_ample_on_fieldFibres
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyIntegral f] :
    ∃ L : LineBundleClass X, ∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ Spec (.of R)),
      (LineBundleClass.pullback (pullback.fst f s) L).IsAmple := by
  obtain ⟨L, hL⟩ := exists_lineBundle_positive_on_fieldFibres f
  refine ⟨L, fun k _ s ↦ ?_⟩
  let : (pullback f s).Over (Spec (.of k)) := ⟨pullback.snd f s⟩
  have : IsProper (pullback f s ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (pullback.snd f s))
  have : SmoothOfRelativeDimension 1 (pullback f s ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd f s))
  have : GeometricallyIntegral (pullback f s ↘ Spec (.of k)) :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd f s))
  exact isAmple_of_pos_eulerDegree k _ (hL k s)

#print axioms isAmple_of_pos_eulerDegree
#print axioms exists_lineBundle_ample_on_fieldFibres
end
end Theorem11
