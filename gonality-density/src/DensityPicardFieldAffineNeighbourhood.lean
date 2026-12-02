import DensityPicardAffineOpenFiniteFieldStage
import DensityPicardGeometricAffineNeighbourhood
import DensityPicardQuasiAffineNeighbourhoodDescent
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# Quasi-affine neighbourhoods on an abelian scheme over a field

Over an algebraic closure, the common affine neighbourhood of
finitely many lifts of closed points is defined at a finite stage.
Taking the saturated interior there gives a quasi-affine neighbourhood
of the original points.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- The lifts of a closed point over an arbitrary coefficient field
extension form a finite set. -/
theorem finite_preimage_closed_point_of_fieldExtension
    {k L : Type u} [Field k] [Field L] [Algebra k L] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) (hx : IsClosed ({x} : Set X)) :
    (pullback.snd (Spec.algebraMap k L) f ⁻¹' ({x} : Set X)).Finite := by
  let p := Spec.algebraMap k L
  let q := X.fromSpecResidueField x
  have : IsClosedImmersion q := isClosed_singleton_iff_isClosedImmersion.mp hx
  have : IsFinite (q ≫ f) := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  let Z := pullback p (q ≫ f)
  let r : Z ⟶ Spec (.of L) := pullback.fst p (q ≫ f)
  have : IsFinite r := inferInstanceAs (IsFinite (pullback.fst p (q ≫ f)))
  have hpb := (IsPullback.of_hasPullback p (q ≫ f)).of_right' (IsPullback.of_hasPullback p f)
  have hr := Scheme.Pullback.range_fst_of_isPullback hpb
  rw [Scheme.range_fromSpecResidueField] at hr
  have hU : r ⁻¹' {(default : Spec (.of L))} = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ Subsingleton.elim (r z) default
  have hF := r.finite_preimage_singleton (default : Spec (.of L))
  have : Finite Z := Set.finite_univ_iff.mp (hU ▸ hF)
  rw [← hr]
  exact Set.finite_range _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- Any finite set of points on an abelian scheme over a field has
a common quasi-affine open neighbourhood. -/
theorem exists_quasiAffineOpen_containing_finite_points_on_abelianScheme_over_field
    {k : Type u} [Field k] (A : AbelianScheme (Spec (.of k)))
    (E : Set A.toScheme) (hE : E.Finite) :
    ∃ U : A.toScheme.Opens, U.toScheme.IsQuasiAffine ∧ E ⊆ (U : Set A.toScheme) := by
  classical
  let X := A.toScheme
  let f := A.toOver.hom
  let L := AlgebraicClosure k
  let p := Spec.algebraMap k L
  let q := pullback.snd p f
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hclosed (x : E) : ∃ y : X, IsClosed {y} ∧ x.val ⤳ y := by
    obtain ⟨y, hy, hy'⟩ := nonempty_inter_closedPoints
      (Z := closure ({x.val} : Set X)) ⟨x.val, subset_closure (Set.mem_singleton _)⟩
      isClosed_closure.isLocallyClosed
    exact ⟨y, mem_closedPoints_iff.mp hy', specializes_iff_mem_closure.mpr hy⟩
  choose y hy hyx using hclosed
  let F : Set X := Set.range y
  have : Finite E := hE.to_subtype
  have hF : F.Finite := Set.finite_range _
  have hB : (q ⁻¹' F).Finite :=
    hF.preimage' fun v hv ↦ by
      obtain ⟨a, rfl⟩ := hv
      exact finite_preimage_closed_point_of_fieldExtension f (y a) (hy a)
  let J := A.baseChange p
  let e := pullbackSymmetry p f
  let b (z : q ⁻¹' F) : J.toScheme := e.hom z.val
  have : Finite (q ⁻¹' F) := hB.to_subtype
  obtain ⟨U, hU, hb⟩ := exists_affineOpen_containing_finite_points_on_geometric_group b
  have : IsIso e.hom := inferInstance
  let U₀ := e.hom ⁻¹ᵁ U
  have hU₀ : IsAffineOpen U₀ := hU.preimage e.hom
  have hU₀F : q ⁻¹' F ⊆ (U₀ : Set ↥(pullback p f : Scheme.{u})) := fun x hx ↦ hb ⟨x, hx⟩
  obtain ⟨K, V, hV, g, hgs, hg, hgV⟩ := exists_affineOpen_at_finite_algebraic_subextension k L f U₀ hU₀
  let p' := Spec.algebraMap k K.val
  let e' := pullbackSymmetry f p'
  let V' := e'.hom ⁻¹ᵁ V
  have hV' : IsAffineOpen V' := hV.preimage e'.hom
  have : IsAffine V'.toScheme := hV'
  have hVF : pullback.fst f p' ⁻¹' F ⊆ (V' : Set ↥(pullback f p' : Scheme.{u})) := by
    intro a ha
    obtain ⟨w, hw⟩ := hgs.surj (e'.hom a)
    have hq : q w = pullback.fst f p' a := by
      change (pullback.snd (Spec.algebraMap k L) f) w = pullback.fst f p' a
      rw [← hg, Scheme.Hom.comp_apply, hw, ← Scheme.Hom.comp_apply, pullbackSymmetry_hom_comp_snd]
    have hu := hU₀F (show q w ∈ F by rw [hq]; exact ha)
    rw [← hgV] at hu
    change g w ∈ V at hu
    change e'.hom a ∈ V
    exact hw ▸ hu
  have hK : Module.Finite k K.val := K.property
  have : IsFinite p' := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hK)
  have : Flat p' := inferInstanceAs (Flat (Spec.algebraMap k K.val))
  have : Surjective p' := ⟨fun v ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  have hNoeth {T : Type u} [Field T] {Z : Scheme.{u}} (a : Z ⟶ Spec (.of T)) [IsProper a] :
      NoetherianSpace Z := by
    have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian a
    have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace a
    have : IsNoetherian Z := ⟨⟩
    infer_instance
  have : NoetherianSpace X := hNoeth f
  have : NoetherianSpace (pullback f p' : Scheme.{u}) := hNoeth (pullback.snd f p')
  obtain ⟨W, hW, hWF⟩ := exists_quasiAffineOpen_containing_of_finiteFlat_baseChange p' f F V' hVF
  refine ⟨W, hW, fun x hx ↦ ?_⟩
  exact (hyx ⟨x, hx⟩).mem_open W.isOpen (hWF ⟨⟨x, hx⟩, rfl⟩)

#print axioms exists_quasiAffineOpen_containing_finite_points_on_abelianScheme_over_field
#print axioms finite_preimage_closed_point_of_fieldExtension

end
end GonalityDensity
