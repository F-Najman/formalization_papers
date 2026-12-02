import DensityMordellLangAbelianImage
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Morphisms through a connected-fibre factor

A map into a scheme finite over the target of a geometrically connected
fibration is constant on its fibres. This gives effective descent over an
algebraically closed field when the actual kernel pair is reduced.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Topology
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

/-- A morphism compatible with a map through a quasi-finite target has equal
values on a geometrically connected fibre. -/
theorem apply_eq_of_connected_fibre_of_quasiFinite {X P W Y : Scheme.{u}}
    (q : X ⟶ P) [GeometricallyConnected q] (r : W ⟶ Y) [LocallyQuasiFinite r]
    (e : X ⟶ W) (b : P ⟶ Y) (h : e ≫ r = q ≫ b)
    {x y : X} (hxy : q x = q y) : e x = e y := by
  let S : Set X := q ⁻¹' {q x}
  let T : Set W := r ⁻¹' {b (q x)}
  have hS : _root_.IsPreconnected S := (q.isConnected_preimage_singleton _).isPreconnected
  have hT : _root_.IsDiscrete T := r.isDiscrete_preimage_singleton _
  have hMap : Set.MapsTo e S T := by
    intro z hz
    have hz' : q z = q x := hz
    have w := congrArg (fun a : X ⟶ Y ↦ a z) h
    change r (e z) = b (q x)
    simpa only [Scheme.Hom.comp_apply, hz'] using w
  exact hS.constant_of_mapsTo hT e.continuous.continuousOn hMap rfl hxy.symm

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over B)

private theorem evaluateSection_inj (X : Over B) :
    Function.Injective (evaluateSection (P := X)) := by
  intro s t hst
  apply Over.OverMorphism.ext
  have hS : s.left ≫ X.hom = 𝟙 B := s.w.trans Over.tensorUnit_hom
  have hT : t.left ≫ X.hom = 𝟙 B := t.w.trans Over.tensorUnit_hom
  have hi : (𝟙 B) (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint k :=
    Subsingleton.elim _ _
  have h := (comp_eq_comp_iff_of_section hS hT (𝟙 B) (IsLocalRing.closedPoint k)).mpr
    (by simpa only [hi, evaluateSection] using hst)
  simpa only [Category.id_comp] using h

set_option backward.isDefEq.respectTransparency false in
private theorem hom_eq_of_sections [IsAlgClosed k] {X W : Over B}
    [IsReduced X.left] [LocallyOfFiniteType X.hom] [IsSeparated W.hom]
    (f g : X ⟶ W) (h : ∀ s : U ⟶ X, s ≫ f = s ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  let t (x : closedPoints X.left) : U ⟶ X :=
    Over.homMk (pointOfClosedPoint X.hom x.val x.property)
      (pointOfClosedPoint_comp _ _ _)
  have hDense : Dense (closedPoints X.left) := by
    rw [dense_iff_closure_eq]
    simpa only [Set.univ_inter, closure_univ] using
      (JacobsonSpace.closure_inter_closedPoints_eq_closure (X := X.left)
        (S := Set.univ) isClosed_univ.isLocallyClosed)
  have h' : Dense (⋃ x : closedPoints X.left, Set.range (t x).left) := by
    apply hDense.mono
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, IsLocalRing.closedPoint k, ?_⟩
    exact pointOfClosedPoint_apply _ _ _ _
  apply ext_of_dense_iUnion_range_of_isSeparated W.hom (f.w.trans g.w.symm)
    (fun x ↦ (t x).left) h'
  exact fun x ↦ congrArg Over.Hom.left (h (t x))

set_option backward.isDefEq.respectTransparency false in
private theorem section_comp_eq_connected_factor
    {X P W Y : Over B} (q : X ⟶ P) [GeometricallyConnected q.left]
    (r : W ⟶ Y) [LocallyQuasiFinite r.left]
    (e : X ⟶ W) (b : P ⟶ Y) (h : e ≫ r = q ≫ b)
    {x y : U ⟶ X} (hxy : x ≫ q = y ≫ q) : x ≫ e = y ≫ e := by
  have hComm : e.left ≫ r.left = q.left ≫ b.left := congrArg Over.Hom.left h
  have hxy' : q.left (evaluateSection x) = q.left (evaluateSection y) := by
    rw [← evaluateSection_comp, ← evaluateSection_comp, hxy]
  have hVal := apply_eq_of_connected_fibre_of_quasiFinite q.left r.left e.left b.left hComm hxy'
  apply evaluateSection_inj W
  rw [evaluateSection_comp, evaluateSection_comp]
  exact hVal

set_option backward.isDefEq.respectTransparency false in
private theorem parallel_comp_eq_connected_factor [PerfectField k]
    {T X P W Y : Over B} [IsReduced T.left] [LocallyOfFiniteType T.hom] [IsSeparated W.hom]
    (q : X ⟶ P) [GeometricallyConnected q.left] (r : W ⟶ Y) [LocallyQuasiFinite r.left]
    (e : X ⟶ W) (b : P ⟶ Y) (h : e ≫ r = q ≫ b)
    (s t : T ⟶ X) (hst : s ≫ q = t ≫ q) : s ≫ e = t ≫ e := by
  let kbar := AlgebraicClosure k
  let g := Spec.algebraMap k kbar
  let F := Over.pullback g
  have hFlat : Flat g := inferInstanceAs (Flat (Spec.algebraMap k kbar))
  have hSurj : Surjective g := inferInstanceAs (Surjective (Spec.algebraMap k kbar))
  have hQC : QuasiCompact g := inferInstanceAs (QuasiCompact (Spec.algebraMap k kbar))
  have hEpi (Z : Scheme.{u}) (p : Z ⟶ B) : Epi (pullback.fst p g) := inferInstance
  have hFaithful : F.Faithful := inferInstanceAs ((Over.pullback g).Faithful)
  have hGeomRed : GeometricallyReduced T.hom := geometricallyReduced_of_perfectField T.hom
  have hRed : IsReduced (F.obj T).left := inferInstanceAs (IsReduced (pullback T.hom g))
  have hType : LocallyOfFiniteType (F.obj T).hom := inferInstanceAs
    (LocallyOfFiniteType (pullback.snd T.hom g))
  have hSep : IsSeparated (F.obj W).hom := inferInstanceAs (IsSeparated (pullback.snd W.hom g))
  have hConnected : GeometricallyConnected (F.map q).left :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected)
      (Over.isPullback_pullback_map_left _ q).flip (inferInstanceAs (GeometricallyConnected q.left))
  have hQF : LocallyQuasiFinite (F.map r).left :=
    MorphismProperty.of_isPullback (P := @LocallyQuasiFinite)
      (Over.isPullback_pullback_map_left _ r).flip (inferInstanceAs (LocallyQuasiFinite r.left))
  have hF : F.map e ≫ F.map r = F.map q ≫ F.map b := by
    simpa only [F.map_comp] using congrArg (fun v ↦ F.map v) h
  have hFst : F.map s ≫ F.map q = F.map t ≫ F.map q := by
    simpa only [F.map_comp] using congrArg (fun v ↦ F.map v) hst
  apply F.map_injective
  rw [F.map_comp, F.map_comp]
  apply hom_eq_of_sections
  intro u
  rw [← Category.assoc, ← Category.assoc]
  exact section_comp_eq_connected_factor (F.map q) (F.map r) (F.map e) (F.map b) hF
    (by simpa only [Category.assoc] using congrArg (fun v ↦ u ≫ v) hFst)

set_option backward.isDefEq.respectTransparency false in
/-- Descent of a map through a geometrically connected effective epimorphism,
when the compatible target map is quasi-finite. -/
theorem existsUnique_lift_connected_factor [PerfectField k]
    {X P W Y : Over B} (q : X ⟶ P) [GeometricallyConnected q.left] [EffectiveEpi q]
    (r : W ⟶ Y) [LocallyQuasiFinite r.left]
    (e : X ⟶ W) (b : P ⟶ Y) (h : e ≫ r = q ≫ b)
    [IsReduced (pullback q q).left] [LocallyOfFiniteType (pullback q q).hom]
    [IsSeparated W.hom] :
    ∃! d : P ⟶ W, q ≫ d = e := by
  let a := pullback.fst q q
  let b' := pullback.snd q q
  have hp : a ≫ e = b' ≫ e :=
    parallel_comp_eq_connected_factor q r e b h a b' pullback.condition
  have he {Z : Over B} (z₁ z₂ : Z ⟶ X) (hz : z₁ ≫ q = z₂ ≫ q) :
      z₁ ≫ e = z₂ ≫ e := by
    let w := pullback.lift z₁ z₂ hz
    simpa only [← Category.assoc, a, b', w, pullback.lift_fst, pullback.lift_snd] using
      congrArg (fun v ↦ w ≫ v) hp
  exact ⟨EffectiveEpi.desc q e he, EffectiveEpi.fac q e he, EffectiveEpi.uniq q e he⟩

end
end GonalityDensity

#print axioms GonalityDensity.apply_eq_of_connected_fibre_of_quasiFinite
#print axioms GonalityDensity.existsUnique_lift_connected_factor
