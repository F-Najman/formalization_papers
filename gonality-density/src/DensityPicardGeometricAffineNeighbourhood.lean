import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.CategoryTheory.Monoidal.Grp.Translation

/-!
# One affine neighbourhood for finitely many geometric group points

On a smooth geometrically connected group over an algebraically closed
field, choose a common translate of one affine open. A point can be
tested using any closed specialization, so the neighbourhood also
contains finitely many arbitrary scheme points.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

section Translation

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] {G : C} [GrpObj G]

private def rightTranslationForChart (x : 𝟙_ C ⟶ G) : G ≅ G where
  hom := 𝟙 G * (toUnit G ≫ x)
  inv := 𝟙 G * (toUnit G ≫ x⁻¹)
  hom_inv_id := by simp [MonObj.comp_mul, GrpObj.comp_inv, _root_.mul_assoc]
  inv_hom_id := by simp [MonObj.comp_mul, GrpObj.comp_inv, _root_.mul_assoc]

private theorem comp_rightTranslationForChart_hom {Y : C} (a : Y ⟶ G) (x : 𝟙_ C ⟶ G) :
    a ≫ (rightTranslationForChart x).hom = a * (toUnit Y ≫ x) := by
  simp [rightTranslationForChart, MonObj.comp_mul]

private theorem left_rightTranslation_eq (x y : 𝟙_ C ⟶ G) :
    x ≫ (leftTranslation y).hom = y ≫ (rightTranslationForChart x).hom := by
  rw [comp_leftTranslation_hom, comp_rightTranslationForChart_hom]
  simp

end Translation

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A finite set of arbitrary points on a smooth geometrically connected
group over an algebraically closed field can be translated simultaneously
into any chosen nonempty open. -/
theorem exists_translation_into_open_on_geometric_group
    {k : Type u} [Field k] [IsAlgClosed k] {G : Over (Spec (.of k))}
    [GrpObj G] [Smooth G.hom] [GeometricallyConnected G.hom]
    {I : Type*} [Finite I] (x : I → G.left) (U : G.left.Opens)
    (hU : (U : Set G.left).Nonempty) :
    ∃ t : 𝟙_ (Over (Spec (.of k))) ⟶ G, ∀ i, (leftTranslation t).hom.left (x i) ∈ U := by
  classical
  let S := Spec (CommRingCat.of k)
  have : IsIntegral G.left := GeometricallyIntegral.isIntegral_of_subsingleton G.hom
  obtain ⟨x₀, hU₀⟩ := hU
  have exists_specialization (i : I) : ∃ w : 𝟙_ (Over S) ⟶ G,
      x i ⤳ w.left (IsLocalRing.closedPoint k) := by
    obtain ⟨w, hw, hw'⟩ := (isClosed_closure (s := {x i})).isLocallyClosed.exists_rationalPoint_mem
      G.hom ⟨x i, subset_closure (Set.mem_singleton _)⟩
    let w' : 𝟙_ (Over S) ⟶ G := Over.homMk w (hw.trans Over.tensorUnit_hom.symm)
    exact ⟨w', specializes_iff_mem_closure.mpr hw'⟩
  choose w hw using exists_specialization
  let W (i : I) : G.left.Opens := (rightTranslationForChart (w i)).hom.left ⁻¹ᵁ U
  have hW (i : I) : (W i : Set G.left).Nonempty := by
    have : IsIso (rightTranslationForChart (w i)).hom.left :=
      (Over.forget S).map_isIso (rightTranslationForChart (w i)).hom
    obtain ⟨v, hv⟩ := (rightTranslationForChart (w i)).hom.left.surjective x₀
    exact ⟨v, by change (rightTranslationForChart (w i)).hom.left v ∈ U; rw [hv]; exact hU₀⟩
  let : Fintype I := Fintype.ofFinite I
  have hInter (J : Finset I) : ((J.inf W : G.left.Opens) : Set G.left).Nonempty := by
    induction J using Finset.induction_on with
    | empty => exact ⟨x₀, by simp⟩
    | insert i J hi ih =>
      rw [Finset.inf_insert]
      simpa only [Opens.coe_inf, Set.inter_comm] using
        ((W i).isOpen.dense (hW i)).inter_open_nonempty _ ((J.inf W).isOpen) ih
  let V := Finset.univ.inf W
  obtain ⟨t, ht, ht'⟩ := V.isOpen.isLocallyClosed.exists_rationalPoint_mem G.hom (hInter Finset.univ)
  let t' : 𝟙_ (Over S) ⟶ G := Over.homMk t (ht.trans Over.tensorUnit_hom.symm)
  let m := (leftTranslation t').hom.left
  refine ⟨t', fun i ↦ ?_⟩
  apply (hw i).mem_open (m ⁻¹ᵁ U).isOpen
  have hV (i : I) : V ≤ W i := Finset.inf_le (Finset.mem_univ i)
  have htW := hV i ht'
  have he : (w i).left ≫ m = t'.left ≫ (rightTranslationForChart (w i)).hom.left :=
    congrArg Over.Hom.left (left_rightTranslation_eq (w i) t')
  change m ((w i).left (IsLocalRing.closedPoint k)) ∈ U
  rw [← Scheme.Hom.comp_apply, he]
  exact htW

set_option backward.isDefEq.respectTransparency false in
/-- A finite set of points on a smooth geometrically connected group
over an algebraically closed field fits in one affine open. -/
theorem exists_affineOpen_containing_finite_points_on_geometric_group
    {k : Type u} [Field k] [IsAlgClosed k] {G : Over (Spec (.of k))}
    [GrpObj G] [Smooth G.hom] [GeometricallyConnected G.hom]
    {I : Type*} [Finite I] (x : I → G.left) :
    ∃ U : G.left.Opens, IsAffineOpen U ∧ ∀ i, x i ∈ U := by
  let x₀ := η[G].left (IsLocalRing.closedPoint k)
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x₀)
  obtain ⟨t, ht⟩ := exists_translation_into_open_on_geometric_group x U ⟨x₀, hx⟩
  have : IsIso (leftTranslation t).hom.left :=
    (Over.forget (Spec (.of k))).map_isIso (leftTranslation t).hom
  exact ⟨_, hU.preimage _, ht⟩

#print axioms exists_translation_into_open_on_geometric_group
#print axioms exists_affineOpen_containing_finite_points_on_geometric_group

end
end GonalityDensity
