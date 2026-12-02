import DensityCartierProperPullback
import DensityHorizontalCommonRank
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.KrullDimension.ClosedCover

/-!
# Proper Cartier intersections on a curve section

The projected intersection of two ambient divisors is the closed set
to avoid when choosing a curve section. Flatness of the restricted first
divisor sends the generic points of its components to the generic point
of the section. Thus avoiding the projected intersection there suffices
even when the restricted divisor is nonreduced.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

open Scheme Scheme.IdealSheafData

set_option backward.isDefEq.respectTransparency false in
/-- An effective Cartier divisor on an integral Cohen–Macaulay scheme is
Cohen–Macaulay. The stalk dimension drops by one. -/
theorem isCohenMacaulay_effectiveCartier_subscheme {X : Scheme.{u}}
    [IsIntegral X] [X.IsCohenMacaulay] {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    I.subscheme.IsCohenMacaulay := by
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  refine ⟨fun x ↦ ?_⟩
  let y := I.subschemeι x
  let R := X.presheaf.stalk y
  let T := I.subscheme.presheaf.stalk x
  let : Algebra R T := (I.subschemeι.stalkMap x).hom.toAlgebra
  obtain ⟨U, hyU, a, _, ha⟩ := (IdealSheafData.isEffectiveCartier_iff I).mp hI y
  let g : R := X.presheaf.germ U.val y hyU a
  have hker : RingHom.ker (algebraMap R T) = Ideal.ofList [g] := by
    change RingHom.ker (I.subschemeι.stalkMap x).hom = _
    rw [Scheme.Hom.ker_stalkMap_of_isClosedImmersion, IdealSheafData.ker_subschemeι]
    change I.stalkIdeal y = _
    rw [I.stalkIdeal_eq_map U y hyU, ha, Ideal.map_span, Set.image_singleton]
    simp [Ideal.ofList]
    rfl
  exact Module.IsCohenMacaulay.of_surjective_of_ringKrullDim_add_length_eq
    (Scheme.IsCohenMacaulay.isCohenMacaulay_stalk y) (I.subschemeι.stalkMap_surjective x)
    [g] hker (by simpa only [List.length_singleton, Nat.cast_one] using
      ringKrullDim_cartier_subscheme_stalk_add_one hI x)

/-- The image of a finite morphism has the dimension of its source. -/
theorem topologicalKrullDim_range_of_finite {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsFinite f] :
    topologicalKrullDim (Set.range f) = topologicalKrullDim X := by
  have hClosed : IsClosed (Set.range f) := by
    rw [← Set.image_univ]
    exact f.isClosedMap _ isClosed_univ
  have hSurj : Function.Surjective f.toImage := f.toImage_surjective_iff.mpr hClosed
  have : Surjective f.toImage := ⟨hSurj⟩
  have : IsFinite (f.toImage ≫ f.imageι) := f.toImage_imageι.symm ▸ inferInstanceAs (IsFinite f)
  have : IsFinite f.toImage := IsFinite.of_comp f.toImage f.imageι
  have hr : Set.range f.imageι = Set.range f := by
    calc
      Set.range f.imageι = Set.range (⇑f.imageι ∘ ⇑f.toImage) := by
        rw [Set.range_comp, hSurj.range_eq, Set.image_univ]
      _ = Set.range (f.toImage ≫ f.imageι) := rfl
      _ = Set.range f := by rw [f.toImage_imageι]
  rw [← hr, topologicalKrullDim_range_of_isPreimmersion f.imageι]
  exact (f.toImage.topologicalKrullDim_eq_of_isClosedMap_of_surjective f.toImage.isClosedMap).symm

/-- The image on the parameter of the scheme-theoretic intersection with the
first divisor. This describes the bad parameters also for a nonreduced cut. -/
def projectedCartierOverlap {X A : Scheme.{u}} (p : X ⟶ A) (I J : X.IdealSheafData) : Set A :=
  Set.range ((J.comap I.subschemeι).subschemeι ≫ I.subschemeι ≫ p)

theorem isClosed_projectedCartierOverlap {X A : Scheme.{u}} (p : X ⟶ A) (I J : X.IdealSheafData)
    [IsFinite (I.subschemeι ≫ p)] : IsClosed (projectedCartierOverlap p I J) := by
  unfold projectedCartierOverlap
  rw [← Set.image_univ]
  exact ((J.comap I.subschemeι).subschemeι ≫ I.subschemeι ≫ p).isClosedMap _ isClosed_univ

set_option backward.isDefEq.respectTransparency false in
/-- For a proper intersection along a finite first divisor, the projected
bad locus has dimension at most one less than the parameter. -/
theorem topologicalKrullDim_projectedCartierOverlap_le {X A : Scheme.{u}} [IsNoetherian A]
    (p : X ⟶ A) {I J : X.IdealSheafData} [IsFinite (I.subschemeι ≫ p)]
    (hJ : (J.comap I.subschemeι).IsEffectiveCartier) {m : ℕ}
    (hdim : topologicalKrullDim A ≤ ((m + 1 : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim (projectedCartierOverlap p I J) ≤ (m : WithBot ℕ∞) := by
  let D := I.subscheme
  let G := J.comap I.subschemeι
  have : IsNoetherian D := isNoetherian_of_finiteType (I.subschemeι ≫ p)
  have hDdim := (I.subschemeι ≫ p).topologicalKrullDim_le.trans hdim
  have hfinite : topologicalKrullDim D ≠ ⊤ := by
    have hne : ((m + 1 : ℕ) : WithBot ℕ∞) ≠ ⊤ := by
      change ((↑((m + 1 : ℕ) : ℕ∞)) : WithBot ℕ∞) ≠ (↑(⊤ : ℕ∞))
      exact fun h ↦ ENat.natCast_ne_top _ (WithBot.coe_inj.mp h)
    exact ne_top_of_le_ne_top hne hDdim
  unfold projectedCartierOverlap
  rw [topologicalKrullDim_range_of_finite]
  rcases isEmpty_or_nonempty D with hEmpty | hNonempty
  · have : IsEmpty G.subscheme := ⟨fun x ↦ hEmpty.false (G.subschemeι x)⟩
    exact (topologicalKrullDim_zero_of_discreteTopology _).trans (by positivity)
  have hd : topologicalKrullDim G.subscheme < topologicalKrullDim D := by
    rw [← topologicalKrullDim_range_of_isPreimmersion G.subschemeι, G.range_subschemeι]
    have ht := G.support.isClosed.isOpen_compl.topologicalKrullDim_compl_lt
      hJ.dense_support_compl hfinite
    have hcc : (((G.support : Set D)ᶜ)ᶜ) = (G.support : Set D) := by
      ext y
      simp
    rw [hcc] at ht
    exact ht
  have hle : topologicalKrullDim G.subscheme + 1 ≤ ((m + 1 : ℕ) : WithBot ℕ∞) :=
    ENat.WithBot.add_one_le_natCast_iff.mpr (hd.trans_le hDdim)
  exact (ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp
    (by simpa only [Nat.cast_add, Nat.cast_one] using hle)

set_option backward.isDefEq.respectTransparency false in
/-- If the generic point of an integral parameter curve avoids the projected
overlap, the actual intersection on the section is Cartier on the first
divisor. The first divisor is allowed to be reducible or nonreduced. -/
theorem isEffectiveCartier_restricted_overlap_of_generic_avoidance
    {X A Y B : Scheme.{u}} [IsIntegral Y] [Y.IsCohenMacaulay] [IrreducibleSpace B]
    {p : X ⟶ A} {r : Y ⟶ B} {j : Y ⟶ X} {i : B ⟶ A} (hij : j ≫ p = r ≫ i)
    {I J : X.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (hIs : (I.comap j).IsEffectiveCartier) [Flat ((I.comap j).subschemeι ≫ r)]
    (hAvoid : i (genericPoint B) ∉ projectedCartierOverlap p I J) :
    ((J.comap j).comap (I.comap j).subschemeι).IsEffectiveCartier := by
  let Is := I.comap j
  let m := subschemeMap Is I j (I.le_map_comap j)
  have hm : m ≫ I.subschemeι = Is.subschemeι ≫ j := subschemeMap_subschemeι _ _ _ _
  have : Is.subscheme.IsCohenMacaulay := isCohenMacaulay_effectiveCartier_subscheme hIs
  have hge (x : Is.subscheme) (hx : x ∈ genericPoints Is.subscheme) :
      (Is.subschemeι ≫ r) x = genericPoint B := by
    have hmem := (Flat.generalizingMap (Is.subschemeι ≫ r)).mapsTo_genericPoints
      (Is.subschemeι ≫ r).continuous hx
    have hG := TauCeti.bijOn_closure_singleton_genericPoints.mapsTo hmem
    rw [irreducibleComponents_eq_singleton] at hG
    have hη : IsGenericPoint ((Is.subschemeι ≫ r) x) (Set.univ : Set B) :=
      Set.mem_singleton_iff.mp hG
    exact hη.eq (genericPoint_spec B)
  rw [← comap_comp]
  apply hJ.comap_of_avoids_irreducibleComponents
  intro Z hZ
  obtain ⟨x, hx, rfl⟩ := TauCeti.bijOn_closure_singleton_genericPoints.surjOn hZ
  refine ⟨x, subset_closure (Set.mem_singleton _), fun hbad ↦ hAvoid ?_⟩
  let G := J.comap I.subschemeι
  have hmem : m x ∈ G.support := by
    rw [show G = J.comap I.subschemeι from rfl, support_comap]
    change I.subschemeι (m x) ∈ J.support
    rw [← Scheme.Hom.comp_apply, hm]
    exact hbad
  change m x ∈ (G.support : Set I.subscheme) at hmem
  rw [← G.range_subschemeι] at hmem
  obtain ⟨z, hz⟩ := hmem
  refine ⟨z, ?_⟩
  change p (I.subschemeι (G.subschemeι z)) = _
  rw [hz]
  change ((m ≫ I.subschemeι) ≫ p) x = _
  rw [hm, Category.assoc, hij, ← Category.assoc, Scheme.Hom.comp_apply, hge x hx]

/-- A closed bad locus whose inverse image has dimension at most zero on an
integral curve cannot contain its generic point. -/
theorem genericPoint_avoids_closed_preimage_of_dim_le_zero {A B : Scheme.{u}}
    [IrreducibleSpace B] (i : B ⟶ A) {Z : Set A} (hZ : IsClosed Z)
    (hB : topologicalKrullDim B = 1) (hDim : topologicalKrullDim ↥(i ⁻¹' Z) ≤ 0) :
    i (genericPoint B) ∉ Z := by
  intro h
  have hc : IsClosed (i ⁻¹' Z) := hZ.preimage i.continuous
  have he : i ⁻¹' Z = Set.univ := Set.eq_univ_of_forall fun x ↦
    (genericPoint_specializes x).mem_closed hc h
  rw [he, (Homeomorph.Set.univ B).isHomeomorph.topologicalKrullDim_eq, hB] at hDim
  norm_num at hDim

end
end GonalityDensity

#print axioms GonalityDensity.isCohenMacaulay_effectiveCartier_subscheme
#print axioms GonalityDensity.topologicalKrullDim_projectedCartierOverlap_le
#print axioms GonalityDensity.isEffectiveCartier_restricted_overlap_of_generic_avoidance
#print axioms GonalityDensity.genericPoint_avoids_closed_preimage_of_dim_le_zero
