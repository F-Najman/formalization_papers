import TauCeti.CategoryTheory.Comma.Over
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.Constructible.Basic

/-! # Closedness of an immersion spreads away from a constructible bad locus -/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Topology

namespace GonalityDensity

universe u

noncomputable section

/-- A constructible subset avoiding the generic point also has closure avoiding it. -/
theorem genericPoint_notMem_closure_of_constructible {S : Type*}
    [TopologicalSpace S] [IrreducibleSpace S] [QuasiSober S]
    {C : Set S} (hC : IsConstructible C) (hη : genericPoint S ∉ C) :
    genericPoint S ∉ closure C := by
  intro h
  have hDense : Dense C := by
    rw [dense_iff_closure_eq, ← Set.univ_subset_iff, ← genericPoint_closure]
    exact (closure_mono (Set.singleton_subset_iff.mpr h)).trans isClosed_closure.closure_subset
  obtain ⟨x, hx⟩ := (hC.dense_interior hDense).nonempty
  exact hη (interior_subset ((genericPoint_specializes x).mem_open isOpen_interior hx))

theorem isConstructible_of_isClosed_of_noetherian {T : Type*}
    [TopologicalSpace T] [NoetherianSpace T] {C : Set T} (hC : IsClosed C) :
    IsConstructible C := by
  simpa only [compl_compl] using
    ((NoetherianSpace.isCompact (Cᶜ)).isConstructible hC.isOpen_compl).compl

set_option backward.isDefEq.respectTransparency false in
/-- The pullback of the topological closure of the image of a quasi-compact immersion coincides
with the image after a flat base change on which the immersion is closed. -/
private theorem preimage_closure_range_eq_of_flat_of_isClosedImmersion
    {X Y T : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] (j : T ⟶ Y) [Flat j]
    [IsClosedImmersion (pullback.snd f j)] :
    j ⁻¹' closure (Set.range f) = j ⁻¹' Set.range f := by
  rw [← f.range_imageι, ← Scheme.Pullback.range_snd, ← Scheme.Pullback.range_snd]
  calc
    Set.range (pullback.snd f.imageι j) =
        Set.range ((f.imagePullbackIso j).hom ≫ pullback.snd f.imageι j) := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
        Set.range_eq_univ.mpr (f.imagePullbackIso j).hom.surjective, Set.image_univ]
    _ = Set.range (pullback.snd f j) := by
      rw [f.imagePullbackIso_hom_snd, (pullback.snd f j).range_imageι,
        (pullback.snd f j).isClosedEmbedding.isClosed_range.closure_eq]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- An immersion of finite-type schemes over a Noetherian integral base which is closed
on the generic fibre becomes closed over an open neighbourhood of the generic point. -/
theorem exists_open_baseChange_closedImmersion_of_generic
    {S T : Scheme.{u}} [IrreducibleSpace S] [IsNoetherian S]
    (a : T ⟶ S) [Flat a] (ha : Set.range a = {genericPoint S})
    {X Y : Over S} (f : X ⟶ Y) [IsImmersion f.left] [QuasiCompact f.left]
    [IsNoetherian Y.left] [LocallyOfFinitePresentation Y.hom] [QuasiCompact Y.hom]
    (hF : IsClosedImmersion ((Over.pullback a).map f).left) :
    ∃ V : S.Opens, genericPoint S ∈ V ∧
      IsClosedImmersion ((Over.pullback V.ι).map f).left := by
  let j := pullback.fst Y.hom a
  let C := closure (Set.range f.left) \ Set.range f.left
  have hRange : IsConstructible (Set.range f.left) := by
    obtain ⟨U, F, hU, hF', hEq⟩ := f.left.isLocallyClosed_range
    simpa only [hEq] using ((NoetherianSpace.isCompact U).isConstructible hU).inter
      (isConstructible_of_isClosed_of_noetherian hF')
  have hC : IsConstructible C :=
    (isConstructible_of_isClosed_of_noetherian isClosed_closure).sdiff hRange
  have hIm : IsConstructible (Y.hom '' C) := Y.hom.isConstructible_image hC
  have hFlat : Flat j := inferInstanceAs (Flat (pullback.fst Y.hom a))
  have hs := (Over.isPullback_pullback_map_left a f).flip
  have hClosed : IsClosedImmersion (pullback.snd f.left j) := by
    apply (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion
      hs.isoPullback.hom (pullback.snd f.left j)).mp
    rwa [hs.isoPullback_hom_snd]
  have hPre := preimage_closure_range_eq_of_flat_of_isClosedImmersion f.left j
  have hAvoid : genericPoint S ∉ Y.hom '' C := by
    rintro ⟨y, hy, hη⟩
    have hu : genericPoint S ∈ Set.range a := ha.symm ▸ Set.mem_singleton _
    obtain ⟨w, hw⟩ := hu
    obtain ⟨v, hv, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := Y.hom) (g := a) y w
      (hη.trans hw.symm)
    have hy' : v ∈ j ⁻¹' closure (Set.range f.left) := by
      change pullback.fst Y.hom a v ∈ closure (Set.range f.left)
      rw [hv]
      exact hy.1
    rw [hPre] at hy'
    apply hy.2
    simpa only [Set.mem_preimage, j, hv] using hy'
  let V : S.Opens := ⟨(closure (Y.hom '' C))ᶜ, isClosed_closure.isOpen_compl⟩
  have hηV : genericPoint S ∈ V := genericPoint_notMem_closure_of_constructible hIm hAvoid
  have hI : IsImmersion ((Over.pullback V.ι).map f).left :=
    MorphismProperty.of_isPullback (P := @IsImmersion)
      (Over.isPullback_pullback_map_left V.ι f).flip inferInstance
  refine ⟨V, hηV, IsClosedImmersion.of_isPreimmersion _ ?_⟩
  let jV := pullback.fst Y.hom V.ι
  rw [Scheme.Pullback.range_snd_of_isPullback (Over.isPullback_pullback_map_left V.ι f).flip]
  have hEq : jV ⁻¹' Set.range f.left = jV ⁻¹' closure (Set.range f.left) := by
    apply Set.Subset.antisymm (Set.preimage_mono subset_closure)
    intro v hv
    by_contra hn
    have hbad : Y.hom (jV v) ∈ Y.hom '' C := ⟨jV v, ⟨hv, hn⟩, rfl⟩
    have hV : Y.hom (jV v) ∈ V := by
      change Y.hom (pullback.fst Y.hom V.ι v) ∈ V
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      exact (pullback.snd Y.hom V.ι v).property
    exact hV (subset_closure hbad)
  change IsClosed (jV ⁻¹' Set.range f.left)
  rw [hEq]
  exact isClosed_closure.preimage jV.continuous

#print axioms exists_open_baseChange_closedImmersion_of_generic

end
end GonalityDensity
