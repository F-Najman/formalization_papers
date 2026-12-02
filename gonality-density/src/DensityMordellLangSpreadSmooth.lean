import DensityMordellLangSpreadClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic

/-! # Smoothness spreads from the generic fibre -/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Topology

namespace GonalityDensity

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- A flat monomorphism identifies the local rings at every point of the source. -/
theorem isIso_stalkMap_of_flat_of_mono {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [Mono f]
    (x : X) : IsIso (f.stalkMap x) := by
  let φ := f.stalkMap x
  let : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := φ.hom.toAlgebra
  have hflat : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  have hlocal : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    f.toLRSHom.prop x
  have hfaithful : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    .of_flat_of_isLocalHom
  have hφ : φ.hom.FaithfullyFlat := hfaithful
  obtain ⟨hf, hs⟩ := (flat_and_surjective_SpecMap_iff φ).mpr hφ
  have hmComp : Mono (Spec.map φ ≫ Y.fromSpecStalk (f x)) := by
    change Mono (Spec.map (f.stalkMap x) ≫ Y.fromSpecStalk (f x))
    rw [Scheme.SpecMap_stalkMap_fromSpecStalk]
    infer_instance
  have hm : Mono (Spec.map φ) := by
    constructor
    intro Z a b h
    apply (cancel_mono (Spec.map φ ≫ Y.fromSpecStalk (f x))).mp
    simp only [← Category.assoc, h]
  have hi : IsIso (Spec.map φ) := Flat.isIso_of_surjective_of_mono _
  exact (ConcreteCategory.isIso_iff_bijective φ).mpr (isIso_SpecMap_iff.mp hi)

set_option backward.isDefEq.respectTransparency false in
/-- For a base change by a flat monomorphism, the new smooth locus is exactly the
inverse image of the old one. -/
theorem mem_smoothLocus_pullback_iff_of_flat_of_mono
    {S T X : Scheme.{u}} (a : T ⟶ S) [Flat a] [Mono a]
    (f : X ⟶ S) [LocallyOfFinitePresentation f] (x : ↥(pullback f a)) :
    x ∈ (pullback.snd f a).smoothLocus ↔ pullback.fst f a x ∈ f.smoothLocus := by
  let p := pullback.fst f a
  let q := pullback.snd f a
  have hp : Flat p := inferInstanceAs (Flat (pullback.fst f a))
  have hm : Mono p := inferInstanceAs (Mono (pullback.fst f a))
  have hpi : IsIso (p.stalkMap x) := isIso_stalkMap_of_flat_of_mono p x
  have hai : IsIso (a.stalkMap (q x)) := isIso_stalkMap_of_flat_of_mono a (q x)
  simp only [Scheme.Hom.mem_smoothLocus]
  have hw := congrArg (fun g : pullback f a ⟶ S ↦ (g.stalkMap x).hom.FormallySmooth)
    (pullback.condition (f := f) (g := a))
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at hw
  exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso
      (a.stalkMap (q x)) (q.stalkMap x)).symm.trans
    ((iff_of_eq hw.symm).trans
      (RingHom.FormallySmooth.respectsIso.cancel_right_isIso
        (f.stalkMap (p x)) (p.stalkMap x)))

set_option backward.isDefEq.respectTransparency false in
/-- A smooth generic fibre of a finitely presented scheme over a Noetherian integral base
extends to a smooth morphism over an open neighbourhood of the generic point. -/
theorem exists_open_baseChange_smooth_of_generic
    {S T X : Scheme.{u}} [IrreducibleSpace S] [IsNoetherian S] [IsNoetherian X]
    (a : T ⟶ S) [Flat a] [Mono a] (ha : Set.range a = {genericPoint S})
    (f : X ⟶ S) [LocallyOfFinitePresentation f] [QuasiCompact f]
    (hf : Smooth (pullback.snd f a)) :
    ∃ V : S.Opens, genericPoint S ∈ V ∧ Smooth (pullback.snd f V.ι) := by
  let C := ((f.smoothLocus : Set X)ᶜ)
  have hC : IsConstructible C :=
    isConstructible_of_isClosed_of_noetherian f.smoothLocus.isOpen.isClosed_compl
  have hIm : IsConstructible (f '' C) := f.isConstructible_image hC
  have hAvoid : genericPoint S ∉ f '' C := by
    rintro ⟨y, hy, hη⟩
    have hη' : genericPoint S ∈ Set.range a := ha.symm ▸ Set.mem_singleton _
    obtain ⟨w, hw⟩ := hη'
    obtain ⟨x, hx, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := a) y w
      (hη.trans hw.symm)
    apply hy
    change y ∈ f.smoothLocus
    rw [← hx]
    apply (mem_smoothLocus_pullback_iff_of_flat_of_mono a f x).mp
    rw [Scheme.Hom.smoothLocus_eq_top]
    trivial
  let V : S.Opens := ⟨(closure (f '' C))ᶜ, isClosed_closure.isOpen_compl⟩
  refine ⟨V, genericPoint_notMem_closure_of_constructible hIm hAvoid, ?_⟩
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  apply top_unique
  intro x _
  rw [mem_smoothLocus_pullback_iff_of_flat_of_mono V.ι f]
  by_contra hn
  have hbad : f (pullback.fst f V.ι x) ∈ f '' C := ⟨_, hn, rfl⟩
  have hV : f (pullback.fst f V.ι x) ∈ V := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact (pullback.snd f V.ι x).property
  exact hV (subset_closure hbad)

#print axioms isIso_stalkMap_of_flat_of_mono
#print axioms exists_open_baseChange_smooth_of_generic

end
end GonalityDensity
