import DensityDivisorRepresentability
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.IdealSheaf.FaithfullyFlat
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange

/-!
# Faithfully flat descent of closed subschemes

An ideal whose two restrictions agree on the self-overlap of an fpqc
morphism descends to its schematic image. Flat base change for schematic
images supplies effectivity and faithful flatness supplies uniqueness.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {X Y : Scheme.{u}} (g : Y ⟶ X)

private theorem map_comap_eq_of_flat_of_surjective [Flat g] [Surjective g]
    (I : X.IdealSheafData) : (I.comap g).map g = I := by
  apply le_antisymm _ (I.le_map_comap g)
  exact (comap_le_comap_iff_of_flat_of_surjective g).mp (comap_map_le _ _)

/-- The schematic image supplies the effective descended ideal along an fpqc morphism. -/
theorem idealMap_comap_eq_of_fpqc [Flat g] [Surjective g] [QuasiCompact g]
    (I : Y.IdealSheafData)
    (hI : I.comap (pullback.fst g g) = I.comap (pullback.snd g g)) :
    (I.map g).comap g = I := by
  rw [I.comap_map_of_isPullback_of_flat g (IsPullback.of_hasPullback g g), ← hI]
  exact map_comap_eq_of_flat_of_surjective (pullback.fst g g) I

/-- Ideal sheaves satisfy effective descent along a surjective flat quasi-compact morphism. -/
theorem existsUnique_idealOfFpqc [Flat g] [Surjective g] [QuasiCompact g]
    (I : Y.IdealSheafData)
    (hI : I.comap (pullback.fst g g) = I.comap (pullback.snd g g)) :
    ∃! J : X.IdealSheafData, J.comap g = I := by
  refine ⟨I.map g, idealMap_comap_eq_of_fpqc g I hI, fun J hJ ↦ ?_⟩
  exact (comap_inj_of_flat_of_surjective g).mp (hJ.trans (idealMap_comap_eq_of_fpqc g I hI).symm)

section Hilbert

variable {S : Scheme.{u}} {f : X ⟶ S} {d : ℕ} {T T' : Over S}

/-- A finite flat rank-`d` Hilbert family over an fpqc test descends uniquely if its
ambient ideal agrees on the self-overlap of the ambient base change. -/
theorem existsUnique_hilbertFamilyOfFpqc (p : T' ⟶ T)
    [Flat p.left] [Surjective p.left] [QuasiCompact p.left]
    (Z : (finiteFlatHilbertSubfunctor f d).toFunctor.obj (op T'))
    (hZ : let w := ((Over.pullback f).map p).left
      Z.val.comap (pullback.fst w w) = Z.val.comap (pullback.snd w w)) :
    ∃! H : (finiteFlatHilbertSubfunctor f d).toFunctor.obj (op T),
      (finiteFlatHilbertSubfunctor f d).toFunctor.map p.op H = Z := by
  let w := ((Over.pullback f).map p).left
  let q := pullback.fst T.hom f
  let q' := pullback.fst T'.hom f
  have hw : IsPullback w q' q p.left := Over.isPullback_pullback_map_left f p
  have : Flat w := MorphismProperty.of_isPullback hw.flip inferInstance
  have : Surjective w := MorphismProperty.of_isPullback hw.flip inferInstance
  have : QuasiCompact w := MorphismProperty.of_isPullback hw.flip inferInstance
  obtain ⟨I, hI, hu⟩ := existsUnique_idealOfFpqc w Z.val hZ
  let v := I.subschemeι ≫ q
  let v' := (I.comap w).subschemeι ≫ q'
  have hprop : IsFinite v' ∧ Flat v' ∧ LocallyOfFinitePresentation v' ∧ v'.finrank = fun _ ↦ d := by
    let P (J : (pullback T'.hom f).IdealSheafData) :=
      let u := J.subschemeι ≫ q'
      IsFinite u ∧ Flat u ∧ LocallyOfFinitePresentation u ∧ u.finrank = fun _ ↦ d
    change P (I.comap w)
    rw [hI]
    exact Z.property
  have hv := (I.isPullback_subschemeMap_comap q hw).flip
  let Q : MorphismProperty Scheme.{u} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have hp : Q p.left := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hfinite : IsFinite v :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @IsFinite) hv hp hprop.1
  have hflat : Flat v :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Flat) hv hp hprop.2.1
  have hpres : LocallyOfFinitePresentation v :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @LocallyOfFinitePresentation) hv hp hprop.2.2.1
  have hrank : v.finrank = fun _ ↦ d := by
    funext y
    obtain ⟨x, rfl⟩ := p.left.surjective y
    exact (I.finrank_comap_of_isPullback q w q' p.left hw x).symm.trans (congrFun hprop.2.2.2 x)
  refine ⟨⟨I, hfinite, hflat, hpres, hrank⟩, Subtype.ext hI, fun H hH ↦ ?_⟩
  apply Subtype.ext
  exact hu H.val (congrArg Subtype.val hH)

end Hilbert

#print axioms idealMap_comap_eq_of_fpqc
#print axioms existsUnique_idealOfFpqc
#print axioms existsUnique_hilbertFamilyOfFpqc

end

end GonalityDensity
