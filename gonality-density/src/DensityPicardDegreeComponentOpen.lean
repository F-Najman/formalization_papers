import DensityPicardDegreeLocus
import DensityPicardOverSeparablyClosed
import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor

/-!
# Open degree components of the Picard scheme

A relative Picard scheme for a smooth proper geometrically integral curve
finite over the projective line represents its fixed-degree components by
open subschemes. In particular the genus construction over a separably
closed field gives all the degree components and the canonical group law
on degree zero.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

section OpenRepresentation

variable {S X : Scheme.{u}} (f : X ⟶ S)

local notation "PicF" => (relativePicardFppfSheaf f)
local notation "Pic" d => (relativePicardDegreeFppfSubfunctor f d)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- An open locus for the universal Picard class represents the degree component. -/
def relativePicardDegreeRepresentableBy_open {H : Over S}
    (r : ((PicF).obj ⋙ forget AddCommGrpCat).RepresentableBy H)
    (d : ℤ) (U : H.left.Opens)
    (hU : ∀ {T : Over S} (g : T ⟶ H),
      r.homEquiv g ∈ (Pic d).obj (op T) ↔ Set.range g.left ⊆ (U : Set H.left)) :
    (Pic d).toFunctor.RepresentableBy (Over.mk (U.ι ≫ H.hom)) where
  homEquiv {T} := by
    let H' : Over S := Over.mk (U.ι ≫ H.hom)
    let j : H' ⟶ H := Over.homMk U.ι rfl
    refine Equiv.ofBijective (fun a : T ⟶ H' ↦ ⟨r.homEquiv (a ≫ j), (hU _).mpr ?_⟩) ?_
    · rw [← U.range_ι]
      rintro _ ⟨x, rfl⟩
      exact ⟨a.left x, rfl⟩
    constructor
    · intro a b hab
      have hj : a ≫ j = b ≫ j := r.homEquiv.injective (congrArg Subtype.val hab)
      ext
      apply (cancel_mono U.ι).mp
      exact congrArg Over.Hom.left hj
    · intro z
      let g := r.homEquiv.symm z.val
      have hg : r.homEquiv g ∈ (Pic d).obj (op T) := by
        rw [Equiv.apply_symm_apply]
        exact z.property
      have hrange : Set.range g.left ⊆ Set.range U.ι := by
        rw [U.range_ι]
        exact (hU g).mp hg
      let b := IsOpenImmersion.lift U.ι g.left hrange
      have hb : b ≫ U.ι = g.left := IsOpenImmersion.lift_fac _ _ _
      let a : T ⟶ H' := Over.homMk b (by
        change b ≫ U.ι ≫ H.hom = T.hom
        rw [← Category.assoc, hb, Over.w g])
      have ha : a ≫ j = g := Over.OverMorphism.ext hb
      refine ⟨a, Subtype.ext ?_⟩
      change r.homEquiv (a ≫ j) = z.val
      rw [ha, Equiv.apply_symm_apply]
  homEquiv_comp a b := by
    apply Subtype.ext
    exact (congrArg r.homEquiv (Category.assoc a b _)).trans (r.homEquiv_comp _ _)

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem relativePicardDegreeRepresentableBy_open_homEquiv_val {H : Over S}
    (r : ((PicF).obj ⋙ forget AddCommGrpCat).RepresentableBy H)
    (d : ℤ) (U : H.left.Opens)
    (hU : ∀ {T : Over S} (g : T ⟶ H),
      r.homEquiv g ∈ (Pic d).obj (op T) ↔ Set.range g.left ⊆ (U : Set H.left))
    {T : Over S} (a : T ⟶ Over.mk (U.ι ≫ H.hom)) :
    ((relativePicardDegreeRepresentableBy_open f r d U hU).homEquiv a).val =
      r.homEquiv (a ≫ Over.homMk U.ι rfl) := rfl

end OpenRepresentation

section FiniteToProjectiveLine

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "PicF" => (relativePicardFppfSheaf f)
local notation "Pic" d => (relativePicardDegreeFppfSubfunctor f d)

include π in
omit [π.IsOver (Spec (.of R))] in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_representedOpen_degreeComponent [HasPicardScheme f] (d : ℤ) :
    ∃ (U : (picardScheme f).left.Opens)
      (r : (Pic d).toFunctor.RepresentableBy (Over.mk (U.ι ≫ (picardScheme f).hom))),
      ∀ {T : Over S} (a : T ⟶ Over.mk (U.ι ≫ (picardScheme f).hom)),
        (r.homEquiv a).val = (picardSchemeRepresentableBy f).homEquiv (a ≫ Over.homMk U.ι rfl) := by
  let H := picardScheme f
  let r := picardSchemeRepresentableBy f
  let z := r.homEquiv (𝟙 H)
  obtain ⟨U, hU⟩ := exists_open_degree_locus_of_finite_to_projectiveLine π z d
  have hlo {T : Over S} (g : T ⟶ H) :
      r.homEquiv g ∈ (Pic d).obj (op T) ↔ Set.range g.left ⊆ (U : Set H.left) := by
    rw [r.homEquiv_eq]
    exact hU g
  exact ⟨U, relativePicardDegreeRepresentableBy_open f r d U hlo,
    relativePicardDegreeRepresentableBy_open_homEquiv_val f r d U hlo⟩

include π in
omit [π.IsOver (Spec (.of R))] in
/-- Each degree component is represented as soon as the whole relative
Picard functor is represented. -/
theorem hasPicardComponent_of_finite_to_projectiveLine [HasPicardScheme f] (d : ℤ) :
    HasPicardComponent f d := by
  obtain ⟨U, r, _⟩ := exists_representedOpen_degreeComponent π d
  exact ⟨_, ⟨r⟩⟩

include π in
omit [π.IsOver (Spec (.of R))] in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical inclusion of a represented Picard degree component is an
open immersion. -/
theorem isOpenImmersion_picardComponentι_of_finite_to_projectiveLine
    [HasPicardScheme f] (d : ℤ) [HasPicardComponent f d] :
    IsOpenImmersion (picardComponentι f d).left := by
  obtain ⟨U, r, hr⟩ := exists_representedOpen_degreeComponent π d
  let i := (picardComponentRepresentableBy f d).uniqueUpToIso r
  let j : Over.mk (U.ι ≫ (picardScheme f).hom) ⟶ picardScheme f := Over.homMk U.ι rfl
  have hi : i.hom ≫ j = picardComponentι f d := by
    apply (picardSchemeRepresentableBy f).homEquiv.injective
    rw [← hr, picardComponentι, Equiv.apply_symm_apply]
    congr 1
    simp [i]
  rw [← hi]
  change IsOpenImmersion (i.hom.left ≫ U.ι)
  have : IsIso i.hom.left := (Over.forget S).map_isIso i.hom
  infer_instance

end FiniteToProjectiveLine

section OverSeparablyClosed

variable {k : Type u} [Field k] [IsSepClosed k] {C : Scheme.{u}}
  [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyIntegral (C ↘ Spec (.of k))]
  (π : C ⟶ projectiveLine k) [IsFinite π] [π.IsOver (Spec (.of k))]

local notation "f" => C ↘ Spec (CommRingCat.of k)

include π in
/-- Every relative Picard degree component of the curve over a separably
closed field is represented by a scheme. Degree zero then has the
canonical group scheme structure from its represented Picard law. -/
theorem hasPicardComponent_of_finite_to_projectiveLine_of_isSepClosed (d : ℤ) :
    HasPicardComponent f d := by
  let : HasPicardScheme f := hasPicardScheme_of_finite_to_projectiveLine_of_isSepClosed π
  exact hasPicardComponent_of_finite_to_projectiveLine π d

end OverSeparablyClosed

#print axioms hasPicardComponent_of_finite_to_projectiveLine
#print axioms isOpenImmersion_picardComponentι_of_finite_to_projectiveLine
#print axioms hasPicardComponent_of_finite_to_projectiveLine_of_isSepClosed

end
end GonalityDensity
