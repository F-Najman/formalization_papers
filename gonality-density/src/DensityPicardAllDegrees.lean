import DensityPicardHenselianExistence
import DensityPicardDegreeLocus

/-!
# Gluing all represented degree components

Degree is locally constant on every test. Each represented degree component
is then an open chart, and the integer-indexed charts cover the full
relative Picard functor.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

section FieldTest

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- On an algebraically closed field test a Picard section has a single
degree, including after all further geometric field extensions. -/
theorem exists_degree_of_picardSection_of_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ S) (z : (relativePicardFppfSheaf f).obj.obj (op (Over.mk s))) :
    ∃ d : ℤ, z ∈ (relativePicardDegreeFppfSubfunctor f d).obj (op (Over.mk s)) := by
  let Y := pullback s f
  let : Y.Over (Spec (.of K)) := ⟨pullback.fst s f⟩
  obtain ⟨a, ha⟩ := exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed f s z
  refine ⟨LineBundleClass.eulerDegree K a, ?_⟩
  rw [← ha]
  intro Ω _ _ ξ
  rw [relativePicardFppfSheafFiberDegree_toFppfSheaf]
  exact relativePicardFiberDegree_mk_eq_eulerDegree f s ξ a

end FieldTest

section FiniteCurve

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}}
  [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "PicF" => (relativePicardFppfSheaf f)
local notation "Pic" d => (relativePicardDegreeFppfSubfunctor f d)

include π in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- When every degree component is represented for a smooth proper curve
finite over the projective line, their open charts represent the full
Picard functor. -/
theorem hasPicardScheme_of_represented_degree_components
    [∀ d : ℤ, HasPicardComponent f d] : HasPicardScheme f := by
  let I := ULift.{u} ℤ
  let H (d : I) := picardComponent f d.down
  let r (d : I) := picardComponentRepresentableBy f d.down
  let e (d : I) : (PicF).obj.obj (op (H d)) := ((r d).homEquiv (𝟙 (H d))).val
  have he (d : I) {T : Over S} (g : T ⟶ H d) :
      (PicF).obj.map g.op (e d) = ((r d).homEquiv g).val := by
    rw [(r d).homEquiv_eq g]
    rfl
  refine hasPicardScheme_of_open_charts_geometric_cover f (ι := I) (H := H) e ?_ ?_ ?_
  · intro d T a b hab
    apply (r d).homEquiv.injective
    apply Subtype.ext
    change (PicF).obj.map a.op (e d) = (PicF).obj.map b.op (e d) at hab
    rw [he, he] at hab
    exact hab
  · intro d T z
    obtain ⟨U, hU⟩ := exists_open_degree_locus_of_finite_to_projectiveLine π z d.down
    refine ⟨U, fun {V} g ↦ ?_⟩
    rw [← hU g]
    constructor
    · rintro ⟨a, ha⟩
      rw [he] at ha
      exact ha ▸ ((r d).homEquiv a).property
    · intro hz
      let a := (r d).homEquiv.symm ⟨(PicF).obj.map g.op z, hz⟩
      refine ⟨a, ?_⟩
      rw [he, Equiv.apply_symm_apply]
  · intro K _ _ s z
    obtain ⟨d, hd⟩ := exists_degree_of_picardSection_of_isAlgClosed f s z
    let i : I := ⟨d⟩
    refine ⟨i, (r i).homEquiv.symm ⟨z, hd⟩, ?_⟩
    rw [he, Equiv.apply_symm_apply]

variable [HenselianLocalRing R] [IsAlgClosed (IsLocalRing.ResidueField R)]
  [π.IsOver (Spec (.of R))]

include π in
set_option backward.isDefEq.respectTransparency false in
/-- The entire relative Picard functor over the Henselian local base is
represented by a scheme. -/
theorem hasPicardScheme_of_henselian_algClosedResidue : HasPicardScheme f := by
  let : HasPicardComponent f 0 := hasPicardComponent_zero_of_henselian_algClosedResidue π
  obtain ⟨a, ha⟩ := exists_section_of_henselian_algClosedResidue (R := R) (C := C)
  let : ∀ d : ℤ, HasPicardComponent f d := fun d ↦ hasPicardComponent_of_section f a ha d
  exact hasPicardScheme_of_represented_degree_components π

end FiniteCurve

#print axioms exists_degree_of_picardSection_of_isAlgClosed
#print axioms hasPicardScheme_of_represented_degree_components
#print axioms hasPicardScheme_of_henselian_algClosedResidue

end
end GonalityDensity
