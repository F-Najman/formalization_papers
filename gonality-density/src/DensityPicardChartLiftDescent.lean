import DensityPicardNonspecialAffineCoverLift
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# Descent of lifts to the nonspecial Picard chart

The actual nonspecial chart is a monomorphism into the fppf Picard sheaf.
Consequently its local lifts glue on any fppf covering sieve, without a
Noetherian hypothesis or a single affine cover.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Scheme

namespace GonalityDensity

noncomputable section

universe u v w

section General

variable {C : Type u} [Category.{v} C] {T H : C}
  {J : GrothendieckTopology C} [J.Subcanonical]
  {P : Cᵒᵖ ⥤ Type w} (hP : Presieve.IsSheaf J P)
  (e : P.obj (op H))
  (hm : ∀ T : C, Function.Injective (fun g : T ⟶ H ↦ P.map g.op e))

include hP hm

/-- Local lifts to a represented subfunctor of a sheaf glue uniquely.
The value universe of the sheaf may differ from the universe of the site. -/
theorem existsUnique_chart_lift_of_covering_sieve
    (z : P.obj (op T)) {R : Sieve T} (hR : R ∈ J T)
    (hlocal : ∀ ⦃V : C⦄ (p : V ⟶ T), R p →
      ∃ a : V ⟶ H, P.map a.op e = P.map p.op z) :
    ∃! a : T ⟶ H, P.map a.op e = z := by
  classical
  let b : R.arrows.FamilyOfElements (yoneda.obj H) :=
    fun V p hp ↦ (hlocal p hp).choose
  have hb {V : C} (p : V ⟶ T) (hp : R p) :
      P.map (b p hp).op e = P.map p.op z :=
    (hlocal p hp).choose_spec
  have hb' : b.Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible b).mpr
    intro V W p q hp
    change b (q ≫ p) (R.downward_closed hp q) = q ≫ b p hp
    apply hm W
    change P.map (b (q ≫ p) (R.downward_closed hp q)).op e = P.map (q ≫ b p hp).op e
    calc
      P.map (b (q ≫ p) (R.downward_closed hp q)).op e = P.map (q ≫ p).op z :=
        hb (q ≫ p) (R.downward_closed hp q)
      _ = P.map (q ≫ b p hp).op e := by
        rw [op_comp, Functor.map_comp_apply, op_comp, Functor.map_comp_apply, hb p hp]
  have hH : Presieve.IsSheaf J (yoneda.obj H) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hR' : Sieve.generate R.arrows ∈ J T := by simpa only [Sieve.generate_sieve] using hR
  obtain ⟨a, ha, _⟩ := (hH.isSheafFor _ hR') b hb'
  have hEq : P.map a.op e = z := by
    apply (hP.isSheafFor _ hR').isSeparatedFor.ext
    intro V p hp
    rw [← Functor.map_comp_apply, ← op_comp]
    have ha' := ha p hp
    change p ≫ a = b p hp at ha'
    rw [ha']
    exact hb p hp
  exact ⟨a, hEq, fun a' h'a ↦ hm T (h'a.trans hEq.symm)⟩

end General

section Picard

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]
  {d : ℕ} {H : Over (Spec (.of R))}
  (r : (relativeEffectiveCartierDegreeSubfunctor (C ↘ Spec (.of R)) d).toFunctor.RepresentableBy H)

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "W" => nonspecialDegreeDivisorOpen π r
local notation "H_W" => Over.mk (Scheme.Opens.ι W ≫ Over.hom H)
local notation "Pic" => relativePicardFppfSheaf f

/-- The actual nonspecial chart admits a unique lift of a Picard section if
the section lifts on an fppf covering sieve, including a cover by many tests. -/
theorem existsUnique_nonspecialDegreeDivisorOpen_lift_of_fppf_sieve
    {T : Over S} (z : (Pic).obj.obj (op T)) {Q : Sieve T}
    (hQ : Q ∈ (Scheme.fppfTopology.over S) T)
    (hlocal : ∀ ⦃V : Over S⦄ (p : V ⟶ T), Q p →
      ∃ a : V ⟶ H_W, (Pic).obj.map a.op (nonspecialDegreeDivisorOpen_class π r) =
        (Pic).obj.map p.op z) :
    ∃! a : T ⟶ H_W, (Pic).obj.map a.op (nonspecialDegreeDivisorOpen_class π r) = z := by
  exact existsUnique_chart_lift_of_covering_sieve
    ((Pic).isSheaf_obj_comp (forget AddCommGrpCat))
    (nonspecialDegreeDivisorOpen_class π r)
    (fun _ ↦ nonspecialDegreeDivisorOpen_class_injective π r)
    z hQ hlocal

end Picard

#print axioms existsUnique_chart_lift_of_covering_sieve
#print axioms existsUnique_nonspecialDegreeDivisorOpen_lift_of_fppf_sieve

end
end GonalityDensity
