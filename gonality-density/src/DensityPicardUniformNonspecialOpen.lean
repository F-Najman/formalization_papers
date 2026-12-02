import DensityPicardLocalNoetherianModel
import DensityPicardAffineRepresentatives
import DensityPicardFibreGenusConstancy

/-!
# The uniform nonspecial Picard open on arbitrary schemes

The actual Abel chart of degree equal to the fibre genus has an open lift
locus on every Picard test. No input asserting line-bundle descent through
a limit is required: local Noetherian models are obtained from Hilbert
schemes, then the open criterion descends along an affine fppf refinement.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Scheme

namespace GonalityDensity

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]
  {d : ℕ} {H : Over (Spec (.of R))}
  (r : (relativeEffectiveCartierDegreeSubfunctor (C ↘ Spec (.of R)) d).toFunctor.RepresentableBy H)

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "W_D" => nonspecialDegreeDivisorOpen π r
local notation "H_W" => Over.mk (Scheme.Opens.ι W_D ≫ Over.hom H)
local notation "Pic" => relativePicardFppfSheaf f
local notation "e" => nonspecialDegreeDivisorOpen_class π r

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The actual nonspecial divisor chart has the open lifting criterion
on arbitrary ordinary and nonreduced schemes. -/
theorem exists_open_nonspecialDegreeDivisor_lift_of_finite_to_projectiveLine
    (hd : ∀ x : S, residueFibreGenus f x = d)
    {T : Over S} (z : (Pic).obj.obj (op T)) :
    ∃ U : T.left.Opens, ∀ {V : Over S} (g : V ⟶ T),
      (∃ a : V ⟶ H_W, (Pic).obj.map a.op e = (Pic).obj.map g.op z) ↔
        Set.range g.left ⊆ (U : Set T.left) := by
  classical
  have hlocal (t : T.left) :
      ∃ (V : Over S) (p : V ⟶ T) (_ : Flat p.left) (_ : LocallyOfFinitePresentation p.left),
        t ∈ Set.range p.left ∧
          ∃ U : V.left.Opens, ∀ {Y : Over S} (g : Y ⟶ V),
            (∃ a : Y ⟶ H_W, (Pic).obj.map a.op e = (Pic).obj.map (g ≫ p).op z) ↔
              Set.range g.left ⊆ (U : Set V.left) := by
    obtain ⟨A, _, s, p, hp, hp', L, ht, hL⟩ :=
      exists_affine_fppf_picard_representative_over_point f z t
    obtain ⟨w, hw⟩ := ht
    have : IsAffine (Over.mk s).left := inferInstanceAs (IsAffine (Spec (.of A)))
    obtain ⟨V, a, ha, ⟨v, hv⟩, J, _, k, M, ⟨i⟩⟩ :=
      exists_local_noetherian_model_of_affine_lineBundle π L w
    let j := a ≫ p
    have hflat : Flat j.left := inferInstanceAs (Flat (a.left ≫ p.left))
    have hfp : LocallyOfFinitePresentation j.left :=
      inferInstanceAs (LocallyOfFinitePresentation (a.left ≫ p.left))
    have hsec : t ∈ Set.range j.left := ⟨v, by
      change p.left (a.left v) = t
      rw [hv, hw]⟩
    obtain ⟨U, hU⟩ := exists_open_nonspecialDegreeDivisor_lift_of_noetherian_model π r hd M
    let LM := (InvertibleSheaf.pullback ((Over.pullback f).map k).left).obj M
    let LL := (InvertibleSheaf.pullback ((Over.pullback f).map a).left).obj L
    have hclass₀ : LineBundleClass.mk LM = LineBundleClass.mk LL :=
      LineBundleClass.mk_eq_mk_iff.mpr ⟨i⟩
    have hclass : lineBundlePicardClass f LM = lineBundlePicardClass f LL := by
      unfold lineBundlePicardClass
      rw [hclass₀]
    have hL' : (Pic).obj.map p.op z = lineBundlePicardClass f L := hL
    have hsame : (Pic).obj.map j.op z = (Pic).obj.map k.op (lineBundlePicardClass f M) := by
      change (Pic).obj.map (a ≫ p).op z = _
      rw [op_comp, Functor.map_comp_apply, hL']
      have hA : (Pic).obj.map a.op (lineBundlePicardClass f (T := Over.mk s) L) =
          lineBundlePicardClass f LL := lineBundlePicardClass_map f a L
      have hK : (Pic).obj.map k.op (lineBundlePicardClass f M) =
          lineBundlePicardClass f LM := lineBundlePicardClass_map f k M
      exact hA.trans (hclass.symm.trans hK.symm)
    refine ⟨V, j, hflat, hfp, hsec, k.left ⁻¹ᵁ U, fun {Y} g ↦ ?_⟩
    have hg : (Pic).obj.map (g ≫ j).op z =
        (Pic).obj.map (g ≫ k).op (lineBundlePicardClass f M) := by
      simpa only [op_comp, Functor.map_comp_apply] using congrArg
        (fun c ↦ (Pic).obj.map g.op c) hsame
    rw [hg, hU (g ≫ k)]
    constructor <;> intro h
    · rintro _ ⟨x, rfl⟩
      exact h ⟨x, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact h ⟨x, rfl⟩
  choose V p hFlat hFP hCover U hU using hlocal
  have hsurj (t : T.left) : ∃ i, t ∈ Set.range (p i).left := ⟨t, hCover t⟩
  exact exists_open_chart_lift_of_fppf_family
    ((Pic).isSheaf_obj_comp (forget AddCommGrpCat)) e
    (fun _ ↦ nonspecialDegreeDivisorOpen_class_injective π r) z p hsurj U hU

#print axioms exists_open_nonspecialDegreeDivisor_lift_of_finite_to_projectiveLine

end
end GonalityDensity
