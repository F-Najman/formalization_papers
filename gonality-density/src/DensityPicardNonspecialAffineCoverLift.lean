import DensityPicardNonspecialAffineDivisor
import DensityPicardNonspecialClass

/-!
# Lifting a Picard point with a Noetherian affine fppf representative

When an actual nonspecial line bundle on a faithfully flat affine test
represents the given Picard point, its evaluation descends to a divisor and
the divisor map factors through the actual nonspecial open.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

variable {R A : Type u} [CommRing R] [IsNoetherianRing R]
  [CommRing A] [IsNoetherianRing A] [Algebra R A]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]

local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "s" => Spec.algebraMap R A
local notation "V" => Over.mk s
local notation "Y" => pullback s f
local notation "q" => pullback.fst s f
local instance : (Y).Over (Spec (.of A)) := ⟨q⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- A Picard point with a nonspecial rank-one representative of the given
degree on a faithfully flat Noetherian affine fppf cover admits a unique
lift to the actual relative nonspecial divisor open. -/
theorem existsUnique_nonspecialDegreeDivisorOpen_lift_of_affine_fppf_rep
    {d : ℕ} {H T : Over (Spec (.of R))}
    (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)
    (p : V ⟶ T) [Flat p.left] [Surjective p.left] [QuasiCompact p.left]
    [LocallyOfFinitePresentation p.left]
    (ξ : (relativePicardFppfSheaf f).obj.obj (op T))
    (L : InvertibleSheaf Y)
    (hξ : (relativePicardFppfSheaf f).obj.map p.op ξ =
      (relativePicardToFppfSheaf f).app (op V) (relativePicardAddPresheafMk f
        (op V) (LineBundleClass.mk L)))
    (hL : ∀ t : PrimeSpectrum A, IsNonspecialRankOneAt q L.obj t)
    (hd : ∀ t : PrimeSpectrum A, let _ := (q).fiberOverSpecResidueField t
      LineBundleClass.eulerDegree ((Spec (.of A)).residueField t)
        (LineBundleClass.pullback ((q).fiberι t) (LineBundleClass.mk L)) = (d : ℤ)) :
    ∃! a : T ⟶ Over.mk ((nonspecialDegreeDivisorOpen π r).ι ≫ H.hom),
      (relativePicardFppfSheaf f).obj.map a.op (nonspecialDegreeDivisorOpen_class π r) = ξ := by
  have H₀ : IsPullback (pullback.snd s f) q f s := (IsPullback.of_hasPullback _ _).flip
  have : IsProper (Y ↘ Spec (.of A)) :=
    show IsProper q from MorphismProperty.of_isPullback H₀ inferInstance
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of A)) :=
    show SmoothOfRelativeDimension 1 q from MorphismProperty.of_isPullback H₀ inferInstance
  have : GeometricallyIntegral (Y ↘ Spec (.of A)) :=
    show GeometricallyIntegral q from MorphismProperty.of_isPullback H₀ inferInstance
  obtain ⟨π', hπ', hπ'S⟩ := exists_finite_to_projectiveLine_of_affine_baseChange (A := A) («Y» := Y) H₀ π
  obtain ⟨hP, hI, _, _, hrank⟩ :=
    exists_finite_flat_nonspecial_evaluation_divisor_of_finite_to_projectiveLine π' L hL
  obtain ⟨D, hD⟩ := exists_effectiveDivisor_of_fpqc_picard_rep f p ξ L hP hξ d
    ⟨hI, funext fun t ↦ by exact_mod_cast (hrank t).trans (hd t)⟩
  let b := r.homEquiv.symm D
  have hbξ : (relativePicardFppfSheaf f).obj.map p.op ξ =
      effectiveDivisorPicardClass f (r.homEquiv (p ≫ b)) := by
    rw [← hD, effectiveDivisorPicardClass_map, r.homEquiv_comp,
      show r.homEquiv b = D from r.homEquiv.apply_symm_apply D]
  have hclass := hbξ.symm.trans hξ
  rw [effectiveDivisorPicardClass_eq_associatedLineBundle] at hclass
  let W := nonspecialDegreeDivisorOpen π r
  have hrange : Set.range (p ≫ b).left ⊆ (W : Set H.left) := by
    apply (range_subset_nonspecialDegreeDivisorOpen_iff π r (p ≫ b)).mpr
    intro t
    let Dp := r.homEquiv (p ≫ b)
    have ht := isNonspecialRankOneAt_iff_of_fppfPicard_class (T := V) f
      (effectiveDivisorAssociatedLineBundle f Dp) L hclass t
    exact ht.mpr (hL t)
  have hb : Set.range b.left ⊆ (W : Set H.left) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨t, ht⟩ := Surjective.surj («f» := p.left) x
    exact hrange ⟨t, by change b.left (p.left t) = b.left x; rw [ht]⟩
  obtain ⟨a, ha, _⟩ := (existsUnique_lift_nonspecialDegreeDivisorOpen_iff π r b).mpr
    ((range_subset_nonspecialDegreeDivisorOpen_iff π r b).mp hb)
  have haξ : (relativePicardFppfSheaf f).obj.map a.op (nonspecialDegreeDivisorOpen_class π r) = ξ := by
    rw [nonspecialDegreeDivisorOpen_class_map, ha, Equiv.apply_symm_apply, hD]
  refine ⟨a, haξ, fun a' ha' ↦ ?_⟩
  exact nonspecialDegreeDivisorOpen_class_injective π r (ha'.trans haξ.symm)

#print axioms existsUnique_nonspecialDegreeDivisorOpen_lift_of_affine_fppf_rep

end
end GonalityDensity
