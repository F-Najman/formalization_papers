import DensityPicardNonspecialUniversal

/-!
# The actual relative nonspecial Hilbert open

The universal line bundle on the relative degree-divisor scheme determines an
open subscheme. On all tests, including nonreduced and non-Noetherian tests,
membership means precisely that the associated line bundle of the pulled-back
divisor is nonspecial rank one on every fibre.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

section Comparisons

variable {S X : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [SmoothOfRelativeDimension 1 f]

/-- Pulling a relative effective divisor back pulls back its associated
line-bundle class, at the level before taking the relative Picard quotient. -/
theorem effectiveDivisorAssociatedLineBundle_class_pullback
    {T V : Over S} (g : T ⟶ V) {d : ℕ}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op V)) :
    LineBundleClass.pullback ((Over.pullback f).map g).left
      (LineBundleClass.mk (effectiveDivisorAssociatedLineBundle f D)) =
      LineBundleClass.mk (effectiveDivisorAssociatedLineBundle f
        ((relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map g.op D)) := by
  let D' := (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map g.op D
  let hD := ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.val.property).isEffectiveCartier
  let hD' := ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D'.val.property).isEffectiveCartier
  change LineBundleClass.pullback ((Over.pullback f).map g).left
      (LineBundleClass.mk hD.toInvertibleSheaf.dual) =
    LineBundleClass.mk hD'.toInvertibleSheaf.dual
  rw [← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk,
    LineBundleClass.pullback_inv]
  congr 1
  exact Scheme.IdealSheafData.IsEffectiveCartier.pullback_mk_toInvertibleSheaf hD hD'

end Comparisons

section Universal

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]
  {d : ℕ} {H : Over (Spec (.of R))}
  (r : (relativeEffectiveCartierDegreeSubfunctor (C ↘ Spec (.of R)) d).toFunctor.RepresentableBy H)

local notation "f" => (C ↘ Spec (CommRingCat.of R))
local notation "Dᵤ" => r.homEquiv (𝟙 H)
local notation "Lᵤ" => effectiveDivisorAssociatedLineBundle f Dᵤ

/-- The genuine open of the relative divisor scheme where the universal
associated line bundle is nonspecial rank one. -/
def nonspecialDegreeDivisorOpen : H.left.Opens :=
  ⟨{p : H.left | IsNonspecialRankOneAt (pullback.fst H.hom f) (Lᵤ).obj p},
    by
      have hproper : IsProper H.hom := isProper_singleDegreeDivisorRepresentative f d r
      have : IsLocallyNoetherian H.left := LocallyOfFiniteType.isLocallyNoetherian H.hom
      exact isOpen_isNonspecialRankOneAt_of_finite_to_projectiveLine π
        (IsPullback.of_hasPullback H.hom f).flip Lᵤ⟩

set_option backward.isDefEq.respectTransparency false in
/-- For a map from an arbitrary test scheme to the relative divisor scheme,
its image lies in the open if and only if the actual divisor on the test has
a nonspecial rank-one associated line bundle at every point. -/
theorem range_subset_nonspecialDegreeDivisorOpen_iff {T : Over (Spec (.of R))} (a : T ⟶ H) :
    Set.range a.left ⊆ (nonspecialDegreeDivisorOpen π r : Set H.left) ↔
      ∀ t : T.left, IsNonspecialRankOneAt (pullback.fst T.hom f)
        (effectiveDivisorAssociatedLineBundle f (r.homEquiv a)).obj t := by
  rw [Set.range_subset_iff]
  apply forall_congr'
  intro t
  let g := ((Over.pullback f).map a).left
  have hd : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map a.op Dᵤ = r.homEquiv a := by
    rw [← r.homEquiv_comp, Category.comp_id]
  have hclass := effectiveDivisorAssociatedLineBundle_class_pullback f a Dᵤ
  rw [hd, LineBundleClass.pullback_mk] at hclass
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hclass
  let q := pullback.fst T.hom f
  let v := pullback.fst H.hom f
  have hb : IsPullback g q v a.left := Over.isPullback_pullback_map_left f a
  have : IsProper v := inferInstanceAs (IsProper (pullback.fst H.hom f))
  have : SmoothOfRelativeDimension 1 v := inferInstanceAs
    (SmoothOfRelativeDimension 1 (pullback.fst H.hom f))
  have : GeometricallyIntegral v := inferInstanceAs (GeometricallyIntegral (pullback.fst H.hom f))
  have hN := isNonspecialRankOneAt_iff_of_isPullback hb (Lᵤ).obj t
  unfold IsNonspecialRankOneAt at hN ⊢
  letI : (q.fiber t).Over (Spec (.of (T.left.residueField t))) :=
    q.fiberOverSpecResidueField t
  change _ ↔ IsNonspecialRankOneOnField (T.left.residueField t)
    ((Scheme.Modules.pullback (q.fiberι t)).obj (effectiveDivisorAssociatedLineBundle f (r.homEquiv a)).obj)
  exact hN.symm.trans (isNonspecialRankOneOnField_iff_of_iso (k := T.left.residueField t)
    ((Scheme.Modules.pullback (q.fiberι t)).mapIso e))

/-- The intrinsic cohomological condition represents unique lifting to the
actual nonspecial degree-divisor open on every test scheme. -/
theorem existsUnique_lift_nonspecialDegreeDivisorOpen_iff
    {T : Over (Spec (.of R))} (a : T ⟶ H) :
    let W := nonspecialDegreeDivisorOpen π r
    (∃! b : T ⟶ Over.mk (W.ι ≫ H.hom), b ≫ genusDivisorOpenInclusion W = a) ↔
      ∀ t : T.left, IsNonspecialRankOneAt (pullback.fst T.hom f)
        (effectiveDivisorAssociatedLineBundle f (r.homEquiv a)).obj t := by
  let W := nonspecialDegreeDivisorOpen π r
  rw [← range_subset_nonspecialDegreeDivisorOpen_iff π r]
  constructor
  · rintro ⟨b, hb, _⟩
    rw [← hb]
    change Set.range (b.left ≫ W.ι) ⊆ (W : Set H.left)
    rw [← W.range_ι]
    rintro _ ⟨v, rfl⟩
    exact ⟨b.left v, rfl⟩
  · intro hs
    change Set.range a.left ⊆ (W : Set H.left) at hs
    rw [← W.range_ι] at hs
    let b := IsOpenImmersion.lift W.ι a.left hs
    have hb : b ≫ W.ι = a.left := IsOpenImmersion.lift_fac _ _ _
    let w : T ⟶ Over.mk (W.ι ≫ H.hom) := Over.homMk b (by
      change b ≫ W.ι ≫ H.hom = T.hom
      rw [← Category.assoc, hb]
      exact Over.w a)
    refine ⟨w, Over.OverMorphism.ext hb, fun b' hb' ↦ ?_⟩
    apply Over.OverMorphism.ext
    apply (cancel_mono W.ι).mp
    exact (congrArg Over.Hom.left hb').trans hb.symm

end Universal

#print axioms effectiveDivisorAssociatedLineBundle_class_pullback
#print axioms nonspecialDegreeDivisorOpen
#print axioms range_subset_nonspecialDegreeDivisorOpen_iff
#print axioms existsUnique_lift_nonspecialDegreeDivisorOpen_iff

end
end GonalityDensity
