import DensityPicardRelativeDivisorGeometric

/-!
# Nonspeciality depends only on the fppf Picard class
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

section Comparison

variable {S X : Scheme.{u}} (f : X ⟶ S)
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
  {T : Over S}

set_option backward.isDefEq.respectTransparency false in
/-- Actual representatives of the same fppf Picard class have identical
nonspecial rank-one conditions on every fibre. -/
theorem isNonspecialRankOneAt_iff_of_fppfPicard_class
    (L M : InvertibleSheaf (pullback T.hom f))
    (h : (relativePicardToFppfSheaf f).app (op T)
        (relativePicardAddPresheafMk f (op T) (LineBundleClass.mk L)) =
      (relativePicardToFppfSheaf f).app (op T)
        (relativePicardAddPresheafMk f (op T) (LineBundleClass.mk M))) (t : T.left) :
    IsNonspecialRankOneAt (pullback.fst T.hom f) L.obj t ↔
      IsNonspecialRankOneAt (pullback.fst T.hom f) M.obj t := by
  let Q := pullbackClassEqualitySieve f (LineBundleClass.mk L) (LineBundleClass.mk M)
  have hQ : Q ∈ (Scheme.fppfTopology.over S) T := exists_fppf_cover_pullback_class_eq f _ _ h
  rw [GrothendieckTopology.mem_over_iff] at hQ
  have : Scheme.fppfPrecoverage.HasIsos := ⟨fun f _ ↦ f.singleton_mem_fppfPrecoverage⟩
  change Sieve.overEquiv T Q ∈ Scheme.fppfPrecoverage.toGrothendieck T.left at hQ
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hQ
  obtain ⟨P, hP, hle⟩ := hQ
  obtain ⟨_, _, hp, ht⟩ := hP.1 t
  cases hp with
  | @of U g hg =>
    let a : Over.mk (g ≫ T.hom) ⟶ T := Over.homMk g
    obtain ⟨s, hs⟩ := ht
    have hclass := (Sieve.overEquiv_iff Q g).mp (hle U g hg)
    let j := ((Over.pullback f).map a).left
    have hclass' : LineBundleClass.mk ((InvertibleSheaf.pullback j).obj L) =
        LineBundleClass.mk ((InvertibleSheaf.pullback j).obj M) := by
      change LineBundleClass.pullback j (LineBundleClass.mk L) =
        LineBundleClass.pullback j (LineBundleClass.mk M) at hclass
      simpa only [LineBundleClass.pullback_mk] using hclass
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hclass'
    let q := pullback.fst (g ≫ T.hom) f
    let v := pullback.fst T.hom f
    have hb : IsPullback j q v g := Over.isPullback_pullback_map_left f a
    have : IsProper v := inferInstanceAs (IsProper (pullback.fst T.hom f))
    have : SmoothOfRelativeDimension 1 v := inferInstanceAs
      (SmoothOfRelativeDimension 1 (pullback.fst T.hom f))
    have : GeometricallyIntegral v := inferInstanceAs (GeometricallyIntegral (pullback.fst T.hom f))
    subst t
    have hL := isNonspecialRankOneAt_iff_of_isPullback hb L.obj s
    have hM := isNonspecialRankOneAt_iff_of_isPullback hb M.obj s
    refine hL.symm.trans (Iff.trans ?_ hM)
    letI : (q.fiber s).Over (Spec (.of (U.residueField s))) := q.fiberOverSpecResidueField s
    exact isNonspecialRankOneOnField_iff_of_iso (k := U.residueField s)
      ((Scheme.Modules.pullback (q.fiberι s)).mapIso e)

end Comparison

#print axioms isNonspecialRankOneAt_iff_of_fppfPicard_class

end
end GonalityDensity
