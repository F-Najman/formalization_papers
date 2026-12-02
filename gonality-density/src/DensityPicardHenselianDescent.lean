import DensityPicardHenselianFiniteModel
import DensityPicardHenselianAffineNeighbourhood
import DensityPicardFiniteDescentCore
import DensityPicardStableAffineDescent

/-!
# The neutral Picard scheme over a Henselian local base

Finite point sets of the étale-local model lie in quasi-affine opens.
Their stable interiors make descent effective for the actual Picard
sheaf. A section then gives the remaining degrees and proper Abel maps.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [HenselianLocalRing R]
  [PerfectField (ResidueField R)] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))]
  [GeometricallyIntegral (X ↘ Spec (.of R))]
  (π : X ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => X ↘ Spec (CommRingCat.of R)
local notation "F" => Subfunctor.toFunctor (relativePicardDegreeFppfSubfunctor f 0)

include π in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The degree-zero Picard functor is represented by a smooth proper
abelian scheme over the original Henselian local base. -/
theorem exists_picardComponentZeroAbelianScheme_over_henselian_perfectResidue :
    ∃ A : AbelianScheme S, Nonempty ((F).RepresentableBy A.toOver) := by
  obtain ⟨B, _, _, hEt, hB, _, J, ⟨e⟩⟩ := exists_picardZeroRestriction_over_henselian_finiteEtale π
  let b := Spec.algebraMap R B
  have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  have : IsLocalHom (algebraMap R B) := ((local_hom_tfae _).out 1 5).mpr
    (IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
      (algebraMap R B) (algebraMap_isIntegral_iff.mpr inferInstance) (maximalIdeal B)))
  have : Module.FaithfullyFlat R B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : Surjective b := inferInstanceAs (Surjective (Spec.algebraMap R B))
  have : Flat b := inferInstanceAs (Flat (Spec.algebraMap R B))
  have : IsFinite b := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hB)
  have : LocallyOfFinitePresentation b := inferInstanceAs
    (LocallyOfFinitePresentation (Spec.algebraMap R B))
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  have : Module.Finite R (ResidueField B) := Module.Finite.trans B _
  have : Module.Finite (ResidueField R) (ResidueField B) :=
    Module.Finite.of_restrictScalars_finite R _ _
  have : Algebra.IsAlgebraic (ResidueField R) (ResidueField B) :=
    Algebra.IsAlgebraic.of_finite _ _
  have : PerfectField (ResidueField B) := Algebra.IsAlgebraic.perfectField (ResidueField R)
  have : IsLocallyNoetherian J.toScheme := LocallyOfFiniteType.isLocallyNoetherian J.toOver.hom
  have : CompactSpace J.toScheme := QuasiCompact.compactSpace_of_compactSpace J.toOver.hom
  have : IsNoetherian J.toScheme := ⟨⟩
  obtain ⟨U, hU, hQA, hcover⟩ := exists_stableQuasiAffineCover_of_finite_points e.descentDatum
    (exists_quasiAffineOpen_containing_finite_points_on_abelianScheme_over_henselian J)
  let : HasPicardComponent f 0 := isRepresentable_of_fppf_stableQuasiAffineCover e
    (isSheaf_relativePicardDegreeFppfSubfunctor f 0) U hU hQA (fun x ↦ ⟨x, hcover x⟩)
  let r := picardComponentRepresentableBy f 0
  let i := ((Over.mapPullbackAdj b).representableByComp r).uniqueUpToIso e
  obtain ⟨hPr, hSm, hGeom⟩ := proper_smooth_geometricallyConnected_of_isIso_after_finite_flat b i.hom
  exact ⟨⟨picardComponent f 0, inferInstance, hPr, hSm, hGeom⟩, ⟨r⟩⟩

include π in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- A pointed curve over this Henselian local base has the full relative
Picard scheme and proper Abel maps in every degree. -/
theorem exists_picardScheme_abelianScheme_and_properAbel_over_henselian_perfectResidue
    (t : S ⟶ X) (ht : t ≫ f = 𝟙 S) :
    ∃ (hP : HasPicardScheme f) (J : AbelianScheme S),
      Nonempty ((F).RepresentableBy J.toOver) ∧
      ∀ n : ℕ, letI := hP
        ∃ (H : Over S) (r : (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy H),
          IsProper (effectiveDivisorAbelMorphism f r).left ∧
          ∀ {T : Scheme.{u}} (g : T ⟶ S),
            effectiveDivisorAbelMorphism (pullback.fst g f) (relativeDivisorBaseChangeRepresentableBy f g r) ≫
              (picardSchemeBaseChangeIso f g).hom =
                (Over.pullback g).map (effectiveDivisorAbelMorphism f r) := by
  obtain ⟨J, ⟨r⟩⟩ := exists_picardComponentZeroAbelianScheme_over_henselian_perfectResidue π
  let : HasPicardComponent f 0 := r.isRepresentable
  let i := (picardComponentRepresentableBy f 0).uniqueUpToIso r
  have : IsIso i.hom.left := (Over.forget S).map_isIso i.hom
  have : IsProper (picardComponent f 0).hom := by rw [← Over.w i.hom]; infer_instance
  let : ∀ n : ℤ, HasPicardComponent f n := fun n ↦ hasPicardComponent_of_section f t ht n
  let hFull := hasPicardScheme_of_represented_degree_components π
  let : HasPicardScheme f := hFull
  refine ⟨hFull, J, ⟨r⟩, ?_⟩
  intro n
  obtain ⟨D, ⟨rD⟩⟩ := degreeDivisor_isRepresentable_of_finite_to_projectiveLine π n
  exact ⟨D, rD, isProper_effectiveDivisorAbelMorphism_of_pointed π t ht n rD,
    fun g ↦ effectiveDivisorAbelMorphism_baseChange f g rD⟩

#print axioms exists_picardComponentZeroAbelianScheme_over_henselian_perfectResidue
#print axioms exists_picardScheme_abelianScheme_and_properAbel_over_henselian_perfectResidue

end
end GonalityDensity
