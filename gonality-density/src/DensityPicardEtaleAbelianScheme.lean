import DensityPicardTranslatedAtlasEtaleStage
import DensityPicardActualModularStrictHensel
import DensityPicardAbelProperImage
import DensityPicardDegreeComponentClosed

/-!
# Actual Picard and Abel models over a surjective arithmetic étale stage

The simultaneous section supplies all Picard degree components. The
relative degree-zero component is an abelian scheme, and the proper Abel
morphism represents the divisor-class construction on arbitrary tests.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

section Restriction

variable {S X T : Scheme.{u}} (f : X ⟶ S) (b : T ⟶ S)
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

local notation "q" => pullback.fst b f
local notation "F" => Subfunctor.toFunctor (relativePicardDegreeFppfSubfunctor f 0)

set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic degree-zero Picard functor of a pulled-back curve is
the restriction of the original fppf Picard functor. -/
def relativePicardDegreeZeroRestrictionIso :
    (relativePicardDegreeFppfSubfunctor q 0).toFunctor ≅ (Over.map b).op ⋙ F := by
  have : IsProper q := inferInstance
  have : SmoothOfRelativeDimension 1 q := inferInstance
  have : GeometricallyConnected q := inferInstance
  let e := (sheafToPresheaf _ _).mapIso (relativePicardDegreeZeroFppfSheafBaseChangeIso f b)
  exact (relativePicardDegreeZeroFppfSheafIso q).symm ≪≫
    Functor.isoWhiskerRight e (forget AddCommGrpCat) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (Over.map b).op (relativePicardDegreeZeroFppfSheafIso f)

end Restriction

section EtaleStage

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]
  (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] [IsLocalHom (algebraMap R Ω)]
  [Algebra (ResidueField R) Ω] [IsScalarTower R (ResidueField R) Ω]
  [Algebra.IsSeparable (ResidueField R) Ω]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "Orig" => Subfunctor.toFunctor (relativePicardDegreeFppfSubfunctor f 0)

include π Ω in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A smooth proper degree-zero representative, the full Picard scheme,
and every proper Abel morphism exist over one surjective affine étale
neighbourhood. The degree-zero model represents the restriction of the
actual arithmetic Picard functor, furnishing its canonical descent datum. -/
theorem exists_picardScheme_abelianScheme_and_properAbel_at_etaleStage :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (_ : Surjective (Spec.algebraMap R B))
      (_ : B →ₐ[R] StrictHenselization.algebra R Ω),
      let q := pullback.fst (Spec.algebraMap R B) f
      ∃ (hP : HasPicardScheme q) (J : AbelianScheme (Spec (.of B))),
        Nonempty (((Over.map (Spec.algebraMap R B)).op ⋙ Orig).RepresentableBy J.toOver) ∧
        Nonempty ((relativePicardDegreeFppfSubfunctor q 0).toFunctor.RepresentableBy J.toOver) ∧
        ∀ n : ℕ, letI := hP
          ∃ (H : Over (Spec (.of B)))
            (r : (relativeEffectiveCartierDegreeSubfunctor q n).toFunctor.RepresentableBy H),
            IsProper (effectiveDivisorAbelMorphism q r).left ∧
            ∀ {T : Scheme.{u}} (g : T ⟶ Spec (.of B)),
              effectiveDivisorAbelMorphism (pullback.fst g q) (relativeDivisorBaseChangeRepresentableBy q g r) ≫
                (picardSchemeBaseChangeIso q g).hom =
                  (Over.pullback g).map (effectiveDivisorAbelMorphism q r) := by
  let d := residueFibreGenus f (IsLocalRing.closedPoint R)
  have : ConnectedSpace ↥S := inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  have hd (x : S) : residueFibreGenus f x = d := residueFibreGenus_eq_of_preconnected π x _
  obtain ⟨H, ⟨r⟩⟩ := degreeDivisor_isRepresentable_of_finite_to_projectiveLine π d
  obtain ⟨B, _, _, hEt, hsurj, v, P, rP, hP, u, hu⟩ :=
    exists_smooth_picardZeroRestriction_at_strictHenselization_etaleStage π r Ω hd
  let b := Spec.algebraMap R B
  let Y := pullback b f
  let : Y.Over (Spec (.of B)) := ⟨pullback.fst b f⟩
  let q := Y ↘ Spec (.of B)
  have hpb : IsPullback (pullback.snd b f) (Y ↘ Spec (.of B)) f b :=
    (IsPullback.of_hasPullback b f).flip
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  have : IsProper (Y ↘ Spec (.of B)) := MorphismProperty.of_isPullback hpb inferInstance
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of B)) :=
    MorphismProperty.of_isPullback hpb inferInstance
  have : GeometricallyIntegral (Y ↘ Spec (.of B)) := MorphismProperty.of_isPullback hpb inferInstance
  have : GeometricallyConnected f := inferInstance
  let e := relativePicardDegreeZeroRestrictionIso f b
  let rP' := rP.ofIso e.symm
  let : HasPicardComponent (Y ↘ Spec (.of B)) 0 := rP'.isRepresentable
  let a : Spec (.of B) ⟶ Y := pullback.lift (𝟙 _) u (by simpa using hu.symm)
  have ha : a ≫ q = 𝟙 _ := pullback.lift_fst _ _ _
  let : ∀ i : ℤ, HasPicardComponent (Y ↘ Spec (.of B)) i :=
    fun i ↦ hasPicardComponent_of_section q a ha i
  let i := (picardComponentRepresentableBy q 0).uniqueUpToIso rP'
  have : IsIso i.hom.left := (Over.forget (Spec (.of B))).map_isIso i.hom
  have : Smooth (picardComponent q 0).hom := by rw [← Over.w i.hom]; infer_instance
  obtain ⟨j, hj, hjo⟩ := exists_finite_to_projectiveLine_of_affine_baseChange hpb π
  have : IsSeparated (picardComponent q 0).hom :=
    isSeparated_picardComponent_zero_of_finite_to_projectiveLine j
  have hgen (x : Spec (.of B)) : residueFibreGenus q x ≤ d := by
    change residueFibreGenus (Y ↘ Spec (.of B)) x ≤ d
    rw [residueFibreGenus_eq_of_isPullback hpb, hd]
  obtain ⟨θ⟩ := nonempty_relativePicardDegreeOfSection q a ha (d : ℤ)
  obtain ⟨hUC, hGC⟩ := universallyClosed_and_geometricallyConnected_picardComponent_zero j d hgen θ
  have : IsProper (picardComponent q 0).hom := ⟨⟩
  let G : AbelianScheme (Spec (.of B)) :=
    ⟨picardComponent q 0, inferInstance, inferInstance, inferInstance, hGC⟩
  let hFull : HasPicardScheme q := hasPicardScheme_of_represented_degree_components j
  let := hFull
  let rG := picardComponentRepresentableBy q 0
  refine ⟨B, inferInstance, inferInstance, hEt, hsurj, v, hFull, G, ⟨rG.ofIso e⟩, ⟨rG⟩, ?_⟩
  intro n
  obtain ⟨D, ⟨rD⟩⟩ := degreeDivisor_isRepresentable_of_finite_to_projectiveLine j n
  exact ⟨D, rD, isProper_effectiveDivisorAbelMorphism_of_pointed j a ha n rD,
    fun g ↦ effectiveDivisorAbelMorphism_baseChange q g rD⟩

end EtaleStage

section Modular

open NajmanSupersingular.YOneModel

local notation "R" => modularThreeDVR
local notation "κ" => ResidueField modularThreeDVR
local notation "Ω" => AlgebraicClosure (ResidueField modularThreeDVR)

private instance : PerfectField κ := PerfectField.of_ringEquiv modularThreeResidueFieldIso.symm

private instance : IsLocalHom (algebraMap modularThreeDVR Ω) := by
  rw [IsScalarTower.algebraMap_eq modularThreeDVR κ Ω]
  infer_instance

private instance modularThreeProper (k : ℕ) : IsProper (densityModularThreeStructure k) :=
  (densityModularThreeStructure_good k).2.1

private instance modularThreeSmooth (k : ℕ) : SmoothOfRelativeDimension 1 (densityModularThreeStructure k) :=
  (densityModularThreeStructure_good k).1

private instance modularThreeGeometricallyIntegral (k : ℕ) :
    GeometricallyIntegral (densityModularThreeStructure k) :=
  (densityModularThreeStructure_good k).2.2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- The normalized modular family at three has an actual relative Picard
scheme, abelian Jacobian, and proper Abel morphisms on one marked
surjective affine étale neighbourhood of the arithmetic DVR. -/
theorem exists_densityModularThreePicard_and_properAbel_at_etaleStage (k : ℕ) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (_ : Surjective (Spec.algebraMap R B))
      (_ : B →ₐ[R] modularThreeStrictHenselDVR),
      let q := pullback.fst (Spec.algebraMap R B) (densityModularThreeStructure k)
      ∃ (hP : HasPicardScheme q) (J : AbelianScheme (Spec (.of B))),
        Nonempty (((Over.map (Spec.algebraMap R B)).op ⋙
          (relativePicardDegreeFppfSubfunctor (densityModularThreeStructure k) 0).toFunctor).RepresentableBy
            J.toOver) ∧
        Nonempty ((relativePicardDegreeFppfSubfunctor q 0).toFunctor.RepresentableBy J.toOver) ∧
        ∀ n : ℕ, letI := hP
          ∃ (H : Over (Spec (.of B)))
            (r : (relativeEffectiveCartierDegreeSubfunctor q n).toFunctor.RepresentableBy H),
            IsProper (effectiveDivisorAbelMorphism q r).left ∧
            ∀ {T : Scheme} (g : T ⟶ Spec (.of B)),
              effectiveDivisorAbelMorphism (pullback.fst g q) (relativeDivisorBaseChangeRepresentableBy q g r) ≫
                (picardSchemeBaseChangeIso q g).hom =
                  (Over.pullback g).map (effectiveDivisorAbelMorphism q r) := by
  let : (densityModularThreeModel k).Over (Spec (.of R)) := ⟨densityModularThreeStructure k⟩
  obtain ⟨hs, hp, hi⟩ := densityModularThreeStructure_good k
  have : SmoothOfRelativeDimension 1 (densityModularThreeModel k ↘ Spec (.of R)) := hs
  have : IsProper (densityModularThreeModel k ↘ Spec (.of R)) := hp
  have : GeometricallyIntegral (densityModularThreeModel k ↘ Spec (.of R)) := hi
  obtain ⟨j, hj, hOver⟩ := densityModularThree_exists_finite_map k
  exact exists_picardScheme_abelianScheme_and_properAbel_at_etaleStage j Ω

end Modular

#print axioms relativePicardDegreeZeroRestrictionIso
#print axioms exists_picardScheme_abelianScheme_and_properAbel_at_etaleStage
#print axioms exists_densityModularThreePicard_and_properAbel_at_etaleStage

end
end GonalityDensity
