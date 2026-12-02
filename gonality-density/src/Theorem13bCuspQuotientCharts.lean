import Theorem13bCuspBasisCharts

/-! Tame normalization charts pass to finite étale images of the relative Tate marking cover. -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry Polynomial PowerSeries
open scoped PowerSeries TensorProduct

namespace NajmanSupersingular.YOneModel

noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 2500
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable (N : ℕ) [NeZero N]
variable (R : Type) [CommRing R] [IsDomain R] [Algebra (PrimeToLevelRing N) R]

local notation "A" => R⟦X⟧
local notation "D" => PuncturedTateDisk R
local notation "K" => FractionRing R⟦X⟧
local notation "T" => puncturedTateBasisCover N R

private abbrev basisMap : (T).left ⟶ Spec (.of D) := (T).hom
local notation "t" => basisMap N R

variable {U : Scheme}

/-- The punctured-disk algebra on the sections of a Tate cover. -/
abbrev tateSectionsAlgebra (f : U ⟶ Spec (.of D)) : Algebra D Γ(U, ⊤) :=
  ((Scheme.ΓSpecIso (.of D)).inv ≫ f.appTop).hom.toAlgebra


set_option backward.isDefEq.respectTransparency false in
/-- After adjoining the Kummer period root, every finite étale image of the full Tate marking
cover splits. This criterion applies to quotients without any assumption on their group order. -/
theorem tateSections_kummer_isFiniteSplit_of_surjective (u : U ⟶ Spec (.of D)) [IsFinite u] [Etale u]
    (m : (T).left ⟶ U) [Surjective m] (hm : m ≫ u = t)
    (ζ : Rˣ) (hζ : (cyclotomic N R).IsRoot (ζ : R)) :
    let := tateSectionsAlgebra R u
    let := (tateKummerPuncturedFractionRingHom R N (NeZero.ne N)).toAlgebra
    Algebra.IsFiniteSplit K (K ⊗[D] Γ(U, ⊤)) := by
  let := tateSectionsAlgebra R u
  let := (tateKummerPuncturedFractionRingHom R N (NeZero.ne N)).toAlgebra
  let v : Spec (.of K) ⟶ Spec (.of D) := tateBasisKummerMap N R
  let a := (Over.pullback v).map (Over.homMk m hm : Over.mk t ⟶ Over.mk u)
  have : Surjective a.left := MorphismProperty.of_isPullback
    (Over.isPullback_pullback_map_left v (Over.homMk m hm : Over.mk t ⟶ Over.mk u)).flip
    (inferInstance : Surjective m)
  let g := pullback.snd u v
  have : IsFinite g := inferInstanceAs (IsFinite (pullback.snd u v))
  have : Etale g := inferInstanceAs (Etale (pullback.snd u v))
  have hS := puncturedTateBasisCover_kummer_isFiniteSplit N R
    (algebraMap R (FractionRing R)) (IsFractionRing.injective R (FractionRing R)) ζ hζ
  have hG := tateFieldSections_isFiniteSplit_of_surjective g (pullback.snd t v) a.left (Over.w a) hS
  have : IsAffine U := isAffine_of_isAffineHom u
  let S := Γ(U, ⊤)
  have hu : u = U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap D S)) := by
    have ha : CommRingCat.ofHom (algebraMap D S) = (Scheme.ΓSpecIso (.of D)).inv ≫ u.appTop := rfl
    rw [Scheme.isoSpec_hom, ha, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  obtain ⟨e, _, he⟩ := Scheme.Hom.exists_pullback_isoSpec_tensorProduct u v (.of D) (.of K) S
    (Iso.refl _) U.isoSpec (Iso.refl _) (by simpa only [Iso.refl_hom, Category.comp_id] using hu)
    (by change v ≫ 𝟙 _ = 𝟙 _ ≫ v; simp)
  apply tateField_isFiniteSplit_of_SpecSections
  apply tateFieldSections_isFiniteSplit_of_iso g _ e.symm
  · change e.inv ≫ pullback.snd u v = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : K →+* K ⊗[D] S))
    simpa only [Iso.refl_inv, Category.comp_id] using he
  · exact hG

/-- The formal disk algebra on sections, induced by the puncture map. -/
abbrev tateSectionsPowerSeriesAlgebra (f : U ⟶ Spec (.of D)) : Algebra A Γ(U, ⊤) :=
  let := tateSectionsAlgebra R f
  ((algebraMap D Γ(U, ⊤)).comp (algebraMap A D)).toAlgebra

/-- The normalization in a finite étale punctured-disk image of the full Tate marking cover
is a product of tame root charts. -/
theorem tateSections_integralClosure_has_tameCharts [IsLocalRing R] [IsRegularRing R]
    (u : U ⟶ Spec (.of D)) [IsFinite u] [Etale u] (m : (T).left ⟶ U) [Surjective m] (hm : m ≫ u = t)
    (ζ : Rˣ) (hζ : (cyclotomic N R).IsRoot (ζ : R)) :
    let := tateSectionsPowerSeriesAlgebra R u
    IsFiniteProductOfStandardTameCovers A (integralClosure A Γ(U, ⊤)) PowerSeries.X := by
  let := tateSectionsAlgebra R u
  let := tateSectionsPowerSeriesAlgebra R u
  have : IsScalarTower A D Γ(U, ⊤) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsAffine U := isAffine_of_isAffineHom u
  have : Module.Finite D Γ(U, ⊤) := u.moduleFinite_appTop rfl
  have : Algebra.Etale D Γ(U, ⊤) := RingHom.Etale.toAlgebra <|
    RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv))
      (HasRingHomProperty.appTop @Etale u inferInstance)
  exact puncturedTateIntegralClosure_has_tameCharts_of_split N R _
    (tateSections_kummer_isFiniteSplit_of_surjective N R u m hm ζ hζ)

#print axioms tateSections_kummer_isFiniteSplit_of_surjective
#print axioms tateSections_integralClosure_has_tameCharts

end
end NajmanSupersingular.YOneModel
