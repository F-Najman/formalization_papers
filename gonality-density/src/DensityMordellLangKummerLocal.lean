import DensityMordellLangAbelianPower
import DensityAbelianTranslateSpecialization

/-!
# Local multiplication fibres for weak Mordell–Weil

Over a DVR, a rational point of the generic fibre of a proper commutative
group scheme extends to a section. Its division fibre is finite étale if
the group is smooth and the integer is invertible in the DVR.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

noncomputable section

namespace GonalityDensity

universe u

variable {R : Type u} [CommRing R]

/-- The division fibre of an actual section of a commutative group scheme. -/
def abelianDivisionFibre (G : Over (Spec (.of R))) [GrpObj G]
    (n : ℕ) (P : 𝟙_ (Over (Spec (.of R))) ⟶ G) : Scheme.{u} :=
  pullback ((𝟙 G) ^ n).left P.left

/-- The structure morphism of the division fibre over the coefficient scheme. -/
abbrev abelianDivisionFibreStructure (G : Over (Spec (.of R))) [GrpObj G]
    (n : ℕ) (P : 𝟙_ (Over (Spec (.of R))) ⟶ G) :
    abelianDivisionFibre G n P ⟶ Spec (.of R) :=
  pullback.snd ((𝟙 G) ^ n).left P.left

/-- Forgetting the equation on a division point gives a point of the group scheme. -/
abbrev abelianDivisionFibrePoint (G : Over (Spec (.of R))) [GrpObj G]
    (n : ℕ) (P : 𝟙_ (Over (Spec (.of R))) ⟶ G) :
    abelianDivisionFibre G n P ⟶ G.left :=
  pullback.fst ((𝟙 G) ^ n).left P.left

set_option backward.isDefEq.respectTransparency false in
/-- Invertible-order division fibres over local bases are finite étale for smooth proper
commutative group schemes. -/
theorem finite_etale_abelianDivisionFibre [IsLocalRing R]
    (G : Over (Spec (.of R))) [GrpObj G] [IsCommMonObj G] [IsProper G.hom] [Smooth G.hom]
    (n : ℕ) (hn : IsUnit (n : R)) (P : 𝟙_ (Over (Spec (.of R))) ⟶ G) :
    IsFinite (abelianDivisionFibreStructure G n P) ∧ Etale (abelianDivisionFibreStructure G n P) := by
  have h := IsPullback.of_hasPullback ((𝟙 G) ^ n).left P.left
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite) h
    (finite_npow_groupScheme_localBase G n hn),
    MorphismProperty.of_isPullback (P := @Etale) h (etale_npow_groupScheme_localBase G n hn)⟩

set_option backward.isDefEq.respectTransparency false in
/-- A point with prescribed multiple lifts to the actual division fibre. -/
theorem exists_abelianDivisionFibrePoint (G : Over (Spec (.of R))) [GrpObj G]
    (n : ℕ) (P : 𝟙_ (Over (Spec (.of R))) ⟶ G)
    {T : Scheme.{u}} (a : T ⟶ Spec (.of R)) (Q : Over.mk a ⟶ G)
    (hQ : (Q ^ n).left = a ≫ P.left) :
    ∃ x : T ⟶ abelianDivisionFibre G n P,
      x ≫ abelianDivisionFibreStructure G n P = a ∧
      x ≫ abelianDivisionFibrePoint G n P = Q.left := by
  have h : Q.left ≫ ((𝟙 G) ^ n).left = a ≫ P.left := by
    rw [← Over.comp_left, MonObj.comp_pow, Category.comp_id, hQ]
  exact ⟨pullback.lift Q.left a h, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩

set_option backward.isDefEq.respectTransparency false in
/-- Division of a rational point on a proper smooth model is represented by a finite étale
scheme over the DVR. Every point of the generic model with that multiple factors through it. -/
theorem exists_finite_etale_abelianDivisionFibre_over_dvr
    [IsDomain R] [IsDiscreteValuationRing R] {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    (G : Over (Spec (.of R))) [GrpObj G] [IsCommMonObj G] [IsProper G.hom] [Smooth G.hom]
    (n : ℕ) (hn : IsUnit (n : R))
    (P : Over.mk (Spec.algebraMap R K) ⟶ G) :
    ∃ P₀ : 𝟙_ (Over (Spec (.of R))) ⟶ G,
      Spec.algebraMap R K ≫ P₀.left = P.left ∧
      IsFinite (abelianDivisionFibreStructure G n P₀) ∧ Etale (abelianDivisionFibreStructure G n P₀) ∧
      ∀ {T : Scheme.{u}} (a : T ⟶ Spec (.of K))
        (Q : Over.mk (a ≫ Spec.algebraMap R K) ⟶ G) (hQ : (Q ^ n).left = a ≫ P.left),
        ∃ x : T ⟶ abelianDivisionFibre G n P₀,
          x ≫ abelianDivisionFibreStructure G n P₀ = a ≫ Spec.algebraMap R K ∧
          x ≫ abelianDivisionFibrePoint G n P₀ = Q.left := by
  obtain ⟨b, ⟨hb, hsec⟩, _⟩ :=
    existsUnique_section_extension_over_dvr G.hom P.left (Over.w P)
  let p₀ : 𝟙_ (Over (Spec (.of R))) ⟶ G := Over.homMk b hsec
  obtain ⟨hf, he⟩ := finite_etale_abelianDivisionFibre G n hn p₀
  refine ⟨p₀, hb, hf, he, ?_⟩
  intro T a Q hQ
  refine exists_abelianDivisionFibrePoint G n p₀ (a ≫ Spec.algebraMap R K) Q ?_
  change (Q ^ n).left = (a ≫ Spec.algebraMap R K) ≫ b
  rw [Category.assoc, hb, hQ]

#print axioms finite_etale_abelianDivisionFibre
#print axioms exists_finite_etale_abelianDivisionFibre_over_dvr

end GonalityDensity

