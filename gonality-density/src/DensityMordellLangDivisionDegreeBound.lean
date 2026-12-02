import DensityMordellLangKummerLocal
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.IdealSheaf.Section

/-! # Uniform residue-degree bounds on division fibres -/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj

namespace GonalityDensity

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The residue degree of any point of a finite scheme over a field is at most its rank. -/
theorem residueDegree_le_finrank_of_finite {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsFinite f] (x : X)
    (s : Spec (CommRingCat.of k)) : f.residueDegree x ≤ f.finrank s := by
  classical
  have hpre := f.finite_preimage_singleton s
  have hfin : (Set.univ : Set X).Finite :=
    hpre.subset fun y _ ↦ show f y = s from Subsingleton.elim _ _
  have : Finite X := Set.finite_univ_iff.mp hfin
  let : Fintype X := Fintype.ofFinite X
  have : IsLocallyArtinian X := .of_locallyQuasiFinite f
  have : IsAffine X := isAffine_of_isAffineHom f
  let y : (⊤ : X.Opens) := ⟨x, trivial⟩
  let : Algebra Γ(X, ⊤) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk y
  have hloc := (isAffineOpen_top X).isLocalization_stalk y
  have : IsArtinianRing Γ(X, ⊤) :=
    IsLocallyArtinian.isArtinianRing_presheaf_obj ⟨⊤, isAffineOpen_top X⟩
  have : IsArtinianRing (X.presheaf.stalk x) :=
    IsArtinianRing.localization_artinian ((isAffineOpen_top X).primeIdealOf y).asIdeal.primeCompl _
  have hlength : 0 < (Module.length (X.presheaf.stalk x) (X.presheaf.stalk x)).toNat :=
    ENat.toNat_pos Module.length_pos.ne' Module.length_ne_top
  rw [f.finrank_eq_finsum_residueDegree_mul_length s, finsum_eq_sum_of_fintype]
  refine (Nat.le_mul_of_pos_right _ hlength).trans ?_
  exact Finset.single_le_sum
    (f := fun y : X ↦ f.residueDegree y *
      (Module.length (X.presheaf.stalk y) (X.presheaf.stalk y)).toNat)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary division fibre is a closed subscheme of a separated group scheme. -/
theorem isClosedImmersion_abelianDivisionFibrePoint {R : Type u} [CommRing R]
    (G : Over (Spec (.of R))) [GrpObj G] [IsSeparated G.hom]
    (n : ℕ) (P : 𝟙_ (Over (Spec (.of R))) ⟶ G) :
    IsClosedImmersion (abelianDivisionFibrePoint G n P) := by
  have := P.left.isClosedImmersion_of_comp_eq_id (Over.w P)
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (IsPullback.of_hasPullback ((𝟙 G) ^ n).left P.left).flip inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- The same bound controls the residue degrees of division points of every rational section. -/
theorem exists_abelianDivisionFibre_residueDegree_bound {k : Type u} [Field k]
    (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G] [IsProper G.hom] [Smooth G.hom]
    [PreconnectedSpace G.left] (n : ℕ) (hn : IsUnit (n : k)) :
    ∃ b : ℕ, ∀ (P : 𝟙_ (Over (Spec (.of k))) ⟶ G) (x : abelianDivisionFibre G n P),
      (abelianDivisionFibreStructure G n P).residueDegree x ≤ b := by
  let m := ((𝟙 G) ^ n).left
  have : IsFinite m := finite_npow_groupScheme_localBase G n hn
  have : Etale m := etale_npow_groupScheme_localBase G n hn
  let s : Spec (.of k) := IsLocalRing.closedPoint k
  refine ⟨m.finrank ((η[G]).left s), fun P x ↦ ?_⟩
  obtain ⟨hf, _⟩ := finite_etale_abelianDivisionFibre G n hn P
  refine (residueDegree_le_finrank_of_finite (abelianDivisionFibreStructure G n P) x s).trans ?_
  change (pullback.snd m P.left).finrank s ≤ m.finrank _
  rw [Scheme.Hom.finrank_pullback_snd, m.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace
    (P.left s) ((η[G]).left s)]

#print axioms residueDegree_le_finrank_of_finite
#print axioms isClosedImmersion_abelianDivisionFibrePoint
#print axioms exists_abelianDivisionFibre_residueDegree_bound

end
end GonalityDensity
