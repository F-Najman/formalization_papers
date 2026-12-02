import TatePuncturedSignDescent
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Free
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.UniversalProperty

/-!
# The scheme quotient of exact-order Tate markings by sign
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AffineInvariantQuotient

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N] (E : EllObj (levelInvertBase N))

private abbrev G := Multiplicative (ZMod 2)
private abbrev negGenerator : G := .ofAdd 1

private theorem sign_cases (g : G) : g = 1 ∨ g = negGenerator := by
  revert g
  decide

private abbrev Z := (naiveLevelCover N E).left
private abbrev A : Type := Γ(Z N E, ⊤)
private abbrev s := (naiveLevelSign N E).left

private theorem sign_sq_left : s N E ≫ s N E = 𝟙 (Z N E) :=
  congrArg (fun f => f.left) (naiveLevelSign_sq N E)

private theorem signSections_involutive : Function.Involutive (s N E).appTop := by
  intro a
  have h := congrArg (fun f : Z N E ⟶ Z N E ↦ f.appTop a) (sign_sq_left N E)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h
  exact h

private def signSections : A N E ≃+* A N E :=
  RingEquiv.ofBijective (s N E).appTop.hom (signSections_involutive N E).bijective

private theorem signSections_sq : (signSections N E) ^ 2 = 1 := by
  rw [pow_two]
  ext a
  exact signSections_involutive N E a

private def signSectionsActionHom : G →* (A N E ≃+* A N E) :=
  (zmodMonoidHomEquiv 2 _).symm ⟨signSections N E, signSections_sq N E⟩

private instance signSectionsAction : MulSemiringAction G (A N E) :=
  MulSemiringAction.compHom (A N E) (signSectionsActionHom N E)

private theorem signGenerator_smul (a : A N E) :
    negGenerator • a = (s N E).appTop a := by
  change signSectionsActionHom N E negGenerator a = _
  rw [signSectionsActionHom, zmodMonoidHomEquiv_symm_apply_ofAdd_one]
  rfl

private theorem specComap_negGenerator :
    specComap (A N E) G negGenerator = Spec.map (s N E).appTop := by
  rw [specComap_def]
  congr 1

/-- The affine invariant quotient of the exact-order marking scheme by sign. -/
def naiveLevelSignQuotient : Scheme := quotient (A N E) G

variable [IsAffine (Z N E)]

/-- Projection from the exact-order scheme to the affine invariant quotient. -/
def naiveLevelSignProjection : Z N E ⟶ naiveLevelSignQuotient N E :=
  (Z N E).isoSpec.hom ≫ projection (A N E) G

/-- The quotient projection identifies the two signs of a marking. -/
theorem naiveLevelSign_comp_naiveLevelSignProjection :
    (naiveLevelSign N E).left ≫ naiveLevelSignProjection N E = naiveLevelSignProjection N E := by
  change s N E ≫ (Z N E).isoSpec.hom ≫ projection (A N E) G =
    (Z N E).isoSpec.hom ≫ projection (A N E) G
  rw [← Scheme.isoSpec_hom_naturality_assoc, ← specComap_negGenerator, specComap_projection]

/-- The sign quotient projection is surjective. -/
instance naiveLevelSignProjection_surjective : Surjective (naiveLevelSignProjection N E) :=
  inferInstanceAs (Surjective ((Z N E).isoSpec.hom ≫ projection (A N E) G))

/-- The action on the coordinate ring of the exact-order scheme is free. -/
private theorem signAction_free (hN : 4 ≤ N) (g : G) (hg : g ≠ 1) :
    Ideal.span (Set.range fun a : A N E ↦ g • a - a) = ⊤ := by
  rcases sign_cases g with h | rfl
  · exact (hg h).elim
  by_contra h
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
  let F := A N E ⧸ m
  let : Field F := Ideal.Quotient.field m
  let f : A N E →+* F := Ideal.Quotient.mk m
  have hf : f.comp (s N E).appTop.hom = f := by
    ext a
    change f ((s N E).appTop a) = f a
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply hle
    exact Ideal.subset_span ⟨a, congrArg (· - a) (signGenerator_smul N E a)⟩
  let p := Spec.map (CommRingCat.ofHom f) ≫ (Z N E).isoSpec.inv
  apply naiveLevelSign_no_fixedPoint N E hN p
  have hh : Spec.map (CommRingCat.ofHom f) ≫ Spec.map (s N E).appTop =
      Spec.map (CommRingCat.ofHom f) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext hf)
  calc
    p ≫ s N E = Spec.map (CommRingCat.ofHom f) ≫ (Z N E).isoSpec.inv ≫ s N E :=
      Category.assoc _ _ _
    _ = Spec.map (CommRingCat.ofHom f) ≫ Spec.map (s N E).appTop ≫ (Z N E).isoSpec.inv := by
      rw [Scheme.isoSpec_inv_naturality]
    _ = p := by rw [← Category.assoc, hh]

/-- The projection to the sign quotient is finite étale. -/
theorem naiveLevelSignProjection_finite_etale (hN : 4 ≤ N) :
    IsFinite (naiveLevelSignProjection N E) ∧ Etale (naiveLevelSignProjection N E) := by
  have := isFinite_projection_of_free (signAction_free N E hN)
  have := etale_projection (signAction_free N E hN)
  exact ⟨inferInstanceAs (IsFinite ((Z N E).isoSpec.hom ≫ projection (A N E) G)),
    inferInstanceAs (Etale ((Z N E).isoSpec.hom ≫ projection (A N E) G))⟩

private theorem classifyingMap_invariant (hN : 4 ≤ N) (g : G) :
    specComap (A N E) G g ≫ (Z N E).isoSpec.inv ≫ naiveLevelCoverToModularPullback N E hN =
      (Z N E).isoSpec.inv ≫ naiveLevelCoverToModularPullback N E hN := by
  rcases sign_cases g with rfl | rfl
  · rw [specComap_one, Category.id_comp]
  · rw [specComap_negGenerator, ← Category.assoc, Scheme.isoSpec_inv_naturality, Category.assoc,
      naiveLevelSign_comp_naiveLevelCoverToModularPullback]

/-- The actual punctured modular comparison morphism descends through the affine sign quotient. -/
def naiveLevelSignQuotientToModularPullback (hN : 4 ≤ N) :
    naiveLevelSignQuotient N E ⟶ pullback (primeToLevelModularJMap N) (ellipticFamilyJMap N E) :=
  descOfFinite ((Z N E).isoSpec.inv ≫ naiveLevelCoverToModularPullback N E hN)
    (classifyingMap_invariant N E hN)

set_option backward.isDefEq.respectTransparency false in
/-- The quotient comparison recovers the original moduli morphism on the marking scheme. -/
theorem naiveLevelSignProjection_comp_toModularPullback (hN : 4 ≤ N) :
    naiveLevelSignProjection N E ≫ naiveLevelSignQuotientToModularPullback N E hN =
      naiveLevelCoverToModularPullback N E hN := by
  unfold naiveLevelSignProjection naiveLevelSignQuotientToModularPullback
  rw [Category.assoc, projection_descOfFinite, Iso.hom_inv_id_assoc]

instance puncturedTateNaiveLevel_isAffine (R : Type) [CommRing R]
    [Algebra (PrimeToLevelRing N) R] : IsAffine (Z N (puncturedTateFamily N R)) := by
  have : IsAffine (puncturedTateFamily N R).base :=
    inferInstanceAs (IsAffine (Spec (.of (PuncturedTateDisk R))))
  have h := (puncturedTateNaiveLevel_finite_etale N R).1
  exact isAffine_of_isAffineHom (naiveLevelCover N (puncturedTateFamily N R)).hom

/-- The sign quotient over the punctured Tate disk is itself finite étale over that disk. -/
theorem puncturedTateSignQuotient_finite_etale (hN : 4 ≤ N) (R : Type) [CommRing R]
    [Algebra (PrimeToLevelRing N) R] :
    let E := puncturedTateFamily N R
    let f := naiveLevelSignQuotientToModularPullback N E hN ≫ pullback.snd _ _
    IsFinite f ∧ Etale f := by
  let E := puncturedTateFamily N R
  let U := naiveLevelSignQuotient N E
  let g := naiveLevelSignProjection N E
  let f : U ⟶ E.base := naiveLevelSignQuotientToModularPullback N E hN ≫ pullback.snd _ _
  change IsFinite f ∧ Etale f
  have hg : Etale g := (naiveLevelSignProjection_finite_etale N E hN).2
  have hgs : Surjective g :=
    inferInstanceAs (Surjective ((Z N E).isoSpec.hom ≫ projection (A N E) G))
  have hgf : g ≫ f = (naiveLevelCover N E).hom := by
    rw [← Category.assoc, naiveLevelSignProjection_comp_toModularPullback]
    unfold naiveLevelCoverToModularPullback
    exact pullback.lift_snd _ _ _
  have hge : Etale (g ≫ f) := by
    rw [hgf]
    exact (puncturedTateNaiveLevel_finite_etale N R).2
  have : LocallyOfFinitePresentation f := .of_comp_surjective g f
  have he : Etale f := .of_comp_surjective g f
  have : IsFinite (g ≫ f) := by
    rw [hgf]
    exact (puncturedTateNaiveLevel_finite_etale N R).1
  have : UniversallyClosed f := .of_comp_surjective g f
  have : IsAffine U := inferInstanceAs (IsAffine (Spec (.of (FixedPoints.subring (A N E) G))))
  have : IsAffine E.base := inferInstanceAs (IsAffine (Spec (.of (PuncturedTateDisk R))))
  have : IsAffineHom f := inferInstance
  have : IsProper f := ⟨⟩
  exact ⟨(IsFinite.iff_isProper_and_isAffineHom (f := f)).2 ⟨inferInstance, inferInstance⟩, he⟩

#print axioms puncturedTateSignQuotient_finite_etale
#print axioms naiveLevelSign_comp_naiveLevelSignProjection
#print axioms naiveLevelSignProjection_finite_etale
#print axioms naiveLevelSignQuotientToModularPullback
#print axioms naiveLevelSignProjection_comp_toModularPullback
#print axioms puncturedTateNaiveLevel_isAffine

end
end NajmanSupersingular.YOneModel
