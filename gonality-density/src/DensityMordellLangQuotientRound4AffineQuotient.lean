import DensityMordellLangQuotientRound4StableAffine
import DensityMordellLangQuotientRound4FiniteRestriction
import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation
import TauCeti.AlgebraicGeometry.Restrict

/-!
# A representable quotient on a stable affine open
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open TauCeti.CategoryTheory

namespace GonalityDensity

noncomputable section

universe u

variable {X R : Scheme.{u}} (p₁ p₂ : R ⟶ X) (V : X.Opens)
  (hV : p₁ ⁻¹ᵁ V = p₂ ⁻¹ᵁ V)

/-- The second projection of a relation restricted to an orbit-stable open. -/
def stableRelationSnd : (p₁ ⁻¹ᵁ V).toScheme ⟶ V.toScheme :=
  p₂.resLE V (p₁ ⁻¹ᵁ V) hV.le

@[reassoc (attr := simp)]
theorem stableRelationSnd_ι :
    stableRelationSnd p₁ p₂ V hV ≫ V.ι = (p₁ ⁻¹ᵁ V).ι ≫ p₂ :=
  p₂.resLE_comp_ι hV.le

set_option backward.isDefEq.respectTransparency false in
/-- Restricting to a stable open preserves the relation on every test scheme. -/
theorem stableRelation_ofPairHom_iff {Z : Scheme.{u}} (a b : Z ⟶ V.toScheme) :
    Rel.ofPairHom (p₁ ∣_ V) (stableRelationSnd p₁ p₂ V hV) Z a b ↔
      Rel.ofPairHom p₁ p₂ Z (a ≫ V.ι) (b ≫ V.ι) := by
  constructor
  · rintro ⟨r, h₁, h₂⟩
    refine ⟨r ≫ (p₁ ⁻¹ᵁ V).ι, ?_, ?_⟩
    · rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, h₁]
    · rw [Category.assoc, ← stableRelationSnd_ι p₁ p₂ V hV, ← Category.assoc, h₂]
  · rintro ⟨r, h₁, h₂⟩
    let pb := isPullback_morphismRestrict p₁ V
    let s := pb.lift a r h₁.symm
    have hs : s ≫ (p₁ ⁻¹ᵁ V).ι = r := pb.lift_snd _ _ _
    refine ⟨s, pb.lift_fst _ _ _, (cancel_mono V.ι).mp ?_⟩
    rw [Category.assoc, stableRelationSnd_ι, ← Category.assoc, hs, h₂]

set_option backward.isDefEq.respectTransparency false in
/-- The restricted projections are a scheme-theoretic equivalence relation. -/
theorem isEquivalenceRelation_stableRelation [IsEquivalenceRelation p₁ p₂] :
    IsEquivalenceRelation (p₁ ∣_ V) (stableRelationSnd p₁ p₂ V hV) := by
  refine TauCeti.CategoryTheory.isEquivalenceRelation_iff.mpr ⟨?_, ?_⟩
  · refine ⟨fun Z a b h₁ h₂ ↦ (cancel_mono (p₁ ⁻¹ᵁ V).ι).mp ?_⟩
    refine JointlyMono₂.right_cancellation (p₁ := p₁) (p₂ := p₂) _ _ ?_ ?_
    · simpa only [Category.assoc, morphismRestrict_ι] using
        congrArg (fun f ↦ f ≫ V.ι) h₁
    · simpa only [Category.assoc, stableRelationSnd_ι] using
        congrArg (fun f ↦ f ≫ V.ι) h₂
  · intro Z
    have e := (inferInstance : IsEquivalenceRelation p₁ p₂).equivalence_ofPairHom Z
    exact ⟨fun a ↦ (stableRelation_ofPairHom_iff p₁ p₂ V hV a a).mpr (e.refl _),
      fun h ↦ (stableRelation_ofPairHom_iff p₁ p₂ V hV _ _).mpr
        (e.symm ((stableRelation_ofPairHom_iff p₁ p₂ V hV _ _).mp h)),
      fun h h' ↦ (stableRelation_ofPairHom_iff p₁ p₂ V hV _ _).mpr
        (e.trans ((stableRelation_ofPairHom_iff p₁ p₂ V hV _ _).mp h)
          ((stableRelation_ofPairHom_iff p₁ p₂ V hV _ _).mp h'))⟩

set_option backward.isDefEq.respectTransparency false in
/-- An affine étale equivalence relation on an affine integral characteristic-zero
scheme has a stable affine generic open on which its quotient is affine and
the quotient map is finite faithfully flat. The formula holds on all test schemes. -/
theorem exists_affine_quotient_on_stable_open [IsAffine X] [IsIntegral X] [IsAffine R]
    [CharZero Γ(X, ⊤)] [IsEquivalenceRelation p₁ p₂] [Etale p₁] [Etale p₂] :
    ∃ V : X.Opens, genericPoint X ∈ V ∧ IsAffineOpen V ∧
      p₁ ⁻¹ᵁ V = p₂ ⁻¹ᵁ V ∧ ∃ (Q : Scheme.{u}) (q : V.toScheme ⟶ Q),
        IsAffine Q ∧ IsFinite q ∧ Flat q ∧ Surjective q ∧ LocallyOfFinitePresentation q ∧
        ∀ (Z : Scheme.{u}) (a b : Z ⟶ V.toScheme),
          a ≫ q = b ≫ q ↔ Rel.ofPairHom p₁ p₂ Z (a ≫ V.ι) (b ≫ V.ι) := by
  obtain ⟨r, hr, hfin⟩ := exists_finite_morphismRestrict_basicOpen_of_etale_of_affine p₁
  let U := X.basicOpen r
  let V := relationStableInterior p₁ p₂ U
  have hVg : genericPoint X ∈ V := genericPoint_mem_relationStableInterior p₁ p₂ U hr
  have hVa : IsAffineOpen V := isAffineOpen_relationStableInterior_basicOpen p₁ p₂ r
  have hV : p₁ ⁻¹ᵁ V = p₂ ⁻¹ᵁ V := preimage_relationStableInterior_eq p₁ p₂ inferInstance U
  have hVU : V ≤ U := fun x hx ↦ ((mem_relationStableInterior_iff p₁ p₂ U x).mp hx).1
  let fst := p₁ ∣_ V
  let snd := stableRelationSnd p₁ p₂ V hV
  let _ : IsAffine V := hVa
  have : IsFinite fst := IsZariskiLocalAtTarget.restrict_of_le @IsFinite hfin hVU
  have : Flat fst := inferInstanceAs (Flat (p₁ ∣_ V))
  have : LocallyOfFinitePresentation fst := inferInstanceAs (LocallyOfFinitePresentation (p₁ ∣_ V))
  have : IsEquivalenceRelation fst snd := isEquivalenceRelation_stableRelation p₁ p₂ V hV
  let Q := fst.affineCoequalizer snd
  let q := fst.affineCoequalizerπ snd
  have hK := fst.isKernelPair_affineCoequalizerπ snd
  refine ⟨V, hVg, hVa, hV, Q, q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [Q, Scheme.Hom.affineCoequalizer]
    infer_instance
  · exact inferInstanceAs (IsFinite (fst.affineCoequalizerπ snd))
  · exact inferInstanceAs (Flat (fst.affineCoequalizerπ snd))
  · exact inferInstanceAs (Surjective (fst.affineCoequalizerπ snd))
  · exact inferInstanceAs (LocallyOfFinitePresentation (fst.affineCoequalizerπ snd))
  · intro Z a b
    rw [← stableRelation_ofPairHom_iff p₁ p₂ V hV a b]
    constructor
    · intro h
      exact ⟨hK.lift a b h, hK.lift_fst _ _ _, hK.lift_snd _ _ _⟩
    · rintro ⟨s, hs₁, hs₂⟩
      rw [← hs₁, ← hs₂, Category.assoc, Category.assoc, hK.w]

#print axioms stableRelation_ofPairHom_iff
#print axioms isEquivalenceRelation_stableRelation
#print axioms exists_affine_quotient_on_stable_open

end
end GonalityDensity
