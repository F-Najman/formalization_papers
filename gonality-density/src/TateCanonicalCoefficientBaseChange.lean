import TateCanonicalEtaleCoefficients

/-!
# Coefficient base change on the canonical Tate formal chart
-/

open AlgebraicGeometry CategoryTheory Limits
open scoped PowerSeries TensorProduct

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]
variable (B R : Type) [CommRing B] [CommRing R]
variable [Algebra (PrimeToLevelRing N) B] [Algebra (PrimeToLevelRing N) R]
variable [Algebra B R] [IsScalarTower (PrimeToLevelRing N) B R]

local notation "Coeff" => PrimeToLevelRing N
local notation "S₀" => tateCanonicalFormalModel N B
local notation "S₁" => tateCanonicalFormalModel N R
local notation "C₀" => TateCanonicalFormalRing N B
local notation "C₁" => TateCanonicalFormalRing N R
local notation "p₀" => tateCanonicalFormalStructure N B
local notation "p₁" => tateCanonicalFormalStructure N R

/-- The formal base action on global functions of the canonical pullback. -/
abbrev tateCanonicalFormalBaseAlgebra (S : Type) [CommRing S] [Algebra Coeff S] :
    Algebra S⟦X⟧ (TateCanonicalFormalRing N S) :=
  (tateCanonicalFormalStructure N S).sectionsAlgebra ⊤

local instance : Algebra B⟦X⟧ C₀ := tateCanonicalFormalBaseAlgebra N B
local instance : Algebra R⟦X⟧ C₁ := tateCanonicalFormalBaseAlgebra N R
local instance : Algebra B⟦X⟧ R⟦X⟧ := tateCoefficientPowerSeriesAlgebra B R

private def tateCoeffSpecMap {D E : Type} [CommRing D] [CommRing E] [Algebra D E] :
    Spec (.of E⟦X⟧) ⟶ Spec (.of D⟦X⟧) :=
  Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap D E)))

omit [NeZero N] in
private theorem tateCoeffSpecMap_comp_j :
    tateCoeffSpecMap (D := B) (E := R) ≫ tateFormalJMap N B = tateFormalJMap N R := by
  have hB := tateCoefficientDiskMap_comp N B
  have hR := tateCoefficientDiskMap_comp N R
  change tateCoeffSpecMap (D := Coeff) (E := B) ≫ tateFormalJMap N Coeff = tateFormalJMap N B at hB
  change tateCoeffSpecMap (D := Coeff) (E := R) ≫ tateFormalJMap N Coeff = tateFormalJMap N R at hR
  rw [← hB, ← hR, ← Category.assoc]
  congr 1
  unfold tateCoeffSpecMap
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← PowerSeries.map_comp,
    ← IsScalarTower.algebraMap_eq Coeff B R]

private def tateCanonicalCoeffMap : S₁ ⟶ S₀ :=
  pullback.lift (pullback.fst _ _) (p₁ ≫ tateCoeffSpecMap (D := B) (E := R)) (by
    rw [Category.assoc, tateCoeffSpecMap_comp_j N B R, pullback.condition])

private theorem tateCanonicalCoeffMap_isPullback :
    IsPullback (tateCanonicalCoeffMap N B R) p₁ p₀ (tateCoeffSpecMap (D := B) (E := R)) := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback (modularNormalizationToJLine N) (tateFormalJMap N B))
  rw [tateCoeffSpecMap_comp_j N B R]
  simpa only [tateCanonicalCoeffMap, pullback.lift_fst] using
    (IsPullback.of_hasPullback (modularNormalizationToJLine N) (tateFormalJMap N R))

/-- Global functions of the canonical formal chart form a finite algebra over the formal disk. -/
theorem tateCanonicalFormalRing_moduleFinite (S : Type) [CommRing S] [Algebra Coeff S]
    (hN : 4 ≤ N) :
    let := tateCanonicalFormalBaseAlgebra N S
    Module.Finite S⟦X⟧ (TateCanonicalFormalRing N S) := by
  let p := tateCanonicalFormalStructure N S
  let := tateCanonicalFormalBaseAlgebra N S
  have : IsFinite p := tateCanonicalFormalStructure_finite N S hN
  have : IsAffine (tateCanonicalFormalModel N S) := isAffine_of_isAffineHom p
  apply p.moduleFinite_appTop
  rw [Scheme.Hom.algebraMap_sections]
  exact congrArg (fun f : Γ(Spec (.of S⟦X⟧), ⊤) ⟶ TateCanonicalFormalRing N S ↦
    ((Scheme.ΓSpecIso (.of S⟦X⟧)).inv ≫ f).hom) (p.app_eq_appLE (U := ⊤)).symm

/-- The canonical section called (q) is the image of the formal-disk variable. -/
theorem tateCanonicalFormalBaseAlgebra_X (S : Type) [CommRing S] [Algebra Coeff S] :
    let := tateCanonicalFormalBaseAlgebra N S
    algebraMap S⟦X⟧ (TateCanonicalFormalRing N S) PowerSeries.X = tateCanonicalFormalParameter N S := by
  let p := tateCanonicalFormalStructure N S
  let := tateCanonicalFormalBaseAlgebra N S
  change algebraMap S⟦X⟧ (TateCanonicalFormalRing N S) PowerSeries.X = tateCanonicalFormalParameter N S
  rw [Scheme.Hom.algebraMap_sections]
  exact congrArg (fun f : Γ(Spec (.of S⟦X⟧), ⊤) ⟶ TateCanonicalFormalRing N S ↦
    f ((Scheme.ΓSpecIso (.of S⟦X⟧)).inv PowerSeries.X)) (p.app_eq_appLE (U := ⊤)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual canonical formal chart commutes with a change of coefficient rings. This
comparison is linear over the new formal disk and therefore respects its parameter. -/
theorem tateCanonicalFormalRing_equiv_coefficientTensor (hN : 4 ≤ N) :
    Nonempty (C₁ ≃ₐ[R⟦X⟧] R⟦X⟧ ⊗[B⟦X⟧] C₀) := by
  let A := CommRingCat.of B⟦X⟧
  let D := CommRingCat.of R⟦X⟧
  let T := CommRingCat.of C₀
  have hp0 : IsFinite p₀ := tateCanonicalFormalStructure_finite N B hN
  have : IsAffine S₀ := isAffine_of_isAffineHom p₀
  have hp : p₀ = (S₀).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A T)) := by
    have halg : CommRingCat.ofHom (algebraMap A T) = (Scheme.ΓSpecIso A).inv ≫ (p₀).appTop := by
      apply CommRingCat.hom_ext
      rw [CommRingCat.hom_ofHom, Scheme.Hom.algebraMap_sections]
      exact congrArg (fun f : Γ(Spec A, ⊤) ⟶ T ↦ ((Scheme.ΓSpecIso A).inv ≫ f).hom)
        ((p₀).app_eq_appLE (U := ⊤)).symm
    rw [Scheme.isoSpec_hom, halg, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  let v := tateCoeffSpecMap (D := B) (E := R)
  let j := tateCanonicalCoeffMap N B R
  have hj : IsPullback j p₁ p₀ v := tateCanonicalCoeffMap_isPullback N B R
  obtain ⟨k, _, hk⟩ := Scheme.Hom.exists_pullback_isoSpec_tensorProduct p₀ v A D T
    (Iso.refl _) (S₀).isoSpec (Iso.refl _) (by simpa only [Iso.refl_hom, Category.comp_id] using hp)
    (by change v ≫ 𝟙 _ = 𝟙 _ ≫ v; simp)
  let E : S₁ ≅ Spec (.of (D ⊗[A] T)) := hj.isoPullback ≪≫ k
  have hE : E.inv ≫ p₁ = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : D →+* D ⊗[A] T)) := by
    change (k.inv ≫ hj.isoPullback.inv) ≫ p₁ = _
    rw [Category.assoc, hj.isoPullback_inv_snd, hk, Iso.refl_inv, Category.comp_id]
  let e := (Scheme.Γ.mapIso E.symm.op ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv
  refine ⟨{ e with commutes' := fun r ↦ ?_ }⟩
  change (Scheme.ΓSpecIso _).hom (E.inv.appTop ((algebraMap R⟦X⟧ C₁) r)) = _
  have halg : (algebraMap R⟦X⟧ C₁) r = (p₁).appTop ((Scheme.ΓSpecIso D).inv r) := by
    rw [Scheme.Hom.algebraMap_sections]
    exact congrArg (fun f : Γ(Spec D, ⊤) ⟶ C₁ ↦ f ((Scheme.ΓSpecIso D).inv r))
      ((p₁).app_eq_appLE (U := ⊤)).symm
  rw [halg]
  have hT : (p₁).appTop ≫ E.inv.appTop ≫ (Scheme.ΓSpecIso _).hom =
      (Scheme.ΓSpecIso D).hom ≫ CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : D →+* D ⊗[A] T) := by
    rw [← Category.assoc, ← Scheme.Hom.comp_appTop, hE, Scheme.ΓSpecIso_naturality]
  change (((p₁).appTop ≫ E.inv.appTop ≫ (Scheme.ΓSpecIso _).hom)
    ((Scheme.ΓSpecIso D).inv r)) = _
  rw [hT, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
  rfl

#print axioms tateCanonicalFormalRing_moduleFinite
#print axioms tateCanonicalFormalBaseAlgebra_X
#print axioms tateCanonicalFormalRing_equiv_coefficientTensor

end
end NajmanSupersingular.YOneModel
