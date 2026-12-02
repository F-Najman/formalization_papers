import IgusaStalkPlace
import IgusaFullLevelUniversalComponent

/-! # The uncompleted branch at a marked supersingular point -/

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaPrimitiveChart IgusaPrimitiveDivisor IgusaFullLevelUniversal IgusaPrincipalMass
open scoped TensorProduct

namespace IgusaUncompletedBranch
noncomputable section
universe u

variable {A D : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing D] [Algebra A D] [Module.FaithfullyFlat A D]
    (p : ℕ) [Fact p.Prime] [CharP D p]
variable (E : EllipticCurveGeom (Spec (.of A))) (hA : (p : Γ(Spec (.of A), ⊤)) = 0)
variable {W : WeierstrassCurve D} [W.IsElliptic]

/-- Descent gives a single DVR for the entire local primitive cover before completion. -/
theorem dvr (P : FamilyPullback W.toEllipticCurveGeom E (Spec.map (CommRingCat.ofHom (algebraMap A D))))
    (n : ℕ) (H : IgusaHasseLocal.HasRamifiedResidualChart p W
      (Scheme.natCast_eq_zero_of_hom (Spec.map (CommRingCat.ofHom (algebraMap A D))) hA) n) :
    let Z := (primitiveIdeal E p hA n).subscheme
    ∃ (_ : IsDomain Γ(Z,⊤)), IsDiscreteValuationRing Γ(Z,⊤) := by
  let Z := (primitiveIdeal E p hA n).subscheme
  let B := Γ(Z, ⊤)
  let f := structureMap E p hA n
  let _ := affineAlgebra f
  obtain ⟨hf,hflat⟩ := finite_flat E p hA n
  have : Module.Finite A B := affineAlgebra_finite f
  have : Module.Flat A B := affineAlgebra_flat f
  obtain ⟨h,⟨e⟩⟩ := H
  let C := ChartRing (primitive (verschiebungSeries W.formalGroup p) n)
  let i : Spec (.of C) ≅ _ := (Over.forget _).mapIso e
  obtain ⟨η⟩ := P.primitiveTensorEquiv p hA n i
  have := h.domain
  have := h.dvr
  have : IsDomain (B ⊗[A] D) := η.toMulEquiv.isDomain_iff.mpr h.domain
  exact IgusaDiscDescent.dvr_of_test B (_root_.IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing η.symm)

section Global
variable {S : Scheme.{u}} (F : EllipticCurveGeom S) (hS : (p : Γ(S, ⊤)) = 0)
    (g : Spec (.of A) ⟶ S) [IsReduced S] [IsDominant g] [QuasiCompact g] [IsPreimmersion g]
    (Q : FamilyPullback E F g)
    (P : FamilyPullback W.toEllipticCurveGeom E (Spec.map (CommRingCat.ofHom (algebraMap A D))))

include P Q in
/-- The stalk at the unique global point above the supersingular point is exactly
the uncompleted local primitive DVR. -/
theorem branch (n : ℕ) [IsIntegral (primitiveIdeal F p hS n).subscheme]
    (H : IgusaHasseLocal.HasRamifiedResidualChart p W
      (Scheme.natCast_eq_zero_of_hom (Spec.map (CommRingCat.ofHom (algebraMap A D))) hA) n) :
    let X := (primitiveIdeal F p hS n).subscheme
    let B := Γ((primitiveIdeal E p hA n).subscheme,⊤)
    ∃ (_ : IsDomain B) (_ : IsDiscreteValuationRing B) (z : X),
      structureMap F p hS n z = g (closedPoint A) ∧
      (∀ y : X, structureMap F p hS n y = g (closedPoint A) → y = z) ∧
      IsDiscreteValuationRing (X.presheaf.stalk z) ∧ Nonempty (X.presheaf.stalk z ≃+* B) := by
  let Z := (primitiveIdeal E p hA n).subscheme
  let f := structureMap E p hA n
  let B := Γ(Z,⊤)
  let _ := affineAlgebra f
  obtain ⟨hB,hv⟩ := dvr p E hA P n H
  have : IsDomain B := hB
  have : IsDiscreteValuationRing B := hv
  obtain ⟨hf,hflat⟩ := finite_flat E p hA n
  have : IsAffine Z := isAffine_of_isAffineHom f
  have : Module.Finite A B := affineAlgebra_finite f
  have : Module.Flat A B := affineAlgebra_flat f
  have := Algebra.IsIntegral.of_finite A B
  have : IsLocalHom (algebraMap A B) := (algebraMap_isIntegral_iff.mpr inferInstance).isLocalHom
    (FaithfulSMul.algebraMap_injective A B)
  let j := IgusaChartAction.primitiveProjection Q p hS n
  let J := Z.isoSpec.inv ≫ j
  have hsq := IgusaChartAction.primitiveProjection_isPullback Q p hS n
  have hsq' : IsPullback J (Spec.map (CommRingCat.ofHom (algebraMap A B))) (structureMap F p hS n) g :=
    hsq.of_iso Z.isoSpec (.refl _) (.refl _) (.refl _) (by simp [J,j]) (by change f ≫ 𝟙 _ = _; exact (Category.comp_id f).trans (affineAlgebra_spec f).symm)
      (by simp) (by simp)
  have := (finite_flat F p hS n).2
  obtain ⟨z,hz,hu,⟨u⟩⟩ := @IgusaStalkPlace.unique_fibre_and_stalk _ _ A B _ _ _ hB hv (affineAlgebra f) _ _ _ g J hsq' _ _ _ _ _ _
  exact ⟨hB,hv,z,hz,hu,_root_.IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing u.symm,⟨u⟩⟩

end Global
end
end IgusaUncompletedBranch
