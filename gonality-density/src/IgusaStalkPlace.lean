import IgusaLocalNormalization
import IgusaUniquePlace
import IgusaChartActionBaseChange

/-! # The uncompleted branch and the stalk of the global primitive cover -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaPrimitiveChart IgusaPrimitiveDivisor
namespace IgusaStalkPlace
noncomputable section
universe u

/-- Cancel a pointed cartesian family from a composite base change. -/
def factorFamily {S T U : Scheme.{u}} {E : EllipticCurveGeom S} {D : EllipticCurveGeom T}
    {C : EllipticCurveGeom U} {g : T ⟶ S} {j : U ⟶ T}
    (P : FamilyPullback C E (j ≫ g)) (Q : FamilyPullback D E g) : FamilyPullback C D j where
  proj := Q.cartesian.lift P.proj (C.structureMap ≫ j) (by rw [P.cartesian.w, Category.assoc])
  cartesian := P.cartesian.of_right' Q.cartesian
  zero := by
    apply Q.cartesian.hom_ext
    · simp [P.zero, Q.zero]
    · simp [D.zero_comp]

variable {X S : Scheme.{u}} {A B : Type u} [CommRing A] [IsLocalRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B] [Module.Finite A B]
  [IsLocalHom (algebraMap A B)] {f : X ⟶ S} {g : Spec (.of A) ⟶ S} {j : Spec (.of B) ⟶ X}
  (H : IsPullback j (Spec.map (CommRingCat.ofHom (algebraMap A B))) f g)

include H in
/-- A DVR model of the entire cover over the base stalk has just one point over its closed point. -/
theorem unique_fibre :
    ∃! z : X, f z = g (closedPoint A) := by
  let z := j (closedPoint B)
  have := Algebra.IsIntegral.of_finite A B
  refine ⟨z, (congrArg (fun m => m (closedPoint B)) H.w).trans
    (congrArg g (IsLocalRing.comap_closedPoint (algebraMap A B))), ?_⟩
  intro y hy
  obtain ⟨w, hw, hw'⟩ := Scheme.exists_preimage_of_isPullback H y (closedPoint A) hy
  have hwmax : (w.asIdeal.under A).IsMaximal := by
    have hc := congrArg PrimeSpectrum.asIdeal hw'
    change w.asIdeal.under A = maximalIdeal A at hc
    exact hc ▸ maximalIdeal.isMaximal A
  have : w.asIdeal.IsPrime := (show PrimeSpectrum B from w).isPrime
  have hwc : w = closedPoint B := PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal
    (Ideal.isMaximal_of_isIntegral_of_isMaximal_under w.asIdeal hwmax))
  exact hw.symm.trans (congrArg j hwc)

omit H [Module.Finite A B] [IsLocalHom (algebraMap A B)] in
/-- A dominant preimmersion from the local DVR identifies its closed stalk with the actual
stalk on the global integral curve. -/
theorem stalkIso [IsIntegral X] (j : Spec (.of B) ⟶ X) [IsDominant j] [IsPreimmersion j] :
    IsIso (Scheme.stalkClosedPointTo j) := by
  have : IsIso (j.stalkMap (closedPoint B)) := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨j.stalkMap_injective_of_isDominant _, j.stalkMap_surjective _⟩
  change IsIso (j.stalkMap _ ≫ (stalkClosedPointIso _).hom)
  infer_instance

include H in
/-- A cartesian DVR model over a dominant local slice identifies the unique point,
its stalk, and its residue branch before completion. -/
theorem unique_fibre_and_stalk [IsIntegral X] [IsReduced S] [IsDominant g] [QuasiCompact g]
    [IsPreimmersion g] [Flat f] :
    ∃ z : X, f z = g (closedPoint A) ∧ (∀ y : X, f y = g (closedPoint A) → y = z) ∧
      Nonempty (X.presheaf.stalk z ≃+* B) := by
  have := IsSchemeTheoreticallyDominant.of_isDominant g
  have : IsSchemeTheoreticallyDominant j := .of_isPullback H.flip
  have : QuasiCompact j := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsPreimmersion j := MorphismProperty.of_isPullback H.flip inferInstance
  have := stalkIso j
  let z := j (closedPoint B)
  have hz : f z = g (closedPoint A) := (congrArg (fun m => m (closedPoint B)) H.w).trans
    (congrArg g (IsLocalRing.comap_closedPoint (algebraMap A B)))
  exact ⟨z, hz, fun y hy => (unique_fibre H).unique hy hz,
    ⟨(asIso (Scheme.stalkClosedPointTo j)).commRingCatIsoToRingEquiv⟩⟩

end
end IgusaStalkPlace
