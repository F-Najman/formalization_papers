import Mathlib.RingTheory.AdicCompletion.Noetherian
import IgusaPrimitiveChartSchemeTransition
import IgusaHasseLocalRamification
import IgusaFunctionFieldQuotient

/-! # Integrality and generic degrees of primitive Igusa covers -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open IgusaPrimitiveChart IgusaPrimitiveDivisor IgusaOrdinaryScheme
namespace IgusaIntegralCover
noncomputable section
universe u

/-- A flat scheme over a reduced base is integral if it is integral after
a quasi-compact dominant base change. -/
theorem integral_of_integral_pullback {X Y S T : Scheme.{u}} {π : Y ⟶ X}
    {f : X ⟶ S} {h : Y ⟶ T} {g : T ⟶ S} (H : IsPullback π h f g)
    [IsReduced S] [IsDominant g] [QuasiCompact g] [Flat f] [IsIntegral Y] : IsIntegral X := by
  have := IsSchemeTheoreticallyDominant.of_isDominant g
  have : IsSchemeTheoreticallyDominant π := .of_isPullback H.flip
  have : QuasiCompact π := MorphismProperty.of_isPullback H.flip inferInstance
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨π.irreducibleSpace_of_isDominant, IsSchemeTheoreticallyDominant.isReduced π⟩

/-- The spectrum of any stalk on an integral scheme dominates the scheme. -/
theorem stalk_dominant (S : Scheme.{u}) [IsIntegral S] (x : S) :
    IsDominant (S.fromSpecStalk x) := by
  have hx : genericPoint S ⤳ x := (genericPoint_spec S).specializes trivial
  let i := Spec.map (S.presheaf.stalkSpecializes hx)
  have : IsDominant (i ≫ S.fromSpecStalk x) := by
    change IsDominant (Spec.map _ ≫ _)
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    infer_instance
  exact IsDominant.of_comp i _

/-- A completed local disc dominates an integral curve as soon as its stalk
is separated for the maximal-ideal topology. -/
theorem completedStalk_dominant (S : Scheme.{u}) [IsIntegral S] (x : S)
    [IsNoetherianRing (S.presheaf.stalk x)] :
    let A := S.presheaf.stalk x
    let B := AdicCompletion (IsLocalRing.maximalIdeal A) A
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ S.fromSpecStalk x) := by
  let A := S.presheaf.stalk x
  let I := IsLocalRing.maximalIdeal A
  let B := AdicCompletion I A
  let : IsHausdorff I A := inferInstanceAs (IsHausdorff (IsLocalRing.maximalIdeal (S.presheaf.stalk x)) (S.presheaf.stalk x))
  have : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
    ⟨RingHom.denseRange_comap_of_injective _ (AdicCompletion.of_injective I A)⟩
  have := stalk_dominant S x
  exact inferInstanceAs (IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ S.fromSpecStalk x))

variable {S T : Scheme.{u}} (E : EllipticCurveGeom S) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0)

/-- Integrality of the local Eisenstein chart descends to the actual primitive divisor. -/
theorem integral_of_chart [IsReduced S] {A : Type u} [CommRing A] [CharP A p]
    (g : Spec (.of A) ⟶ S) [IsDominant g] [QuasiCompact g]
    (W : WeierstrassCurve A) [W.IsElliptic]
    (P : FamilyPullback W.toEllipticCurveGeom E g) (n : ℕ)
    (hchart : IgusaHasseLocal.HasRamifiedResidualChart p W
      (Scheme.natCast_eq_zero_of_hom g hS) n) :
    IsIntegral (primitiveIdeal E p hS n).subscheme := by
  obtain ⟨hg, ⟨e⟩⟩ := hchart
  have := hg.domain
  let C := ChartRing (primitive (verschiebungSeries W.formalGroup p) n)
  let u : Spec (.of C) ≅ (primitiveIdeal W.toEllipticCurveGeom p _ n).subscheme := (Over.forget _).mapIso e
  have := IsIntegral.of_isIso u.hom
  obtain ⟨π,H⟩ := P.primitive_isPullback p hS n
  have := (finite_flat E p hS n).2
  exact integral_of_integral_pullback H

@[reassoc] theorem generator_toKernel (n : ℕ) :
    fromGeneratorOpen E p hS n ≫ toKernel E p hS n = (generatorOpen E p hS n).ι := by
  let k := (kernel.ι (iterate E p hS (n+1)).hom).hom.hom.left
  have : IsClosedImmersion k := MorphismProperty.of_isPullback
    (GroupScheme.isPullback_kernel_left (iterate E p hS (n+1)).hom).flip E.isClosedImmersion_zero
  apply (cancel_mono k).mp
  rw [Category.assoc, show toKernel E p hS n ≫ k = _ from toKernel_comp_inclusion E p hS n,
    fromGeneratorOpen_ι]

/-- Removing the smaller kernel is also an open immersion into the residual divisor. -/
instance generatorOpenImmersion (n : ℕ) : IsOpenImmersion (fromGeneratorOpen E p hS n) := by
  have H : IsPullback (𝟙 _) (fromGeneratorOpen E p hS n) (generatorOpen E p hS n).ι
      (toKernel E p hS n) := .of_horiz_isIso_mono ⟨by simp [generator_toKernel]⟩
  exact MorphismProperty.of_isPullback H inferInstance

/-- Every nonempty ordinary generator open in an integral primitive cover is schematically dense. -/
theorem generator_dense (n : ℕ) [IsIntegral (primitiveIdeal E p hS n).subscheme]
    [Nonempty (generators E p hS n)] : IsSchemeTheoreticallyDominant (fromGeneratorOpen E p hS n) :=
  .of_isDominant _

instance dominant (n : ℕ) : IsDominant (structureMap E p hS n) := by
  have := surjective E p hS n
  infer_instance

instance forget_surjective (n : ℕ) : Surjective (primitiveForget E p hS n) := by
  obtain ⟨hf,hflat,h⟩ := primitiveForget_finite_flat_degree E p hS n
  apply (Scheme.Hom.one_le_finrank_iff_surjective _).mp
  intro s
  rw [h s]
  exact (Fact.out : p.Prime).pos

theorem forget_dominant (n : ℕ) : IsDominant (primitiveForget E p hS n) := by
  infer_instance

/-- The rational function-field degree of the actual integral residual cover. -/
theorem fieldDegree [IsIntegral S] (n : ℕ) [IsIntegral (primitiveIdeal E p hS n).subscheme] :
    Module.finrank (IgusaFunctionFieldQuotient.baseField (structureMap E p hS n))
      (primitiveIdeal E p hS n).subscheme.functionField = Nat.totient (p^(n+1)) := by
  obtain ⟨hf,hflat⟩ := finite_flat E p hS n
  rw [← Scheme.Hom.finrank_eq_finrank_fieldRange_functionFieldMap _ (genericPoint S), finrank]

/-- Every step of the integral residual tower has function-field degree p. -/
theorem forget_fieldDegree (n : ℕ) [IsIntegral (primitiveIdeal E p hS n).subscheme]
    [IsIntegral (primitiveIdeal E p hS (n+1)).subscheme] :
    Module.finrank (IgusaFunctionFieldQuotient.baseField (primitiveForget E p hS n))
      (primitiveIdeal E p hS (n+1)).subscheme.functionField = p := by
  obtain ⟨hf,hflat,h⟩ := primitiveForget_finite_flat_degree E p hS n
  exact ((primitiveForget E p hS n).finrank_eq_finrank_fieldRange_functionFieldMap (genericPoint _)).symm.trans (h _)

end
end IgusaIntegralCover
