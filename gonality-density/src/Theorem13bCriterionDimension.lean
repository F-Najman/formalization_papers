import Theorem13bCriterionSmooth
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-! # The relative dimension of the smooth arithmetic quotient -/
open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open SectionFive.GoodPrime TheoremTwelve.ArithmeticFull IgusaAuxiliaryModuli
open scoped MatrixGroups

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
  (hg : ¬ p ∣ N) (hl : 4 ≤ N) (hd : G.map Matrix.GeneralLinearGroup.det = ⊤)
local notation "R" => DVR p
local notation "κ" => ResidueField (DVR p)
local notation "X" => arithmeticXG N p G hg hl
local notation "f" => arithmeticXGStructure N p G hg hl
local notation "b" => Spec.algebraMap R κ
local notation "η" => Spec.algebraMap R ℚ

include hd in
private theorem generic_dimension : topologicalKrullDim (pullback f η : Scheme) = 1 := by
  let V := family N (goodPrimeLevel N p hg) ((by decide : 3 ≤ 4).trans hl)
  let q := arithmeticCoarseProjection N G p hg hl
  let n := (coarseProjectiveJ N p G hg hl).toNormalization
  let u := arithmeticOpenStructure N p G hg hl
  have hq : q ≫ u = V.structureMap := by
    change q ≫ coarseAffineJ N p G hg hl ≫ _ = _
    rw [← Category.assoc, coarseAffineJ_comp, goodPrimeAffineJ_over]
  have hn : n ≫ f = u := by
    change n ≫ (coarseProjectiveJ N p G hg hl).fromNormalization ≫ _ = _
    rw [Scheme.Hom.toNormalization_fromNormalization_assoc, coarseProjectiveJ, Category.assoc,
      projectiveLine.polynomialChartι_over]
  let a : Over.mk V.structureMap ⟶ Over.mk u := Over.homMk q hq
  let a' : Over.mk u ⟶ Over.mk f := Over.homMk n hn
  let j := ((Over.pullback η).map a).left
  let i := ((Over.pullback η).map a').left
  have : IsFinite q := arithmeticCoarseProjection_finite N G p hg hl
  have : IsAffine V.base := goodPrimeFamily_affine N p hg hl
  let _ : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv
  have : Surjective q := inferInstanceAs (Surjective (affineSchemeQuotientπ _))
  have : IsFinite j := MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left η a).flip
    (inferInstance : IsFinite q)
  have : Surjective j := MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left η a).flip
    (inferInstance : Surjective q)
  have : IsOpenImmersion n := arithmeticXG_openImmersion N p G hg hl
  have : IsOpenImmersion i := MorphismProperty.of_isPullback
    (Over.isPullback_pullback_map_left η a').flip (inferInstance : IsOpenImmersion n)
  have : IsOpenImmersion η := isOpenImmersion_Spec_map_fractionRing R ℚ
  have : IsSchemeTheoreticallyDominant n :=
    inferInstanceAs (IsSchemeTheoreticallyDominant (coarseProjectiveJ N p G hg hl).toNormalization)
  have : IsProper f := arithmeticXG_proper N p G hg hl
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : QuasiCompact a'.left := by
    change QuasiCompact n
    infer_instance
  have : IsSchemeTheoreticallyDominant a'.left := ‹IsSchemeTheoreticallyDominant n›
  have : IsSchemeTheoreticallyDominant i :=
    IsSchemeTheoreticallyDominant.of_isPullback (Over.isPullback_pullback_map_left η a').flip
  let s := pullback.snd f η
  have : LocallyOfFiniteType s := inferInstanceAs (LocallyOfFiniteType (pullback.snd f η))
  have hI : GeometricallyIntegral s := by
    change GeometricallyIntegral (pullback.snd f η)
    rw [← pullbackSymmetry_hom_comp_fst f η,
      MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral]
    exact arithmeticXG_generic_geometricallyIntegral N p G hg hl hd
  have : IsIntegral (pullback f η) := GeometricallyIntegral.isIntegral_of_subsingleton s
  have : IsLocallyNoetherian ((Over.pullback η).obj (Over.mk f)).left :=
    LocallyOfFiniteType.isLocallyNoetherian s
  have : QuasiCompact i := inferInstance
  have : IsDominant i := inferInstance
  have : Nonempty ((Over.pullback η).obj (Over.mk f)).left :=
    inferInstanceAs (Nonempty (pullback f η : Scheme))
  have : Nonempty ((Over.pullback η).obj (Over.mk u)).left := i.denseRange.nonempty
  have hV : Nonempty (pullback V.structureMap η : Scheme) := j.surjective.nonempty
  have hS : SmoothOfRelativeDimension 1 (pullback.snd V.structureMap η) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback V.structureMap η)
      (goodPrimeFamily_smooth N p hg hl)
  rw [← topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType s i.isOpenEmbedding,
    ← j.topologicalKrullDim_eq_of_isClosedMap_of_surjective j.isClosedMap]
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension (pullback.snd V.structureMap η)

include hd in
/-- If the closed fibre is smooth, the arithmetic quotient is smooth of relative dimension one. -/
theorem arithmeticXG_smoothOfRelativeDimension_of_closed_smooth [Smooth (pullback.snd f b)] :
    SmoothOfRelativeDimension 1 f := by
  have : Smooth f := arithmeticXG_smooth_of_closed_smooth N p G hg hl
  let s := pullback.snd f η
  let ι := pullback.fst f η
  have : IsOpenImmersion η := isOpenImmersion_Spec_map_fractionRing R ℚ
  have : IsOpenImmersion ι := inferInstance
  have : GeometricallyIntegral s := by
    change GeometricallyIntegral (pullback.snd f η)
    rw [← pullbackSymmetry_hom_comp_fst f η,
      MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral]
    exact arithmeticXG_generic_geometricallyIntegral N p G hg hl hd
  have : IsIntegral (pullback f η) := GeometricallyIntegral.isIntegral_of_subsingleton s
  have : Smooth s := inferInstanceAs (Smooth (pullback.snd f η))
  have : SmoothOfRelativeDimension 1 s :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq s (generic_dimension N p G hg hl hd)
  have hη : SmoothOfRelativeDimension 0 η := inferInstance
  have hι : ι ≫ f = s ≫ η := pullback.condition
  have hcomp : SmoothOfRelativeDimension 1 (ι ≫ f) := by
    rw [hι]
    exact inferInstanceAs (SmoothOfRelativeDimension (1 + 0) (s ≫ η))
  have hdη : DenseRange η := by
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    change RingHom.ker (algebraMap R ℚ) ≤ nilradical R
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap R ℚ)).mp (IsFractionRing.injective R ℚ)]
    exact bot_le
  have hdι : DenseRange ι := by
    change Dense (Set.range (pullback.fst f η))
    rw [Scheme.Pullback.range_fst]
    exact hdη.preimage (Scheme.Hom.isOpenMap f)
  let _ : Scheme.Over X (Spec (.of R)) := ⟨f⟩
  let _ : (pullback f η : Scheme).Over (Spec (.of R)) := ⟨ι ≫ f⟩
  have : ι.IsOver (Spec (.of R)) := ⟨rfl⟩
  have : Smooth (X ↘ Spec (.of R)) := ‹Smooth f›
  have : SmoothOfRelativeDimension 1 ((pullback f η : Scheme) ↘ Spec (.of R)) := hcomp
  have : Smooth ((pullback f η : Scheme) ↘ Spec (.of R)) := SmoothOfRelativeDimension.smooth 1 _
  let E := FiniteLocallyFreeSheaf.relativeDifferentials R X
  let Z := E.rankLocus 1
  have hZ : Set.range ι ⊆ (Z : Set X) := by
    rintro _ ⟨u, rfl⟩
    apply FiniteLocallyFreeSheaf.mem_rankLocus.mpr
    rw [← FiniteLocallyFreeSheaf.rank_relativeDifferentials_of_isOpenImmersion R ι u]
    exact FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R 1 u
  have hc := Z.isClosed.closure_subset_iff.mpr hZ
  rw [hdι.closure_eq] at hc
  exact smoothOfRelativeDimension_of_forall_rank_relativeDifferentials_eq R
    (fun x ↦ FiniteLocallyFreeSheaf.mem_rankLocus.mp (hc (Set.mem_univ x)))

#print axioms arithmeticXG_smoothOfRelativeDimension_of_closed_smooth
end
end Theorem13
