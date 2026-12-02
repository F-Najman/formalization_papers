import Theorem13bRational
import IgusaPrincipalMassCompactification
import Mathlib.RingTheory.Adjoin.Tower
import TauCeti.RingTheory.Localization.Defs
import TauCeti.RingTheory.Localization.Reduced
import TauCeti.RingTheory.IntegralClosure.ReducedArtinian
import TauCeti.RingTheory.SerreCondition.Normal

/-! # The finite affine presentation of the rational modular quotient -/
open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open IgusaTameAction Theorem12FullLevel IgusaFullLevelUniversal IgusaPrincipalMass IgusaAuxiliaryModuli
open TheoremTwelve.ArithmeticFull IgusaTameCuspInertia
open scoped MatrixGroups

namespace Theorem13
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open scoped Pointwise nonZeroDivisors

private theorem fixed_normal {A H : Type} [CommRing A] [Group H] [Finite H]
    [MulSemiringAction H A] [IsNoetherianRing A] [IsReduced A] [IsIntegrallyClosed A]
    [IsNoetherianRing (FixedPoints.subring A H)] :
    IsNormalScheme (Spec (.of (FixedPoints.subring A H))) := by
  let C := FixedPoints.subring A H
  have : IsNoetherianRing C := ‹_›
  have : IsReduced C := isReduced_of_injective C.subtype Subtype.val_injective
  have : Algebra.IsIntegral C A := Algebra.IsInvariant.isIntegral C A H
  have : SMulCommClass H C A := ⟨fun g c a ↦ by
    change g • ((c : A) * a) = (c : A) * (g • a)
    rw [smul_mul', FixedPoints.mem_subring.mp c.property g]⟩
  have hmin (P : Ideal A) (hp : P ∈ minimalPrimes A) : P.under C ∈ minimalPrimes C := by
    have : P.IsPrime := hp.1.1
    refine ⟨⟨Ideal.IsPrime.comap (algebraMap C A), bot_le⟩, ?_⟩
    intro I hI hIP
    have : I.IsPrime := hI.1
    obtain ⟨Q, _, hQ, hQC⟩ := Ideal.exists_ideal_over_prime_of_isIntegral I (⊥ : Ideal A)
      (fun r hr ↦ by
        have hr' : (r : A) = 0 := Ideal.mem_bot.mp hr
        have hz : r = 0 := Subtype.val_injective hr'
        exact hz ▸ I.zero_mem)
    obtain ⟨Q', hQQ', hQ', hQ'C⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (P.under C) Q (hQC ▸ hIP)
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq C A H Q' P hQ'C
    have hP : g • Q ≤ P := hg ▸ smul_le_smul_left g hQQ'
    have h := hp.2 ⟨hQ.smul g, bot_le⟩ hP
    rw [(le_antisymm h hP : P = g • Q), Ideal.under_smul, hQC]
  have hreg : C⁰ ≤ A⁰.comap C.subtype := by
    intro s hs
    change (s : A) ∈ A⁰
    by_contra hn
    obtain ⟨P, hp, hsP⟩ : ∃ P ∈ minimalPrimes A, (s : A) ∈ P := by
      obtain ⟨y, hyx, hy⟩ : ∃ y : A, y * (s : A) = 0 ∧ y ≠ 0 := by
        simpa [mem_nonZeroDivisors_iff_right] using hn
      have hh : (s : A) ∈ ⋃ P ∈ minimalPrimes A, (P : Set A) := by
        rw [minimalPrimes, Ideal.iUnion_minimalPrimes, Ideal.radical_bot_of_isReduced]
        exact ⟨y, hy, Ideal.mem_bot.mpr (by rw [mul_comm, hyx])⟩
      obtain ⟨P, hp, hs⟩ := Set.mem_iUnion₂.mp hh
      exact ⟨P, hp, hs⟩
    exact (Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes (hmin P hp)))
      (show s ∈ P.under C from hsP) hs
  let F := FractionRing C
  let E := FractionRing A
  have : IsScalarTower C A E := inferInstance
  let i : F →ₐ[C] E :=
    ⟨IsLocalization.map E C.subtype hreg, fun r ↦ by
      change IsLocalization.map E C.subtype hreg (algebraMap C F r) = algebraMap C E r
      rw [IsLocalization.map_eq, IsScalarTower.algebraMap_apply C A E]
      rfl⟩
  have hi : Function.Injective i :=
    IsLocalization.map_injective_of_injective_of_le_nonZeroDivisors F E Subtype.val_injective hreg le_rfl
  have hnF : IsIntegrallyClosedIn C F := by
    refine isIntegrallyClosedIn_iff.mpr ⟨IsFractionRing.injective C F, ?_⟩
    intro x hx
    have hA : IsIntegral A (i x) := (hx.map i).tower_top
    have : IsIntegrallyClosedIn A E := (isIntegrallyClosed_iff_isIntegrallyClosedIn E).mp ‹_›
    obtain ⟨a, ha⟩ := (isIntegrallyClosedIn_iff.mp ‹IsIntegrallyClosedIn A E›).2 hA
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective C⁰ x
    have hac : a * (s.val : A) = (r : A) := by
      apply IsFractionRing.injective A E
      rw [map_mul, ha]
      change IsLocalization.map E C.subtype hreg (IsLocalization.mk' F r s) *
        algebraMap A E (s.val : A) = algebraMap A E (r : A)
      rw [IsLocalization.map_mk']
      exact IsLocalization.mk'_spec E (r : A) ⟨(s.val : A), hreg s.property⟩
    have haf : a ∈ C := FixedPoints.mem_subring.mpr fun g ↦ by
      have hh := congrArg (g • ·) hac
      rw [smul_mul', FixedPoints.mem_subring.mp s.val.property,
        FixedPoints.mem_subring.mp r.property] at hh
      apply sub_eq_zero.mp
      apply (mem_nonZeroDivisors_iff_right.mp (hreg s.property))
      change (g • a - a) * (s.val : A) = 0
      rw [sub_mul, hh, hac, sub_self]
    refine ⟨⟨a, haf⟩, hi ?_⟩
    exact (i.commutes _).trans ha
  have : IsArtinianRing F := IsFractionRing.isArtinianRing_of_isReduced C F
  have : IsReduced F := IsLocalization.isReduced C⁰ F
  exact (isNormalScheme_Spec_iff_forall_localization _).mpr fun p _ ↦
    ⟨IsIntegrallyClosedIn.isDomain_localization_atPrime F p,
      IsIntegrallyClosedIn.isIntegrallyClosed_localization_atPrime F p⟩

variable (N : ℕ) [NeZero N] (G : Subgroup (GL (Fin 2) (ZMod N))) (hl : 4 ≤ N)
private abbrev h3 := (by decide : 3 ≤ 4).trans hl
private theorem hn : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
local notation "X" => fullLevelScheme ℚ N
local notation "σ" => fullAction (hn N) (h3 N hl) G
local notation "q" => coarseProjection (hn N) (h3 N hl) G
private abbrev fullStructure : X ⟶ Spec (.of ℚ) :=
  (fullLevelSchemeOver ℚ N (hn N) (h3 N hl)).hom
local notation "f" => fullStructure N hl
local notation "g" => rationalCoarseStructure N G hl
local instance : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv

private theorem affineQuotientIso :
    ∃ e : affineSchemeQuotient σ ≅ rationalCoarseOpen N G hl,
      affineSchemeQuotientπ σ ≫ e.hom = q := by
  let hσ : InvariantQuotient.HasInvariantAffineCover σ := InvariantQuotient.hasInvariantAffineCover_of_isAffine
  obtain ⟨e, he, _⟩ := affineSchemeQuotient_universal σ q
    (fun m ↦ InvariantQuotient.asIso_hom_projection hσ m)
  let d := InvariantQuotient.desc σ (affineSchemeQuotientπ σ)
    (fun m ↦ affineSchemeQuotientπ_invariant σ m)
  have hd : q ≫ d = affineSchemeQuotientπ σ :=
    InvariantQuotient.projection_desc hσ _ _
  refine ⟨⟨e, d, ?_, ?_⟩, he⟩
  · apply (cancel_epi (affineSchemeQuotientπ σ)).mp
    rw [← Category.assoc, he, hd, Category.comp_id]
  · apply InvariantQuotient.hom_ext hσ
    rw [← Category.assoc, hd, he, Category.comp_id]

/-- The quotient projection is finite, including for disconnected full level. -/
theorem rationalCoarseProjection_finite : IsFinite q := by
  have : SmoothOfRelativeDimension 1 f := fullLevelScheme_smooth ℚ N (hn N) (h3 N hl)
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨e, he⟩ := affineQuotientIso N G hl
  have : IsFinite (affineSchemeQuotientπ σ) :=
    affineSchemeQuotientπ_finite σ f (fun m ↦ schemeIso_over (hn N) (h3 N hl) m.unop.val)
  rw [← he]
  infer_instance

/-- The rational coarse open is affine and of finite type over ℚ. -/
theorem rationalCoarseOpen_affine_finiteType :
    IsAffine (rationalCoarseOpen N G hl) ∧ LocallyOfFiniteType g := by
  obtain ⟨e, he⟩ := affineQuotientIso N G hl
  have : IsAffine (rationalCoarseOpen N G hl) := isAffine_of_isAffineHom e.inv
  refine ⟨‹_›, ?_⟩
  let := Scheme.globalSectionsMulSemiringAction σ
  let A := Γ(X, ⊤)
  let a : ℚ →+* A := ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ (f).appTop).hom
  let : Algebra ℚ A := a.toAlgebra
  have : SmoothOfRelativeDimension 1 f := fullLevelScheme_smooth ℚ N (hn N) (h3 N hl)
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 _
  have : Algebra.FiniteType ℚ A :=
    (f).finiteType_ΓSpecIso_inv_comp_appLE (show IsAffineOpen (⊤ : (X).Opens) from isAffineOpen_top X)
  have ha (m : Gᵐᵒᵖ) (r : ℚ) : m • a r = a r := by
    have H := congrArg Scheme.Hom.appTop (schemeIso_over (hn N) (h3 N hl) m.unop.val⁻¹)
    rw [Scheme.Hom.comp_appTop] at H
    exact congrArg (fun t : Γ(Spec (.of ℚ), ⊤) ⟶ A ↦ t ((Scheme.ΓSpecIso (.of ℚ)).inv r)) H
  have : SMulCommClass Gᵐᵒᵖ ℚ A := ⟨fun m r x ↦ by
    change m • (a r * x) = a r * (m • x)
    rw [smul_mul', ha]⟩
  let C := FixedPoints.subring A Gᵐᵒᵖ
  let c := a.codRestrict C (fun r ↦ FixedPoints.mem_subring.mpr fun m ↦ ha m r)
  have H : e.hom ≫ g = Spec.map (CommRingCat.ofHom c) := by
    apply (cancel_epi (affineSchemeQuotientπ σ)).mp
    rw [← Category.assoc, he]
    change q ≫ coarseStructure (hn N) (h3 N hl) G = _
    rw [coarseProjection_structure]
    change f = (X).toSpecΓ ≫ Spec.map (CommRingCat.ofHom C.subtype) ≫ Spec.map (CommRingCat.ofHom c)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    change f = (X).toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ (f).appTop)
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  rw [← MorphismProperty.cancel_left_of_respectsIso @LocallyOfFiniteType e.hom, H]
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (by
    let B := FixedPoints.subalgebra ℚ A Gᵐᵒᵖ
    have : Algebra.IsIntegral B A := Algebra.IsInvariant.isIntegral B A Gᵐᵒᵖ
    have : Algebra.FiniteType B A := .of_restrictScalars_finiteType ℚ B A
    have : Module.Finite B A := Algebra.IsIntegral.finite
    have h : Algebra.FiniteType ℚ B :=
      ⟨fg_of_fg_of_fg ℚ B A Algebra.FiniteType.out Module.Finite.fg_top Subtype.val_injective⟩
    exact RingHom.finiteType_algebraMap.mpr h)

/-- The rational coarse open is reduced. -/
theorem rationalCoarseOpen_reduced : AlgebraicGeometry.IsReduced (rationalCoarseOpen N G hl) := by
  obtain ⟨e, _⟩ := affineQuotientIso N G hl
  let := Scheme.globalSectionsMulSemiringAction σ
  let A := Γ(X, ⊤)
  have : SmoothOfRelativeDimension 1 f := fullLevelScheme_smooth ℚ N (hn N) (h3 N hl)
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 _
  have : IsRegular X := IsRegular.of_smooth f
  have : AlgebraicGeometry.IsReduced X := isReduced_of_isReduced_stalk _
  have : _root_.IsReduced (FixedPoints.subring A Gᵐᵒᵖ) :=
    isReduced_of_injective (FixedPoints.subring A Gᵐᵒᵖ).subtype Subtype.val_injective
  have : AlgebraicGeometry.IsReduced (affineSchemeQuotient σ) :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of (FixedPoints.subring A Gᵐᵒᵖ))))
  exact isReduced_of_isOpenImmersion e.inv

/-- The noncuspidal coarse quotient is normal over ℚ. -/
theorem rationalCoarseOpen_normal : IsNormalScheme (rationalCoarseOpen N G hl) := by
  obtain ⟨e, _⟩ := affineQuotientIso N G hl
  have := (rationalCoarseOpen_affine_finiteType N G hl).2
  have : IsLocallyNoetherian (rationalCoarseOpen N G hl) :=
    LocallyOfFiniteType.isLocallyNoetherian g
  let := Scheme.globalSectionsMulSemiringAction σ
  let A := Γ(X, ⊤)
  let C := FixedPoints.subring A Gᵐᵒᵖ
  have : IsLocallyNoetherian (Spec (.of C)) := isLocallyNoetherian_of_isOpenImmersion e.hom
  have : IsNoetherianRing C := isLocallyNoetherian_Spec.mp ‹IsLocallyNoetherian (Spec (.of C))›
  have : SmoothOfRelativeDimension 1 f := fullLevelScheme_smooth ℚ N (hn N) (h3 N hl)
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩
  have : IsRegular X := IsRegular.of_smooth f
  have : IsNormalScheme X := inferInstance
  have : AlgebraicGeometry.IsReduced X := isReduced_of_isReduced_stalk _
  have hA := (isNormalScheme_Spec_iff_forall_localization A).mp
    (isNormalScheme_iff_forall_affineOpens.mp ‹IsNormalScheme X› ⟨⊤, isAffineOpen_top X⟩)
  obtain ⟨hR, hS⟩ :=
    forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.mp hA
  have : IsIntegrallyClosed A := isIntegrallyClosed_of_satisfiesSerreR_one_of_satisfiesSerreS_two hR hS
  have : IsNormalScheme (affineSchemeQuotient σ) := fixed_normal (A := A) (H := Gᵐᵒᵖ)
  exact IsNormalScheme.of_isOpenImmersion e.inv

#print axioms rationalCoarseOpen_normal

include hl in
private theorem rationalFull_nonempty : Nonempty X := by
  let L := AlgebraicClosure ℚ
  have hnL : (N : L) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ L)]
    exact (map_ne_zero (algebraMap ℚ L)).mpr (hn N)
  have : NeZero (N : L) := ⟨hnL⟩
  let hB (x : Spec (.of ℚ)) : (N : (Spec (.of ℚ)).residueField x) ≠ 0 :=
    (Spec.natCast_residueField_ne_zero_iff x).mpr (hn N)
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L N
  let c := cuspMarkPoint L N hw.toRootsOfUnity (by rwa [hw.val_toRootsOfUnity_coe]) hnL
  let a := fieldProjection N hB (𝟙 (Spec (.of ℚ))) (hn N) (h3 N hl)
  have : IsIso a := inferInstanceAs (IsIso
    ((fieldIso N hB (𝟙 (Spec (.of ℚ))) (hn N) (h3 N hl)).inv ≫ pullback.fst _ _))
  exact ⟨(inv a) (fieldProjection N hB (Spec.algebraMap ℚ L) hnL (h3 N hl) c)⟩

/-- The noncuspidal coarse quotient is a nonempty curve of dimension one. -/
theorem rationalCoarseOpen_dimension : topologicalKrullDim (rationalCoarseOpen N G hl) = 1 := by
  have : Nonempty X := rationalFull_nonempty N hl
  have : SmoothOfRelativeDimension 1 f := fullLevelScheme_smooth ℚ N (hn N) (h3 N hl)
  have : IsFinite q := rationalCoarseProjection_finite N G hl
  have : Surjective q := InvariantQuotient.instSurjectiveProjection
    (show InvariantQuotient.HasInvariantAffineCover σ from InvariantQuotient.hasInvariantAffineCover_of_isAffine)
  rw [← (q).topologicalKrullDim_eq_of_isClosedMap_of_surjective (q).isClosedMap]
  have : Nonempty (fullLevelSchemeOver ℚ N (hn N) (h3 N hl)).left := ‹Nonempty X›
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension f

theorem rationalCoarseOpen_nonempty : Nonempty (rationalCoarseOpen N G hl) :=
  (rationalFull_nonempty N hl).map q

#print axioms rationalCoarseOpen_dimension
#print axioms rationalCoarseProjection_finite
#print axioms rationalCoarseOpen_affine_finiteType
#print axioms rationalCoarseOpen_reduced
end
end Theorem13
