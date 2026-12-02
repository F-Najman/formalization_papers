import ModularJLineNormalization
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.LocalRing.ResidueField.Polynomial
import Mathlib.RingTheory.Polynomial.ContentIdeal
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.RingTheory.Japanese.QuasiFinite
import TauCeti.RingTheory.Localization.PrincipalIdealRing

/-!
# Finiteness over the canonical arithmetic j-line

A polynomial ring in one variable over a Japanese PID is Nagata. The two such
polynomial charts of the projective j-line control the finiteness of its normalization.
-/

open CategoryTheory AlgebraicGeometry Polynomial
open TauCeti TauCeti.AlgebraicGeometry

namespace TauCeti.Ring

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

omit [IsDomain R] in
private theorem quotient_quasiFinite_of_primitive {P : Ideal R[X]} {g : R[X]}
    (hg : g ∈ P) (hprimitive : g.IsPrimitive) : Algebra.QuasiFinite R (R[X] ⧸ P) := by
  refine ⟨fun q hq ↦ ?_⟩
  let f : R[X] →ₐ[R] R[X] ⧸ P := Ideal.Quotient.mkₐ R P
  let a := algebraMap R q.ResidueField
  let J := (RingHom.ker (f : R[X] →+* R[X] ⧸ P)).map (Polynomial.mapRingHom a)
  let e := Polynomial.fiberEquivQuotient f Ideal.Quotient.mk_surjective q
  let h := g.map a
  have hJ : h ∈ J := Ideal.mem_map_of_mem _ (by simpa only [f, Ideal.Quotient.mkₐ_ker] using hg)
  have hn : h ≠ 0 := by
    intro hz
    have hq' : g.contentIdeal ≤ q := by
      rw [Polynomial.contentIdeal_def, Ideal.span_le]
      intro c hc
      obtain ⟨i, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
      have hi' : a (g.coeff i) = 0 := by
        simpa only [h, Polynomial.coeff_map, Polynomial.coeff_zero] using
          congrArg (fun p : q.ResidueField[X] ↦ p.coeff i) hz
      rwa [← RingHom.mem_ker, q.ker_algebraMap_residueField] at hi'
    rw [(Polynomial.isPrimitive_iff_contentIdeal_eq_top g).mp hprimitive, top_le_iff] at hq'
    exact hq.ne_top hq'
  let m := h * Polynomial.C h.leadingCoeff⁻¹
  have hmonic : m.Monic := Polynomial.monic_mul_leadingCoeff_inv hn
  have hm : Ideal.span {m} ≤ J := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mul_mem_right _ _ hJ
  have := hmonic.finite_quotient
  let k := Ideal.Quotient.factorₐ q.ResidueField hm
  have : Module.Finite q.ResidueField (q.ResidueField[X] ⧸ J) :=
    .of_surjective k.toLinearMap (Ideal.Quotient.factor_surjective hm)
  exact .equiv e.symm.toLinearEquiv

/-- A polynomial ring in one variable over a Japanese principal ideal domain is Nagata. -/
theorem IsNagata.polynomial_of_isPrincipalIdealRing [IsJapanese R] : IsNagata R[X] where
  isJapanese_quotient P hP := by
    classical
    by_cases h₀ : P = ⊥
    · subst P
      exact (RingEquiv.quotientBot R[X]).symm.isJapanese
    let p := P.under R
    by_cases hp : p = ⊥
    · let : NormalizationMonoid R := Classical.choice (inferInstance : Nonempty (NormalizationMonoid R))
      let : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
      obtain ⟨_, g, hg, hg₀⟩ := IsConcreteLE.lt_iff_le_and_exists.mp (bot_lt_iff_ne_bot.mpr h₀)
      have hg' : g.primPart ∈ P := by
        have hcontent : Polynomial.C g.content ∉ P := by
          change g.content ∉ p
          rw [hp, Ideal.mem_bot]
          exact Polynomial.content_eq_zero_iff.not.mpr (by simpa using hg₀)
        have hmul := hg
        rw [g.eq_C_content_mul_primPart] at hmul
        exact (hP.mem_or_mem hmul).resolve_left hcontent
      have := quotient_quasiFinite_of_primitive hg' g.isPrimitive_primPart
      have : FaithfulSMul R (R[X] ⧸ P) := by
        apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
        apply (RingHom.injective_iff_ker_eq_bot _).mpr
        rw [← hp, IsScalarTower.algebraMap_eq R R[X] (R[X] ⧸ P), ← RingHom.comap_ker]
        change Ideal.comap (algebraMap R R[X]) (RingHom.ker (Ideal.Quotient.mk P)) = p
        rw [Ideal.mk_ker]
      exact IsJapanese.of_quasiFinite R (R[X] ⧸ P)
    · have : p.IsMaximal := Ideal.IsPrime.isMaximal_of_ne_bot (inferInstance : p.IsPrime) hp
      let : Field (R ⧸ p) := Ideal.Quotient.field p
      exact IsUniversallyJapanese.isJapanese (R ⧸ p) (R[X] ⧸ P)

#print axioms IsNagata.polynomial_of_isPrincipalIdealRing

end TauCeti.Ring

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable {R : Type u} [CommRing R] [Ring.IsNagata (Polynomial R)]

set_option backward.isDefEq.respectTransparency false in
/-- A reduced scheme affine and locally of finite type over the projective line has finite relative
normalization if the polynomial chart rings are Nagata. -/
theorem isFinite_fromNormalization {X : Scheme.{u}} (f : X ⟶ projectiveLine R)
    [IsAffineHom f] [LocallyOfFiniteType f] [AlgebraicGeometry.IsReduced X] :
    IsFinite f.fromNormalization := by
  let Y := projectiveLine R
  let c (i : Fin 2) := polynomialChartι R i
  let U (i : Fin 2) : Y.affineOpens := ⟨(c i).opensRange, isAffineOpen_opensRange _⟩
  have hU : ⨆ i, (U i : Y.Opens) = ⊤ := by
    apply top_unique
    have h01 : (U 0 : Y.Opens) ⊔ (U 1 : Y.Opens) = ⊤ := by
      apply SetLike.coe_injective
      exact range_polynomialChartι_union_range_polynomialChartι R
    rw [← h01]
    exact sup_le (le_iSup (fun i ↦ (U i : Y.Opens)) 0) (le_iSup (fun i ↦ (U i : Y.Opens)) 1)
  refine (HasAffineProperty.iff_of_iSup_eq_top (P := @IsFinite) U hU).mpr fun i ↦ ?_
  let V : Y.Opens := U i
  have hV : IsAffineOpen V := (U i).property
  let e : Γ(Y, V) ≅ CommRingCat.of (Polynomial R) :=
    (Scheme.Opens.topIso V).symm ≪≫ Scheme.Γ.mapIso (c i).isoOpensRange.op ≪≫ Scheme.ΓSpecIso _
  have : Ring.IsNagata Γ(Y, V) := e.symm.commRingCatIsoToRingEquiv.isNagata
  let : Algebra Γ(Y, V) Γ(X, f ⁻¹ᵁ V) := (f.app V).hom.toAlgebra
  have : Algebra.FiniteType Γ(Y, V) Γ(X, f ⁻¹ᵁ V) := by
    rw [← RingHom.finiteType_algebraMap, RingHom.algebraMap_toAlgebra, Scheme.Hom.app_eq_appLE]
    exact f.finiteType_appLE hV (hV.preimage f) le_rfl
  have hC := Ring.IsNagata.finite_integralClosure (R := Γ(Y, V)) Γ(X, f ⁻¹ᵁ V)
  have hfinite : (f.fromNormalization.app V).hom.Finite := by
    rw [Scheme.Hom.fromNormalization_app _ hV, CommRingCat.hom_comp,
      RingHom.finite_respectsIso.cancel_right_isIso, CommRingCat.hom_ofHom]
    exact RingHom.finite_algebraMap.mpr hC
  change IsAffine (f.fromNormalization ⁻¹ᵁ V) ∧ (f.fromNormalization ∣_ V).appTop.hom.Finite
  refine ⟨hV.preimage f.fromNormalization, ?_⟩
  rw [morphismRestrict_appTop, CommRingCat.hom_comp, RingHom.finite_respectsIso.cancel_right_isIso]
  exact Eq.mpr (congrArg (fun W : Y.Opens ↦ (f.fromNormalization.app W).hom.Finite)
    V.ι_image_top) hfinite

#print axioms isFinite_fromNormalization

end TauCeti.AlgebraicGeometry.projectiveLine

namespace NajmanSupersingular.YOneModel

variable (N : ℕ) [NeZero N]

/-- The canonical prime-to-level modular relative normalization is finite over the projective
j-line. -/
theorem modularNormalizationToJLine_isFinite (hN : 4 ≤ N) :
    IsFinite (modularNormalizationToJLine N) := by
  have : IsDomain (PrimeToLevelRing N) :=
    IsLocalization.Away.isDomain (S := PrimeToLevelRing N) (by exact_mod_cast NeZero.ne N : (N : ℤ) ≠ 0)
  have : IsPrincipalIdealRing (PrimeToLevelRing N) :=
    IsLocalization.isPrincipalIdealRing (Submonoid.powers (N : ℤ)) _
  have : Ring.IsJapanese (PrimeToLevelRing N) :=
    Ring.isJapanese_of_isLocalization (Submonoid.powers (N : ℤ)) _
  have : Ring.IsNagata (Polynomial (PrimeToLevelRing N)) := Ring.IsNagata.polynomial_of_isPrincipalIdealRing
  have := smoothOfRelativeDimension_one_levelInvertBase N hN
  have : Smooth (levelStructure N (levelInvertBase N)) := SmoothOfRelativeDimension.smooth 1 _
  have : IsRegular (levelInvertBase N) := inferInstance
  have : IsRegular (commonYOne N) := IsRegular.of_smooth (levelStructure N (levelInvertBase N))
  have : AlgebraicGeometry.IsReduced (commonYOne N) := isReduced_of_isReduced_stalk (commonYOne N)
  have : LocallyOfFiniteType (primeToLevelModularJMap N ≫
      (projectiveLine (PrimeToLevelRing N) ↘ levelInvertBase N)) := by
    rw [primeToLevelModularJMap_comp]
    infer_instance
  have : LocallyOfFiniteType (primeToLevelModularJMap N) := locallyOfFiniteType_of_comp _
    (projectiveLine (PrimeToLevelRing N) ↘ levelInvertBase N)
  exact projectiveLine.isFinite_fromNormalization _

/-- The canonical arithmetic modular normalization is proper over the prime-to-level base. -/
theorem modularNormalizationStructure_isProper (hN : 4 ≤ N) :
    IsProper (modularNormalizationStructure N) := by
  have := modularNormalizationToJLine_isFinite N hN
  infer_instance

#print axioms modularNormalizationToJLine_isFinite
#print axioms modularNormalizationStructure_isProper

end NajmanSupersingular.YOneModel
