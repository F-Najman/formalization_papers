import PaperBridge
import Paper63DensitySandwich
import Paper63DensityAgreement
import Theorem11
import Paper63GonalityBounds
import Paper63GonalityExamples
import Theorem13a
import SectionFiveGoodPrimeGeneric
import SectionFiveNonCM
import SectionFourCorollary45
import SectionFiveTheorem14
import SectionFiveDyadicSporadic
import DensityModularTheorem15Unconditional
import DensityTheorem15ModelComparison
import ModularComplexParametrization

/-!
# Proofs of the statements of `PaperStatement`

Each theorem below proves one of the propositions of `PaperStatement` from the corresponding result
of the library. `Challenge.lean` states the same theorems with `sorry`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MatrixGroups

namespace GonalityDelta

/-- Equation (1.1). -/
theorem equation11 : Equation11 := fun f _ _ _ ↦ Paper63.equation11 f

/-- Theorem 1.2 over `ℂ`. -/
theorem theorem12 : Theorem12 := by
  intro Γ N ℓ hΓ hN hℓ hℓN
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have h := Paper63.analytic_gonality_bound (p := ℓ) Γ hΓ hN hℓN
  rw [index_eq_modularIndex]
  exact h

/-- Theorem 1.2: `D_Γ / 60` when `6 ∤ N`. -/
theorem theorem12Sixty : Theorem12Sixty := by
  intro Γ N hΓ hN h6
  have : NeZero N := ⟨hN.ne'⟩
  rw [index_eq_modularIndex]
  exact Paper63.analytic_gonality_div_sixty Γ hΓ h6

/-- Theorem 1.3 a). -/
theorem theorem13a : Theorem13a := by
  intro N ℓ _ hN hℓ hℓN X s _ _ _ i _ hi
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have h4 : 4 ≤ N := by omega
  have := Y1_nonempty N h4
  apply le_minimumDensityDegree_of_open (Y1.toSpec N) s i hi
  intro d hd
  have hc : (pointsOfDegree (SectionFive.curve N h4 ↘ Spec (.of ℚ)) d).Infinite :=
    fun hfin ↦ hd ((finite_iff_curve N h4 (· = d)).mp hfin)
  have H := Theorem13.theorem13a N ℓ hN hℓN d hc
  rw [index_eq_modularIndex, ← div_mul_eq_mul_div]
  exact H

/-- `X₁(N)` exists. -/
theorem existsX1 : ExistsX1 := by
  intro N _ hN
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 1)
  have : Fact p.Prime := ⟨hp⟩
  have hdiv : ¬ p ∣ N := fun h ↦ by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) h
    omega
  obtain ⟨hsm, hpr, hgi⟩ := SectionFive.GoodPrime.generic_good N p hdiv hN
  let a := algebraMap (SectionFive.GoodPrime.DVR p) ℚ
  have hK : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have := SectionFive.GoodPrime.fieldFibreOpen_isOpenImmersion p N hdiv a hN hK
  refine ⟨_, SectionFive.GoodPrime.genericStructure N p hdiv,
    SectionFive.GoodPrime.fieldFibreOpen p N hdiv a hK, hpr, hsm, hgi, inferInstance, ?_⟩
  exact SectionFive.GoodPrime.fieldFibreOpen_comp p N hdiv a hK

/-- Elliptic curves with `j = -9317` have no complex multiplication. -/
theorem nonCM9317 : NonCM9317 := fun W _ hj ↦ SectionFive.nonCM_of_j_eq_neg9317 W hj

/-- Theorem 1.1. -/
theorem theorem11 : Theorem11 := by
  intro p _ X f hpr hsm hgi e he hp Φ hΦ₁ hΦ₂ T τ hτ hAgree
  let g : X ⟶ Spec (.of (SectionFive.GoodPrime.DVR p)) := f
  have : IsProper g := hpr
  have : SmoothOfRelativeDimension 1 g := hsm
  have : GeometricallyIntegral g := hgi
  have : CharP (IsLocalRing.ResidueField (SectionFive.GoodPrime.DVR p)) p :=
    Theorem11.primeResidue_char p
  have : CharP (Fp p) p := Theorem11.primeResidue_char p
  have hΦ : Φ = Theorem11.primeFrobenius p e f := by
    apply pullback.hom_ext
    · rw [hΦ₁]
      exact (SectionFive.primeGeometricFrobeniusIterate_fst _ _ _ e).symm
    · rw [hΦ₂]
      exact (SectionFive.primeGeometricFrobeniusIterate_snd _ _ _ e).symm
  subst hΦ
  exact Paper63.theorem11_densityDegree p e g he T τ hτ hAgree

/-- The hypotheses on the Frobenius in Theorem 1.1 can be met. -/
theorem theorem11Frobenius : Theorem11Frobenius := by
  intro p _ X f e
  have : CharP (IsLocalRing.ResidueField (SectionFive.GoodPrime.DVR p)) p :=
    Theorem11.primeResidue_char p
  have : CharP (Fp p) p := Theorem11.primeResidue_char p
  refine ⟨Scheme.natCast_eq_zero_of_hom (specialFibre.toSpec f)
    (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of (Fp p))), Theorem11.primeFrobenius p e f, ?_, ?_⟩
  · exact SectionFive.primeGeometricFrobeniusIterate_fst _ _ _ e
  · exact SectionFive.primeGeometricFrobeniusIterate_snd _ _ _ e

/-- The forgetful maps exist. -/
theorem existsForget : ExistsForget := by
  intro N M _ _ hMN hM
  obtain ⟨d, rfl⟩ := hMN
  have hd : 0 < d := Nat.pos_of_ne_zero fun h ↦ NeZero.ne (M * d) (by simp [h])
  refine ⟨SectionFiveForgetfulOpen.forgetfulFamily hM hd, ?_⟩
  unfold IsForget
  rw [Nat.mul_div_cancel_left d (by omega)]
  exact SectionFiveForgetfulOpen.forgetfulFamily_marking hM hd

/-- Theorem 1.4. -/
theorem theorem14 : Theorem14 := by
  intro N _ h37 h30 k hk x hx hdeg y hy X s _ _ _ i _ hi
  obtain ⟨m, rfl⟩ := h37
  have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ NeZero.ne (37 * m) (by simp [h])
  have h4 : 4 ≤ 37 := by norm_num
  have h4m : 4 ≤ 37 * m := by omega
  have := Y1_nonempty (37 * m) h4m
  have hk' : k = SectionFiveForgetfulOpen.forgetfulFamily h4 hm := by
    apply (existsUnique_forget (B := Spec (.of ℚ)) h4 hm).unique
    · unfold IsForget at hk
      rwa [Nat.mul_div_cancel_left m (by norm_num)] at hk
    · exact SectionFiveForgetfulOpen.forgetfulFamily_marking h4 hm
  subst hk'
  have hf : SectionFiveForgetfulOpen.forgetful 37 m h4 hm = (Y1Iso (37 * m)).inv ≫
      (SectionFiveForgetfulOpen.forgetfulFamily (B := Spec (.of ℚ)) h4 hm).base ≫
        (Y1Iso 37).hom := rfl
  have hcomp : Y1ToCurve (37 * m) h4m ≫ SectionFive.forgetLevel 37 m h4 hm =
      (SectionFiveForgetfulOpen.forgetfulFamily (B := Spec (.of ℚ)) h4 hm).base ≫
        Y1ToCurve 37 h4 := by
    rw [Y1ToCurve, Category.assoc, SectionFive.inclusion_forgetLevel, hf, Y1ToCurve]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have := LocallyOfFiniteType.jacobsonSpace (SectionFive.curve 37 h4 ↘ Spec (.of ℚ))
  have hc : IsClosed ({Y1ToCurve 37 h4 x} : Set (SectionFive.curve 37 h4)) :=
    (SporadicCompactification.isClosed_singleton_openImmersion_iff _ x).mpr hx
  have hd : (SectionFive.curve 37 h4 ↘ Spec (.of ℚ)).residueDegree (Y1ToCurve 37 h4 x) = 6 := by
    rw [← SporadicCompactification.residueDegree_comp_openImmersion _ (Y1ToCurve 37 h4),
      Y1ToCurve_comp, hdeg]
  have hy' : SectionFive.forgetLevel 37 m h4 hm (Y1ToCurve (37 * m) h4m y) = Y1ToCurve 37 h4 x := by
    rw [← Scheme.Hom.comp_apply, hcomp, Scheme.Hom.comp_apply, hy]
  have H := SectionFive.theorem14 hm h30 (Y1ToCurve 37 h4 x) hc hd (Y1ToCurve (37 * m) h4m y) hy'
  exact (isSporadic_iff_open (Y1.toSpec _) s i hi y).mpr ((isSporadic_iff_curve _ h4m y).mp H)

/-- Van Hoeij's point of degree `6` on `X₁(37)` with `j = -9317`. -/
theorem existsSexticPoint : ExistsSexticPoint := by
  let e := Y1Iso 37
  let S := XOne37Sextic.Sextic
  refine ⟨e.inv XOne37Sextic.modularPoint, ?_, ?_, ?_⟩
  · rw [← Set.image_singleton]
    exact e.inv.homeomorph.isClosedMap _ XOne37Sextic.modularPoint_closed
  · rw [← Y1Iso_hom_comp, SporadicCompactification.residueDegree_comp_openImmersion _ e.hom,
      iso_hom_inv_apply]
    exact XOne37Sextic.modularPoint_residueDegree
  · have : Algebra.IsAlgebraic ℚ S := Algebra.IsAlgebraic.of_finite ℚ S
    let ι : S →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
    refine ⟨Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ XOne37Sextic.rationalPoint ≫ e.inv, ?_, ?_⟩
    · simp only
      exact congrArg (fun z ↦ e.inv (XOne37Sextic.rationalPoint z)) (Subsingleton.elim _ _)
    · rw [Y1_jValue_comp_specMap, Y1_jValue_comp_inv, rationalYOneJValue_eq_geometricYOneJ]
      have h := (SectionFive.sexticPoint_j_nonCM).1
      convert congrArg ι.toRingHom h using 1
      simp [map_ofNat]

/-- Theorem 1.5. -/
theorem theorem15 : Theorem15 := by
  obtain ⟨a, ha, -, hiso, hpts⟩ := NajmanSupersingular.YOneModel.theorem15_sporadic
  let S := GonalityIsogenyClass.SexticClosure
  have hS := NajmanSupersingular.YOneModel.sexticClosure_isAlgClosure_rat
  have : Algebra.IsAlgebraic ℚ S := hS.isAlgebraic
  let σ : S →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  refine ⟨fun n ↦ σ (a n), σ.injective.comp ha, fun n ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨V, hV, hj, ⟨φ⟩⟩ := hiso n
    refine ⟨V.map σ.toRingHom, inferInstance, ?_, ⟨?_⟩⟩
    · rw [WeierstrassCurve.map_j, hj]
      rfl
    · have hc : (XOne37Sextic.rationalCurve1225b2.map (algebraMap ℚ S)).map σ.toRingHom =
          curve1225b2.map (algebraMap ℚ (AlgebraicClosure ℚ)) := by
        rw [WeierstrassCurve.map_map]
        exact congrArg _ (Subsingleton.elim _ _)
      exact hc ▸ φ.map σ.toRingHom
  · obtain ⟨x, f, hsp, -, hx, hj⟩ := hpts n
    let N := 37 * 2 ^ (n + 1)
    refine ⟨Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ f ≫ (Y1Iso N).inv, ?_, ?_⟩
    · rw [Y1_jValue_comp_specMap, Y1_jValue_comp_inv, hj]
      rfl
    · intro X s _ _ _ i _ hi
      have := Y1_nonempty N (RationalYOneCompactification.four_le_level n)
      have hpt : (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ f ≫ (Y1Iso N).inv)
          (IsLocalRing.closedPoint (AlgebraicClosure ℚ)) =
          (Y1Iso N).inv (f (IsLocalRing.closedPoint S)) := by
        exact congrArg (fun z ↦ (Y1Iso N).inv (f z)) (Subsingleton.elim _ _)
      rw [hpt]
      apply (isSporadic_iff_open (Y1.toSpec N) s i hi _).mpr
      -- sporadic on the library's model, then on `Spec ℚ ×_ℤ Y₁(N)`, then on `Y₁(N)`
      let q := NajmanSupersingular.YOneModel.densityModularThreeGenericStructure n
      let o := NajmanSupersingular.YOneModel.densityModularThreeGenericOpen n
      have := NajmanSupersingular.YOneModel.densityModularThreeGenericOpen_isOpenImmersion n
      have := LocallyOfFiniteType.jacobsonSpace q
      have h1 := (SporadicCompactification.isSporadic_openImmersion_iff q o
        (NajmanSupersingular.YOneModel.densityModularThreeGeneric_finite_boundary n)
        (f (IsLocalRing.closedPoint S))).mpr (by
          rw [← hx] at hsp
          change SporadicLifts.IsSporadic q (o (f (IsLocalRing.closedPoint S))) at hsp
          exact hsp)
      rw [NajmanSupersingular.YOneModel.densityModularThreeGenericOpen_comp] at h1
      let r := RationalYOneCompactification.rationalStructureMap N
      have := RationalYOneCompactification.smoothDimension_rationalYOne N
        (RationalYOneCompactification.four_le_level n)
      have := LocallyOfFiniteType.jacobsonSpace r
      have hsurj : Function.Surjective (Y1Iso N).hom := (Y1Iso N).hom.homeomorph.surjective
      have hb : (Set.range (Y1Iso N).hom)ᶜ.Finite := by
        rw [Set.range_eq_univ.mpr hsurj, Set.compl_univ]
        exact Set.finite_empty
      have h2 := (SporadicCompactification.isSporadic_openImmersion_iff r (Y1Iso N).hom hb
        ((Y1Iso N).inv (f (IsLocalRing.closedPoint S)))).mpr
      rw [iso_hom_inv_apply, Y1Iso_hom_comp] at h2
      exact h2 h1

/-- The gonality of `X₁(25n)`. -/
theorem gonality25 : Gonality25 := by
  intro n _ h6
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨hq, hc⟩ := Paper63.gonality_25_mul hn h6
  refine ⟨fun {X} s _ _ _ i _ hi ↦ ?_, ?_⟩
  · have h4 : 4 ≤ 25 * n := by omega
    rw [index_eq_modularIndex, ← hq]
    let _ : X.Over (Spec (.of ℚ)) := ⟨s⟩
    have := curve_isIntegral s
    let _ : (Y1 (25 * n)).Over (Spec (.of ℚ)) := ⟨Y1.toSpec _⟩
    have : GeometricallyIntegral (Y1.toSpec (25 * n)) :=
      NajmanSupersingular.YOneModel.geometricCurve_rat_geometricallyIntegral (25 * n) h4
    have : IsIntegral (Y1 (25 * n)) := GeometricallyIntegral.isIntegral_of_subsingleton (Y1.toSpec _)
    have : i.IsOver (Spec (.of ℚ)) := ⟨hi⟩
    have : (Y1ToCurve (25 * n) h4).IsOver (Spec (.of ℚ)) := ⟨Y1ToCurve_comp _ h4⟩
    exact congrArg (Nat.cast : ℕ → ℚ) (gonality_functionField_eq i (Y1ToCurve (25 * n) h4))
  · rw [index_eq_modularIndex, ← hc]

/-- Corollary 4.5. -/
theorem corollary45 : Corollary45 := fun Ω _ _ _ _ hd hp h ↦ SectionFour.corollary45 Ω hd hp h

end GonalityDelta
