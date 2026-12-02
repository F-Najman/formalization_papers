import SectionFiveTwoLocalModel
import SectionFiveForgetfulOpen
import TatePuncturedAllCharacteristics

/-! # Geometric integrality of the tame Γ₁ moduli scheme at good primes -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj
open TauCeti.AlgebraicGeometry EllipticCurveGeom
open NajmanSupersingular.YOneModel SectionFive.GoodPrime

namespace IgusaTameConnected
noncomputable section

private theorem yOne_nonempty (K : Type) [Field K] [IsAlgClosed K] (N : ℕ) [NeZero N]
    (hN : 4 ≤ N) (hunit : (N : K) ≠ 0) : Nonempty (EllObj.yOne (Spec (.of K)) N).base := by
  classical
  let W := WeierstrassCurve.ofJ (0 : K)
  let E : EllObj (Spec (.of K)) := ⟨Spec (.of K), 𝟙 _, W.toEllipticCurveGeom⟩
  obtain ⟨P, hP⟩ := E.curve.exists_isOfNaiveExactOrder hunit
  obtain ⟨f, _⟩ := (EllObj.existsUnique_hom_yOne (X := E) hN hP).exists
  exact ⟨f.base (IsLocalRing.closedPoint K)⟩

private theorem yOne_integral_of_good_model (K : Type) [Field K] [IsAlgClosed K]
    (p N : ℕ) [Fact p.Prime] [CharP K p] [NeZero N] (hN : 4 ≤ N) (hp : ¬ p ∣ N)
    (hgood : GeometricallyIntegral (modelStructure p N hp)) :
    IsIntegral (EllObj.yOne (Spec (.of K)) N).base := by
  let a : DVR p →+* K := (ZMod.castHom (dvd_refl p) K).comp (reduction p)
  let F := fieldFibre p N hp a
  let f := fieldFibreStructure p N hp a
  have hf : GeometricallyIntegral f :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback
      (fieldBase p a) (modelStructure p N hp)).flip hgood
  have hF : IsIntegral F := GeometricallyIntegral.isIntegral_of_subsingleton f
  have hunit : (N : K) ≠ 0 := fun h ↦ hp ((CharP.cast_eq_zero_iff K p N).mp h)
  let i : (EllObj.yOne (Spec (.of K)) N).base ⟶ F := fieldFibreOpen p N hp a hunit
  have hi : IsOpenImmersion i := fieldFibreOpen_isOpenImmersion p N hp a hN hunit
  have := yOne_nonempty K N hN hunit
  exact isIntegral_of_isOpenImmersion i

private theorem exists_exactOrder_mul_of_coprime {K : Type} [Field K] [IsAlgClosed K]
    (E : EllipticCurveGeom (Spec (.of K))) {N d : ℕ} [NeZero d] (h : d.Coprime N)
    (hd : (d : K) ≠ 0) {P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap}
    (hP : E.IsOfNaiveExactOrder P N) :
    ∃ Q : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap,
      E.IsOfNaiveExactOrder Q (N*d) ∧ Q ^ d = P := by
  have hP' := (isOfNaiveExactOrder_iff_orderOf_eq (E := E)).mp hP
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (x := P) (hP'.symm ▸ h)
  let A := P ^ m
  have hA : A ^ d = P := by simpa only [A, ← pow_mul, Nat.mul_comm m d] using hm
  have hAo₁ : orderOf A ∣ N := hP' ▸ orderOf_pow_dvd (x := P) m
  have hAo₂ : N ∣ orderOf A := hP' ▸ hA ▸ orderOf_pow_dvd (x := A) d
  have hAo : orderOf A = N := Nat.dvd_antisymm hAo₁ hAo₂
  obtain ⟨B, hB⟩ := E.exists_isOfNaiveExactOrder hd
  have hBo := (isOfNaiveExactOrder_iff_orderOf_eq (E := E)).mp hB
  refine ⟨A * B, (isOfNaiveExactOrder_iff_orderOf_eq (E := E)).mpr ?_, ?_⟩
  · rw [(Commute.all A B).orderOf_mul_eq_mul_orderOf_of_coprime (hAo.symm ▸ hBo.symm ▸ h.symm),
      hAo, hBo]
  · rw [mul_pow, hA, ← hBo, pow_orderOf_eq_one, _root_.mul_one]

private theorem existsUnique_yOne_marking {B : Scheme} {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    {E : EllObj B} {P : 𝟙_ (Over E.base) ⟶ Over.mk E.curve.structureMap}
    (hP : E.curve.IsOfNaiveExactOrder P N) :
    ∃! k : E ⟶ EllObj.yOne B N,
      pointsPullback k.isPullback k.zero_total EllObj.yOnePoint = P := by
  refine (existsUnique_congr ?_).mp (EllObj.existsUnique_hom_yOne hN hP)
  intro k
  rw [pointsPullback_comp (EllObj.yOneι B N).isPullback (EllObj.yOneι B N).zero_total
    k.isPullback k.zero_total]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- At good level, the forgetful map multiplying the universal point by a coprime
factor is surjective. A lift is obtained over the algebraic closure of each residue field. -/
theorem yOne_forgetful_surjective (K : Type) [Field K] (N d : ℕ) [NeZero N] [NeZero d]
    [NeZero (N*d)] (hN : 4 ≤ N) (h : d.Coprime N) (hdK : (d : K) ≠ 0) :
    Surjective (SectionFiveForgetfulOpen.forgetfulFamily (B := Spec (.of K))
      hN (Nat.pos_of_ne_zero (NeZero.ne d))).base := by
  let B := Spec (.of K)
  let U := EllObj.yOne B N
  let V := EllObj.yOne B (N*d)
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let f : V ⟶ U := SectionFiveForgetfulOpen.forgetfulFamily hN hd
  constructor
  intro x
  let L := AlgebraicClosure (U.base.residueField x)
  let t : Spec (.of L) ⟶ U.base :=
    Spec.map (CommRingCat.ofHom (algebraMap (U.base.residueField x) L)) ≫ U.base.fromSpecResidueField x
  let E := U.baseChangeFunctor.obj (Over.mk t)
  let g : E ⟶ U := U.baseChangeFunctorHom (Over.mk t)
  let P := pointsPullback g.isPullback g.zero_total (EllObj.yOnePoint (B := B) (N := N))
  have hPd : E.curve.IsOfNaiveExactOrder P N :=
    (EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := N)).pointsPullback g.isPullback g.zero_total
  let a : K →+* L := ((Scheme.ΓSpecIso (.of L)).hom.hom.comp
    (E.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom))
  have hdL : (d : L) ≠ 0 := by
    simpa only [map_natCast] using (_root_.map_ne_zero a).mpr hdK
  obtain ⟨Q, hQ, hQP⟩ := exists_exactOrder_mul_of_coprime E.curve h hdL hPd
  have hNd : 4 ≤ N*d := hN.trans (Nat.le_mul_of_pos_right _ hd)
  obtain ⟨k, hk, _⟩ := existsUnique_yOne_marking (E := E) hNd hQ
  have hkg : k ≫ f = g := by
    apply (existsUnique_yOne_marking (E := E) hN hPd).unique
    · change pointsPullback (k ≫ f).isPullback (k ≫ f).zero_total EllObj.yOnePoint = P
      exact (SectionFiveForgetfulOpen.forgetfulFamily_comp_marking hN hd k).trans
        ((congrArg (· ^ d) hk).trans hQP)
    · rfl
  refine ⟨k.base (IsLocalRing.closedPoint L), ?_⟩
  change (k ≫ f).base (IsLocalRing.closedPoint L) = x
  rw [hkg]
  exact U.base.fromSpecResidueField_apply x _

/-- At every good prime and level at least four, the fine `Γ₁(N)` scheme over an
algebraically closed field is integral. -/
theorem yOne_integral (K : Type) [Field K] [IsAlgClosed K]
    (p N : ℕ) [Fact p.Prime] [CharP K p] [NeZero N] (hN : 4 ≤ N) (hp : ¬ p ∣ N) :
    IsIntegral (EllObj.yOne (Spec (.of K)) N).base := by
  have hunit : (N : K) ≠ 0 := fun h ↦ hp ((CharP.cast_eq_zero_iff K p N).mp h)
  let f := (EllObj.yOne (Spec (.of K)) N).structureMap
  have hfun (s : Spec (.of K)) : (N : (Spec (.of K)).residueField s) ≠ 0 :=
    (Spec.natCast_residueField_ne_zero_iff s).mpr hunit
  have : SmoothOfRelativeDimension 1 f := EllObj.smoothOfRelativeDimension_one_yOne_structureMap _ _ hfun hN
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := isRegularLocalRing_stalk_of_smooth f
  have hDescend (d : ℕ) [NeZero d] (hd : d.Coprime N) (hdK : (d : K) ≠ 0)
      [NeZero (N*d)] (hI : IsIntegral (EllObj.yOne (Spec (.of K)) (N*d)).base) :
      IsIntegral (EllObj.yOne (Spec (.of K)) N).base := by
    let g := (SectionFiveForgetfulOpen.forgetfulFamily (B := Spec (.of K)) hN
      (Nat.pos_of_ne_zero (NeZero.ne d))).base
    have : IrreducibleSpace (EllObj.yOne (Spec (.of K)) (N*d)).base := inferInstance
    have : Surjective g := yOne_forgetful_surjective K N d hN hd hdK
    have : IrreducibleSpace (EllObj.yOne (Spec (.of K)) N).base :=
      g.surjective.irreducibleSpace g.continuous
    exact isIntegral_of_connected_of_isRegularLocalRing_stalk _
  by_cases hp2 : p = 2
  · subst p
    have hgood (M : ℕ) [NeZero M] (hM : 4 ≤ M) (h3 : 3 ∣ M) (h2 : ¬ 2 ∣ M) :=
      (model_good_two_of_signComparison M hM h3 h2 (hasPuncturedSignComparison M)).2.2
    by_cases h3 : 3 ∣ N
    · exact yOne_integral_of_good_model K 2 N hN hp (hgood N hN h3 hp)
    · have hp' : ¬ 2 ∣ N*3 := fun e ↦ (Nat.prime_two.dvd_mul.mp e).elim hp (by decide)
      have hN' : 4 ≤ N*3 := by omega
      exact hDescend 3 (Nat.prime_three.coprime_iff_not_dvd.mpr h3)
        (fun h ↦ (by decide : ¬ 2 ∣ 3) ((CharP.cast_eq_zero_iff K 2 3).mp h))
        (yOne_integral_of_good_model K 2 (N*3) hN' hp' (hgood _ hN' (dvd_mul_left 3 N) hp'))
  · by_cases h2 : 2 ∣ N
    · exact yOne_integral_of_good_model K p N hN hp (model_good p N hp hN h2).2.2
    · have hnot : ¬ p ∣ 2 := fun h ↦ hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left
        (Fact.out : p.Prime).ne_one)
      have hp' : ¬ p ∣ N*2 := fun e ↦ ((Fact.out : p.Prime).dvd_mul.mp e).elim hp hnot
      have hN' : 4 ≤ N*2 := by omega
      exact hDescend 2 (Nat.prime_two.coprime_iff_not_dvd.mpr h2)
        (fun h ↦ hnot ((CharP.cast_eq_zero_iff K p 2).mp h))
        (yOne_integral_of_good_model K p (N*2) hN' hp' (model_good p _ hp' hN' (dvd_mul_left 2 N)).2.2)

#print axioms yOne_forgetful_surjective
#print axioms yOne_integral

end
end IgusaTameConnected
