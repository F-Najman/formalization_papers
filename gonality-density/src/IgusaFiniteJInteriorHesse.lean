import IgusaFiniteJInteriorFour
import IgusaHesseJComponent

/-! # The finite affine j-map in every prime characteristic -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry Polynomial
open IgusaGonality IgusaMarkedTower IgusaFullLevelUniversal IgusaPrincipalMass
open IgusaAuxiliaryOrdinary IgusaAuxiliaryModuli WeierstrassCurve

namespace IgusaFiniteJInterior
noncomputable section

private theorem finite_of_localized_rational_parameter {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] (f : K[X] →ₐ[K] A) (d B : K[X]) (j : A)
    (hunit : IsUnit (f d)) (hsurj : ∀ z : A, ∃ (n : ℕ) (q : K[X]), z * f d ^ n = f q)
    (hB : B ≠ 0) (hdeg : (d ^ 3).degree < B.degree) (hcoprime : IsCoprime B (d ^ 3))
    (hj : j * f (d ^ 3) = f B) :
    (Polynomial.aeval (R := K) j).toRingHom.Finite := by
  let t : A := f X
  have heval (q : K[X]) : aeval (R := K) t q = f q :=
    (aeval_algHom_apply f X q).trans (congrArg f (aeval_X_left_apply q))
  let : Algebra K[X] A := (Polynomial.aeval (R := K) j).toRingHom.toAlgebra
  have : IsScalarTower K K[X] A := IsScalarTower.of_algebraMap_eq fun a ↦
    (aeval_C (x := j) a).symm
  have hjmap : algebraMap K[X] A X = j := aeval_X j
  let liftPoly : K[X] → Polynomial K[X] := Polynomial.map (algebraMap K K[X])
  have hlift (q : K[X]) : aeval (R := K[X]) t (liftPoly q) = f q :=
    (aeval_map_algebraMap (A := K[X]) t q).trans (heval q)
  let c : K := B.leadingCoeff⁻¹
  have hc : c ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hB)
  have hmonic : (B * C c).Monic := monic_mul_leadingCoeff_inv hB
  let rel := liftPoly (B * C c) - C (X * C c) * liftPoly (d ^ 3)
  have ht : IsIntegral K[X] t := by
    refine ⟨rel, (hmonic.map _).sub_of_left ?_, ?_⟩
    · change (C (X * C c) * liftPoly (d ^ 3)).degree < (liftPoly (B * C c)).degree
      rw [hmonic.degree_map, degree_mul_C hc]
      refine lt_of_le_of_lt (degree_mul_le _ _) ?_
      calc
        (C (X * C c)).degree + (liftPoly (d ^ 3)).degree ≤
            0 + (d ^ 3).degree := add_le_add degree_C_le degree_map_le
        _ < B.degree := by simpa only [zero_add] using hdeg
    · change aeval t (liftPoly (B * C c) - C (X * C c) * liftPoly (d ^ 3)) = 0
      have hC : algebraMap K[X] A (C c) = f (C c) := by
        change aeval (R := K) j (C c) = _
        rw [aeval_C, ← heval, aeval_C]
      simp only [map_sub, map_mul, hlift, aeval_C, hC, hjmap]
      rw [← hj]
      ring
  obtain ⟨u, v, huv⟩ := hcoprime
  let invD := liftPoly d ^ 2 * (liftPoly u * C X + liftPoly v)
  have hinv : aeval (R := K[X]) t invD * f d = 1 := by
    have h := congrArg f huv
    simp only [map_add, map_mul, map_one, ← hj, map_pow] at h
    change aeval t (liftPoly d ^ 2 * (liftPoly u * C X + liftPoly v)) * f d = 1
    simp only [map_mul, map_add, map_pow, hlift, aeval_C, hjmap]
    linear_combination h
  have hall : Function.Surjective (aeval (R := K[X]) t) := by
    intro z
    obtain ⟨n, q, hq⟩ := hsurj z
    refine ⟨liftPoly q * invD ^ n, ?_⟩
    apply (hunit.pow n).mul_right_cancel
    rw [hq, map_mul, hlift, map_pow, mul_assoc, ← mul_pow, hinv, one_pow, mul_one]
  let S := Algebra.adjoin K[X] {t}
  have : Module.Finite K[X] S := Algebra.finite_adjoin_simple_of_isIntegral ht
  change Module.Finite K[X] A
  apply Module.Finite.of_surjective (Subalgebra.val S).toLinearMap
  intro z
  obtain ⟨q, rfl⟩ := hall z
  exact ⟨⟨aeval t q, aeval_mem_adjoin_singleton K[X] t⟩, rfl⟩

variable {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

private abbrev R := ULift.{0} WeierstrassCurve.UniversalLevelThree.Ring
private abbrev W : WeierstrassCurve R := WeierstrassCurve.UniversalLevelThree.curveULift
private abbrev A (K : Type) [Field K] := IgusaHesseComponent.ParameterRing K

private theorem hesse_eval_finite (h3 : (3 : K) ≠ 0) (g : R →+* A K)
    (hg : g WeierstrassCurve.UniversalLevelThree.parameterULift = algebraMap K[X] (A K) X) :
    (Polynomial.aeval (R := K) (g W.j)).toRingHom.Finite := by
  classical
  let q : K[X] := X ^ 3 - 1
  let f := IsScalarTower.toAlgHom K K[X] (A K)
  let B := IgusaHesseJ.numerator K
  have hB : B ≠ 0 := by
    intro hz
    have h := IgusaHesseJ.numerator_natDegree K h3
    rw [show IgusaHesseJ.numerator K = B from rfl, hz, natDegree_zero] at h
    omega
  apply finite_of_localized_rational_parameter f q B (g W.j)
  · exact IsLocalization.Away.algebraMap_isUnit _
  · exact IsLocalization.Away.surj _
  · exact hB
  · rw [show q^3 = IgusaHesseJ.denominator K from rfl,
      degree_eq_natDegree (IgusaHesseJ.denominator_monic K).ne_zero,
      degree_eq_natDegree hB, IgusaHesseJ.denominator_natDegree, IgusaHesseJ.numerator_natDegree K h3]
    decide
  · exact IgusaHesseJ.coprime K h3
  · have hn : q ≠ 0 := by
      simpa [q] using X_pow_sub_C_ne_zero (R := K) (n := 3) (by decide) 1
    have hu : IsUnit (algebraMap K[X] (RatFunc K) q) :=
      isUnit_iff_ne_zero.mpr (by simpa only [map_zero] using (RatFunc.algebraMap_injective K).ne_iff.mpr hn)
    let l : A K →+* RatFunc K := IsLocalization.Away.lift q hu
    have hl : l.comp (algebraMap K[X] (A K)) = algebraMap K[X] (RatFunc K) :=
      IsLocalization.Away.lift_comp q hu
    let r : R →+* RatFunc K := l.comp g
    have hr : r WeierstrassCurve.UniversalLevelThree.parameterULift = RatFunc.X := by
      change l (g _) = RatFunc.X
      rw [hg, ← RingHom.comp_apply, hl, RatFunc.algebraMap_X]
    have hW : W.map r = levelThreeNormalForm (RatFunc.X : RatFunc K) := by
      rw [WeierstrassCurve.UniversalLevelThree.map_curveULift, hr]
    let : (levelThreeNormalForm (RatFunc.X : RatFunc K)).IsElliptic := IgusaHesseJ.generic_elliptic K h3
    have heq : r W.j = IgusaHesseJ.rationalJ K := by
      rw [← WeierstrassCurve.map_j]
      have hEq {U V : WeierstrassCurve (RatFunc K)} [U.IsElliptic] [V.IsElliptic] (hUV : U = V) : U.j = V.j := by
        subst V
        rfl
      exact (hEq hW).trans (IgusaHesseJ.normalForm_j_eq_rationalJ K h3)
    have hi : Function.Injective l :=
      (IsLocalization.injective_iff_map_algebraMap_eq (M := Submonoid.powers q) l).mpr fun a b => by
        change algebraMap K[X] (A K) a = algebraMap K[X] (A K) b ↔
          (l.comp (algebraMap K[X] (A K))) a = (l.comp (algebraMap K[X] (A K))) b
        rw [hl, (RatFunc.algebraMap_injective K).eq_iff]
        exact ⟨fun h => (RatFunc.algebraMap_injective K) (by
          rw [← hl, RingHom.comp_apply, RingHom.comp_apply, h]), congrArg _⟩
    apply hi
    simp only [map_mul]
    change r W.j * l (f (q^3)) = l (f B)
    change r W.j * (l.comp (algebraMap K[X] (A K))) (q^3) =
      (l.comp (algebraMap K[X] (A K))) B
    rw [hl, heq, IgusaHesseJ.rationalJ]
    apply div_mul_cancel₀
    simpa only [map_zero] using (RatFunc.algebraMap_injective K).ne_iff.mpr
      (IgusaHesseJ.denominator_monic K).ne_zero

omit [Fact p.Prime] [CharP K p] in
/-- The Hesse parameters give a finite map from the actual level-three modular interior. -/
theorem isFinite_affineJ_three (T : Mark K p 3) : IsFinite (affineJ T) := by
  obtain ⟨a, ha⟩ := IgusaHesseComponent.existsHesseRoot (K := K)
  obtain ⟨e, g, hover, hparam, hg⟩ :=
    IgusaHesseComponent.exists_parameterLine_componentIso T.tame ha T.point
  let ι : Spec (.of (A K)) ⟶ T.base := e.hom
  have hι : ι ≫ (T.base ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K (A K))) := hover
  let : (Spec (.of (A K))).Over (Spec (.of K)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap K (A K)))⟩
  let : ι.IsOver (Spec (.of K)) := ⟨hι⟩
  let C := W.toEllipticCurveGeom
  let μ : T.base ⟶ Spec (.of R) := componentInclusion K 3 T.tame T.fine T.point ≫
    (IgusaHesseComponent.fullLevelIsoHesse T.tame).hom ≫ prod.snd
  have hμ : ι ≫ μ = Spec.map (CommRingCat.ofHom g) := hparam
  let j : Γ(T.base, ⊤) := (markedFamily T).curve.j
  have hj : j = μ.appTop C.j := by
    let i := componentInclusion K 3 T.tame T.fine T.point
    let E := (IgusaHesseComponent.fullLevelIsoHesse T.tame).hom
    change (((C.baseChange (prod.snd : Spec (.of K) ⨯ _ ⟶ _)).baseChange E).baseChange i).j =
      μ.appTop C.j
    simp only [EllipticCurveGeom.j_baseChange, μ, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rfl
  have hval : (Scheme.ΓSpecIso (.of (A K))).hom (ι.appTop j) = g W.j := by
    have H : μ.appTop ≫ ι.appTop ≫ (Scheme.ΓSpecIso (.of (A K))).hom =
        (Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom g := by
      rw [← Category.assoc, ← Scheme.Hom.comp_appTop, hμ, Scheme.ΓSpecIso_naturality]
    have Hval := congrArg (fun m : Γ(Spec (.of R), ⊤) ⟶ CommRingCat.of (A K) => m C.j) H
    change (Scheme.ΓSpecIso (.of (A K))).hom (ι.appTop (μ.appTop C.j)) =
      g ((Scheme.ΓSpecIso (.of R)).hom C.j) at Hval
    rw [show C.j = W.toEllipticCurveGeom.j from rfl, WeierstrassCurve.j_toEllipticCurveGeom,
      Iso.inv_hom_id_apply] at Hval
    rw [hj, show C.j = W.toEllipticCurveGeom.j from rfl, WeierstrassCurve.j_toEllipticCurveGeom]
    exact Hval
  let q : CommRingCat.of K[X] ⟶ CommRingCat.of (A K) :=
    CommRingCat.ofHom (Polynomial.aeval (R := K) (g W.j)).toRingHom
  let k := Spec.map q
  have hk : ι ≫ affineJ T = k := by
    change ι ≫ sectionMap (K := K) T.base j = k
    rw [sectionMap_comp, sectionMap_spec, hval]
  have : IsFinite k := (IsFinite.SpecMap_iff q).mpr (hesse_eval_finite T.tame g hg)
  have hk' : affineJ T = e.inv ≫ k := by
    rw [← hk, ← Category.assoc, show e.inv ≫ ι = 𝟙 _ from e.inv_hom_id, Category.id_comp]
  rw [hk']
  infer_instance

/-- The actual affine j-map is finite at every fine tame level and at every prime. -/
theorem isFinite_affineJ {N : ℕ} [NeZero N] (T : Mark K p N) : IsFinite (affineJ T) := by
  by_cases hp : p = 2
  · subst p
    have h3 : ((3 : ℕ) : K) ≠ 0 :=
      (not_congr (CharP.cast_eq_zero_iff K 2 3)).mpr (by decide)
    let hN : N ∣ N * 3 := dvd_mul_right _ _
    let hD : 3 ∣ N * 3 := dvd_mul_left _ _
    have hn := Nat.le_of_dvd (Nat.mul_pos (NeZero.pos N) (by decide : 0 < 3)) hN
    obtain ⟨S, hS⟩ := IgusaAuxiliaryCommon.exists_reduceMark_eq T hN
      (by simpa only [Nat.cast_mul] using mul_ne_zero T.tame h3) (T.fine.trans hn)
    have hu := (isFinite_affineJ_iff_refinement S hD h3 (by decide)).2 (isFinite_affineJ_three _)
    have hv := (isFinite_affineJ_iff_refinement S hN T.tame T.fine).1 hu
    rwa [hS] at hv
  · exact isFinite_affineJ_of_ne_two T hp

/-- The affine primitive Igusa cover remains finite over the affine j-line at
every positive Igusa exponent. -/
theorem isFinite_positive_affineJ {N : ℕ} [NeZero N] (T : Mark K p N) (n : ℕ) :
    IsFinite (T.projection n ≫ affineJ T) := by
  let : IsFinite (T.projection n) :=
    (componentPrimitive_finite_flat K N T.tame T.fine T.point p n).1
  let : IsFinite (affineJ T) := isFinite_affineJ T
  infer_instance

#print axioms isFinite_affineJ_three
#print axioms isFinite_affineJ
#print axioms isFinite_positive_affineJ

end
end IgusaFiniteJInterior
