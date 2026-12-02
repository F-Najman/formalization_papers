import IgusaFiniteJInterior

/-! # The finite affine j-map in odd characteristic -/

open AlgebraicGeometry CategoryTheory IsLocalRing TauCeti TauCeti.AlgebraicGeometry Polynomial
open IgusaGonality IgusaMarkedTower IgusaFullLevelUniversal IgusaPrincipalMass
open IgusaAuxiliaryOrdinary IgusaAuxiliaryModuli IgusaTameAction IgusaLevelFour
open scoped MatrixGroups

namespace IgusaFiniteJInterior
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- At tame level four the whole marked component is finite over the affine j-line. -/
theorem isFinite_affineJ_four (T : Mark K p 4) : IsFinite (affineJ T) := by
  have h4 : (4 : K) ≠ 0 := by exact_mod_cast T.tame
  let : NeZero (2 : K) :=
    ⟨fun h => h4 (by rw [show (4 : K) = 2 * 2 by norm_num, h, zero_mul])⟩
  obtain ⟨S, g, hS, hg⟩ := exists_conicMark_orbit K T
  let a := schemeIso T.tame T.fine g
  let B := conicOpenClassifyingMap K
  let : IsOpenImmersion B := conicOpenClassifyingMap_isOpenImmersion K
  have hB : Set.range B = connectedComponent S.point :=
    (conicOpenClassifyingMap_range K).trans (connectedComponent_eq hS)
  have hr : Set.range (B ≫ a.hom) = Set.range T.inclusion := by
    change Set.range (a.hom ∘ B) = Set.range (componentOpen K 4 T.tame T.fine T.point).ι
    rw [Set.range_comp, hB, Scheme.Opens.range_ι, componentOpen_coe]
    have hIm : a.hom '' connectedComponent S.point = connectedComponent (a.hom S.point) :=
      a.hom.homeomorph.image_connectedComponent S.point
    rw [hIm]
    exact congrArg connectedComponent hg
  let e := IsOpenImmersion.isoOfRangeEq (B ≫ a.hom) T.inclusion hr
  let f := e.hom
  have he : f ≫ T.inclusion = B ≫ a.hom := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let m : fullLevelScheme K 4 ⟶ Spec (.of K) := (fullLevelSchemeOver K 4 T.tame T.fine).hom
  have hm : a.hom ≫ m = m := schemeIso_over T.tame T.fine g
  have hf : f ≫ (T.base ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K (ConicOpenRing K))) := by
    change f ≫ T.inclusion ≫ m = _
    rw [← Category.assoc, he, Category.assoc, hm]
    exact conicOpenClassifyingMap_over K
  let : (Spec (.of (ConicOpenRing K))).Over (Spec (.of K)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap K (ConicOpenRing K)))⟩
  let : f.IsOver (Spec (.of K)) := ⟨hf⟩
  let U := universalFamily K 4 T.tame T.fine
  let i := U.baseChangeFunctorHom (Over.mk T.inclusion)
  have hj : T.inclusion.appTop (universalJ T.tame) = (markedFamily T).curve.j :=
    EllipticCurveGeom.appTop_j_of_isPullback i.isPullback i.zero_total
  let A := familyMap T.tame T.fine g
  have ha : a.hom.appTop (universalJ T.tame) = universalJ T.tame :=
    EllipticCurveGeom.appTop_j_of_isPullback A.isPullback A.zero_total
  have hh := congrArg (fun z : Spec (.of (ConicOpenRing K)) ⟶ fullLevelScheme K 4 =>
    z.appTop (universalJ T.tame)) he
  change f.appTop (T.inclusion.appTop (universalJ T.tame)) =
    B.appTop (a.hom.appTop (universalJ T.tame)) at hh
  rw [hj, ha] at hh
  let j : Γ(T.base, ⊤) := (markedFamily T).curve.j
  have hh' : f.appTop j = B.appTop (universalJ T.tame) := hh
  have hq : f ≫ affineJ T = Spec.map (CommRingCat.ofHom (conicOpenJMap K).toRingHom) := by
    change f ≫ sectionMap (K := K) T.base j = _
    rw [sectionMap_comp, hh', sectionMap_spec]
    have h := conicOpenClassifyingMap_appTop_j K
    change (Scheme.ΓSpecIso (.of (ConicOpenRing K))).hom (B.appTop (universalJ T.tame)) =
      (scaledLegendre 1 (conicOpenParameter K)).j at h
    rw [h]
    rfl
  have hq' : affineJ T = e.inv ≫ Spec.map (CommRingCat.ofHom (conicOpenJMap K).toRingHom) := by
    rw [← hq, ← Category.assoc, show e.inv ≫ f = 𝟙 _ from e.inv_hom_id, Category.id_comp]
  let := conicOpen_j_spec_finite K
  rw [hq']
  infer_instance

/-- At every fine tame level, the marked modular interior is finite over the
affine j-line in odd characteristic. -/
theorem isFinite_affineJ_of_ne_two {N : ℕ} [NeZero N] (T : Mark K p N) (hp : p ≠ 2) :
    IsFinite (affineJ T) := by
  have h2 : (2 : K) ≠ 0 := (not_congr (CharP.cast_eq_zero_iff K p 2)).mpr
    (fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h))
  have h4 : ((4 : ℕ) : K) ≠ 0 := by
    simpa only [show ((4 : ℕ) : K) = (2 : K)^2 by norm_num] using pow_ne_zero 2 h2
  let hN : N ∣ N * 4 := dvd_mul_right _ _
  let hD : 4 ∣ N * 4 := dvd_mul_left _ _
  have hn := Nat.le_of_dvd (Nat.mul_pos (NeZero.pos N) (by decide : 0 < 4)) hN
  obtain ⟨S, hS⟩ := IgusaAuxiliaryCommon.exists_reduceMark_eq T hN
    (by simpa only [Nat.cast_mul] using mul_ne_zero T.tame h4) (T.fine.trans hn)
  have hu := (isFinite_affineJ_iff_refinement S hD h4 (by decide)).2 (isFinite_affineJ_four _)
  have hv := (isFinite_affineJ_iff_refinement S hN T.tame T.fine).1 hu
  rwa [hS] at hv

#print axioms isFinite_affineJ_four
#print axioms isFinite_affineJ_of_ne_two

end
end IgusaFiniteJInterior
