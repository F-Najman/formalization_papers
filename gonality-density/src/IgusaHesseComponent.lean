import IgusaFullLevelUniversalComponent
import Mathlib.AlgebraicGeometry.Limits

/-! # The connected components at tame level three -/

open AlgebraicGeometry CategoryTheory Limits Polynomial
open TauCeti TauCeti.AlgebraicGeometry IgusaPrincipalMass IgusaFullLevelUniversal
open scoped TensorProduct

namespace IgusaHesseComponent
noncomputable section

open WeierstrassCurve (levelThreeNormalForm levelThreeNormalForm_Δ)
open WeierstrassCurve.UniversalLevelThree (Ring parameter rootOfUnity)
attribute [local instance] Classical.decEq

variable (K : Type) [Field K]

/-- The parameter line with the three roots of unity removed. -/
abbrev ParameterRing := Localization.Away (X ^ 3 - 1 : K[X])

private abbrev A := ParameterRing K
private abbrev R := ULift.{0} Ring
local instance : Algebra ℤ R := Ring.toIntAlgebra R
private abbrev T := K ⊗[ℤ] R
private abbrev includeRoot : R →+* T K := (Algebra.TensorProduct.includeRight (R := ℤ) (A := K) (B := R)).toRingHom
private abbrev coeff : K →+* T K := algebraMap K (T K)
private abbrev μK : A K := algebraMap K[X] (A K) X
private abbrev μT : T K := includeRoot K (.up parameter)
private abbrev zT : T K := includeRoot K (.up rootOfUnity)

private def evalRing (h3 : (3 : K) ≠ 0) {a : K} (ha : a ^ 2 + a + 1 = 0) :
    R →+* A K :=
  (WeierstrassCurve.UniversalLevelThree.lift
    (μ := μK K) (ζ := algebraMap K (A K) a)
    (by
      rw [levelThreeNormalForm_Δ]
      have h27 : (27 : K) ≠ 0 := by
        convert pow_ne_zero 3 h3 using 1
        norm_num
      have hunit : IsUnit (27 : A K) := by
        simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h27).map (algebraMap K (A K))
      refine hunit.mul ?_
      have hμ : IsUnit (μK K ^ 3 - 1) := by
        convert IsLocalization.Away.algebraMap_isUnit (S := A K) (X ^ 3 - 1 : K[X]) using 1
        rw [map_sub, map_pow, map_one]
      exact hμ.pow 3)
    (by simpa only [map_pow, map_add, map_one, map_zero] using
      congrArg (algebraMap K (A K)) ha)).comp ULift.ringEquiv.toRingHom

private def evalBranch (h3 : (3 : K) ≠ 0) {a : K} (ha : a ^ 2 + a + 1 = 0) :
    T K →ₐ[K] A K :=
  Algebra.TensorProduct.lift (Algebra.ofId K (A K)) (⟨evalRing K h3 ha, fun n => by
    change evalRing K h3 ha (n : R) = algebraMap ℤ (A K) n
    rw [map_intCast, eq_intCast (algebraMap ℤ (A K))]⟩ : R →ₐ[ℤ] A K)
    (fun _ _ => Commute.all _ _)

@[simp] private theorem evalBranch_μ (h3 : (3 : K) ≠ 0) {a : K}
    (ha : a ^ 2 + a + 1 = 0) : evalBranch K h3 ha (μT K) = μK K := by
  change evalBranch K h3 ha (1 ⊗ₜ[ℤ] ULift.up parameter) = _
  rw [evalBranch, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  change evalRing K h3 ha (.up parameter) = μK K
  unfold evalRing
  rw [RingHom.comp_apply]
  change WeierstrassCurve.UniversalLevelThree.lift _ _ parameter = _
  exact WeierstrassCurve.UniversalLevelThree.lift_parameter _ _

@[simp] private theorem evalBranch_z (h3 : (3 : K) ≠ 0) {a : K}
    (ha : a ^ 2 + a + 1 = 0) : evalBranch K h3 ha (zT K) = algebraMap K (A K) a := by
  change evalBranch K h3 ha (1 ⊗ₜ[ℤ] ULift.up rootOfUnity) = _
  rw [evalBranch, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  change evalRing K h3 ha (.up rootOfUnity) = algebraMap K (A K) a
  unfold evalRing
  rw [RingHom.comp_apply]
  change WeierstrassCurve.UniversalLevelThree.lift _ _ rootOfUnity = _
  exact WeierstrassCurve.UniversalLevelThree.lift_rootOfUnity _ _

private def parameterToTensor : A K →+* T K :=
  IsLocalization.Away.lift (X ^ 3 - 1 : K[X])
    (g := Polynomial.eval₂RingHom (coeff K) (μT K)) <| by
      have h := (WeierstrassCurve.isElliptic_levelThreeNormalForm_iff (μT K)).mp
        (show (levelThreeNormalForm (μT K)).IsElliptic by
          change (levelThreeNormalForm (includeRoot K
            WeierstrassCurve.UniversalLevelThree.parameterULift)).IsElliptic
          rw [← WeierstrassCurve.UniversalLevelThree.map_curveULift]
          infer_instance)
      simpa using h.2

private theorem parameterToTensor_C (k : K) :
    parameterToTensor K (algebraMap K (A K) k) = coeff K k := by
  change parameterToTensor K (algebraMap K[X] (A K) (C k)) = _
  rw [parameterToTensor, IsLocalization.Away.lift_eq]
  simp

private theorem parameterToTensor_μ : parameterToTensor K (μK K) = μT K := by
  rw [μK, parameterToTensor, IsLocalization.Away.lift_eq]
  simp

private theorem parameterRing_hom_ext {S : Type*} [CommRing S] {f g : A K →+* S}
    (hC : ∀ k : K, f (algebraMap K (A K) k) = g (algebraMap K (A K) k))
    (hμ : f (μK K) = g (μK K)) : f = g := by
  apply IsLocalization.ringHom_ext (.powers (X ^ 3 - 1 : K[X]))
  exact Polynomial.ringHom_ext hC hμ

private theorem evalBranch_comp_parameterToTensor (h3 : (3 : K) ≠ 0) {a : K}
    (ha : a ^ 2 + a + 1 = 0) :
    (evalBranch K h3 ha).toRingHom.comp (parameterToTensor K) = RingHom.id (A K) := by
  apply parameterRing_hom_ext
  · intro k
    rw [RingHom.comp_apply, parameterToTensor_C]
    exact (evalBranch K h3 ha).commutes k
  · rw [RingHom.comp_apply, parameterToTensor_μ]
    exact evalBranch_μ K h3 ha

private theorem tensor_hom_ext {S : Type*} [CommRing S] {f g : T K →+* S}
    (hC : ∀ k : K, f (coeff K k) = g (coeff K k))
    (hμ : f (μT K) = g (μT K)) (hz : f (zT K) = g (zT K)) : f = g := by
  have hR : f.comp (includeRoot K) = g.comp (includeRoot K) := by
    have H : (f.comp (includeRoot K)).comp ULift.ringEquiv.symm.toRingHom =
        (g.comp (includeRoot K)).comp ULift.ringEquiv.symm.toRingHom :=
      WeierstrassCurve.UniversalLevelThree.Ring.ringHom_ext hμ hz
    ext x
    exact DFunLike.congr_fun H x.down
  apply RingHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul k r =>
    have hx : k ⊗ₜ[ℤ] r = coeff K k * includeRoot K r := by
      change k ⊗ₜ[ℤ] r = (k ⊗ₜ[ℤ] (1 : R)) * ((1 : K) ⊗ₜ[ℤ] r)
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [hx, map_mul, map_mul]
    exact congrArg₂ (· * ·) (hC k) (DFunLike.congr_fun hR r)
  | add x y hx hy => simp only [map_add, hx, hy]

private def glueIdempotents {S : Type*} [CommRing S] (e : S) (he : e * e = e)
    (f : A K →+* S) : A K × A K →+* S where
  toFun x := e * f x.1 + (1 - e) * f x.2
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    linear_combination (f x.1 - f x.2) * (f y.2 - f y.1) * he

variable {K}

private theorem otherRoot {a : K} (ha : a ^ 2 + a + 1 = 0) :
    (-a - 1) ^ 2 + (-a - 1) + 1 = 0 := by linear_combination ha

private theorem roots_ne (h3 : (3 : K) ≠ 0) {a : K} (ha : a ^ 2 + a + 1 = 0) :
    a ≠ -a - 1 := by
  intro h
  apply h3
  linear_combination 4 * ha - (2 * a + 1) * h

private abbrev splitIdempotent (a : K) : T K :=
  (zT K - coeff K (-a - 1)) * coeff K ((a - (-a - 1))⁻¹)

private theorem splitIdempotent_eq (h3 : (3 : K) ≠ 0) {a : K}
    (ha : a ^ 2 + a + 1 = 0) :
    splitIdempotent a * splitIdempotent a = splitIdempotent a := by
  let c := coeff K
  let b := -a - 1
  let d := (a - b)⁻¹
  have hab : a - b ≠ 0 := sub_ne_zero.mpr (roots_ne h3 ha)
  have hc : (c a - c b) * c d = 1 := by rw [← map_sub, ← map_mul, mul_inv_cancel₀ hab, map_one]
  have hz : zT K ^ 2 + zT K + 1 = 0 := by
    change includeRoot K WeierstrassCurve.UniversalLevelThree.rootOfUnityULift ^ 2 +
      includeRoot K WeierstrassCurve.UniversalLevelThree.rootOfUnityULift + 1 = 0
    simpa only [map_add, map_pow, map_one, map_zero] using congrArg (includeRoot K)
      WeierstrassCurve.UniversalLevelThree.rootOfUnityULift_sq_add_rootOfUnityULift_add_one
  have hsum : c a + c b = -1 := by
    rw [← map_add]
    have : a + b = -1 := by dsimp [b]; ring
    simp [this]
  have hprod : c a * c b = 1 := by
    rw [← map_mul]
    have : a * b = 1 := by dsimp [b]; linear_combination -ha
    simp [this]
  have hfactor : (zT K - c a) * (zT K - c b) = 0 := by
    linear_combination hz - zT K * hsum + hprod
  change ((zT K - c b) * c d) * ((zT K - c b) * c d) = (zT K - c b) * c d
  linear_combination c d ^ 2 * hfactor + (zT K - c b) * c d * hc

private theorem splitIdempotent_left (h3 : (3 : K) ≠ 0) {a : K}
    (ha : a ^ 2 + a + 1 = 0) : evalBranch K h3 ha (splitIdempotent a) = 1 := by
  rw [map_mul, map_sub, evalBranch_z]
  simp only [coeff, AlgHom.commutes]
  let b := -a - 1
  let d := a - b
  have hd : d ≠ 0 := sub_ne_zero.mpr (roots_ne h3 ha)
  change (algebraMap K (A K) a - algebraMap K (A K) b) *
    algebraMap K (A K) d⁻¹ = 1
  rw [← map_sub (algebraMap K (A K)) a b]
  change algebraMap K (A K) d * algebraMap K (A K) d⁻¹ = 1
  rw [← map_mul, mul_inv_cancel₀ hd, map_one]

private theorem splitIdempotent_right (h3 : (3 : K) ≠ 0) {a : K}
    (ha : a ^ 2 + a + 1 = 0) : evalBranch K h3 (otherRoot ha) (splitIdempotent a) = 0 := by
  simp only [splitIdempotent, map_mul, map_sub, evalBranch_z, coeff, AlgHom.commutes,
    sub_self, zero_mul]

/-- Over a field containing a primitive cube root of unity the two normal-form algebras
are copies of the same punctured polynomial ring. -/
def splitCoefficientRing (h3 : (3 : K) ≠ 0) {a : K} (ha : a ^ 2 + a + 1 = 0) :
    T K ≃+* (A K × A K) := by
  let f := (evalBranch K h3 ha).toRingHom.prod (evalBranch K h3 (otherRoot ha)).toRingHom
  let e := splitIdempotent a
  let g := glueIdempotents K e (splitIdempotent_eq h3 ha) (parameterToTensor K)
  refine RingEquiv.ofRingHom f g ?_ ?_
  · ext x : 1
    have h₁ := DFunLike.congr_fun (evalBranch_comp_parameterToTensor K h3 ha)
    have h₂ := DFunLike.congr_fun (evalBranch_comp_parameterToTensor K h3 (otherRoot ha))
    apply Prod.ext
    · change evalBranch K h3 ha (e * parameterToTensor K x.1 +
        (1 - e) * parameterToTensor K x.2) = x.1
      simp only [map_add, map_mul, map_sub, map_one, e, splitIdempotent_left h3 ha,
        sub_self, zero_mul, one_mul, add_zero]
      exact h₁ x.1
    · change evalBranch K h3 (otherRoot ha) (e * parameterToTensor K x.1 +
        (1 - e) * parameterToTensor K x.2) = x.2
      simp only [map_add, map_mul, map_sub, map_one, e, splitIdempotent_right h3 ha,
        sub_zero, zero_mul, one_mul, zero_add]
      exact h₂ x.2
  · apply tensor_hom_ext K
    · intro k
      change e * parameterToTensor K ((evalBranch K h3 ha) (coeff K k)) +
        (1 - e) * parameterToTensor K ((evalBranch K h3 (otherRoot ha)) (coeff K k)) = _
      simp only [coeff, AlgHom.commutes, parameterToTensor_C, RingHom.id_apply]
      ring
    · change e * parameterToTensor K (evalBranch K h3 ha (μT K)) +
        (1 - e) * parameterToTensor K (evalBranch K h3 (otherRoot ha) (μT K)) = _
      simp only [evalBranch_μ, parameterToTensor_μ, RingHom.id_apply]
      ring
    · change e * parameterToTensor K (evalBranch K h3 ha (zT K)) +
        (1 - e) * parameterToTensor K (evalBranch K h3 (otherRoot ha) (zT K)) = _
      simp only [evalBranch_z, parameterToTensor_C]
      have hc : coeff K (a - (-a - 1)) * coeff K ((a - (-a - 1))⁻¹) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (roots_ne h3 ha)), map_one]
      rw [map_sub] at hc
      change ((zT K - coeff K (-a - 1)) * coeff K ((a - (-a - 1))⁻¹)) * coeff K a +
        (1 - (zT K - coeff K (-a - 1)) * coeff K ((a - (-a - 1))⁻¹)) *
          coeff K (-a - 1) = zT K
      linear_combination (zT K - coeff K (-a - 1)) * hc

/-- The full moduli scheme in the supersingular count is the actual base of the
universal Hesse normal form. -/
def fullLevelIsoHesse (h3 : (3 : K) ≠ 0) :
    fullLevelScheme K 3 ≅ Spec (.of K) ⨯ Spec (.of R) := by
  let e := fineBaseIso K 3 h3 (le_refl 3)
  change _ ≅ (EllObj.universalLevelThree (Spec (.of K))).base
  exact e.symm

private theorem productPullback :
    IsPullback (prod.fst : Spec (.of K) ⨯ Spec (.of R) ⟶ _) prod.snd
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ K)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ R))) := by
  refine IsPullback.mk' (specZIsTerminal.hom_ext _ _) (by intros; apply prod.hom_ext <;> assumption) ?_
  intro S f g _
  exact ⟨prod.lift f g, prod.lift_fst _ _, prod.lift_snd _ _⟩

private def productSpecTensor :
    Spec (.of K) ⨯ Spec (.of R) ≅ Spec (.of (T K)) :=
  (productPullback (K := K)).isoPullback ≪≫ pullbackSpecIso ℤ K R


private theorem productSpecTensor_inv_fst :
    (productSpecTensor (K := K)).inv ≫ prod.fst = Spec.map (CommRingCat.ofHom (coeff K)) := by
  change (pullbackSpecIso ℤ K R).inv ≫ (productPullback (K := K)).isoPullback.inv ≫
    prod.fst = _
  rw [(Iso.inv_comp_eq _).mpr (productPullback (K := K)).isoPullback_hom_fst.symm]
  exact pullbackSpecIso_inv_fst ℤ K R

private theorem productSpecTensor_inv_snd :
    (productSpecTensor (K := K)).inv ≫ prod.snd = Spec.map (CommRingCat.ofHom (includeRoot K)) := by
  change (pullbackSpecIso ℤ K R).inv ≫ (productPullback (K := K)).isoPullback.inv ≫
    prod.snd = _
  rw [(Iso.inv_comp_eq _).mpr (productPullback (K := K)).isoPullback_hom_snd.symm]
  exact pullbackSpecIso_inv_snd ℤ K R

private abbrev fullLevelStructure (h3 : (3 : K) ≠ 0) :
    fullLevelScheme K 3 ⟶ Spec (.of K) := (fullLevelSchemeOver K 3 h3 (le_refl 3)).hom

private theorem fullLevelIsoHesse_inv_over (h3 : (3 : K) ≠ 0) :
    (fullLevelIsoHesse h3).inv ≫ fullLevelStructure h3 = prod.fst := by
  let V := (fineFullLevel K 3 h3 (le_refl 3)).1
  let e := fineBaseIso K 3 h3 (le_refl 3)
  change e.hom ≫ fullLevelStructure h3 = V.structureMap
  have H := universalFamily_structureMap K 3 h3 (le_refl 3)
  change e.inv ≫ V.structureMap = fullLevelStructure h3 at H
  exact ((Iso.inv_comp_eq e).mp H).symm

/-- The parameter line has its usual structure morphism over the base field. -/
abbrev parameterLineOver (K : Type) [Field K] : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (A K))))

/-- The full level-three moduli scheme over a splitting field is the disjoint union of
two copies of the punctured Hesse parameter line. -/
def fullLevelIsoParameterLines (h3 : (3 : K) ≠ 0) {a : K}
    (ha : a ^ 2 + a + 1 = 0) :
    fullLevelScheme K 3 ≅ Spec (.of (A K)) ⨿ Spec (.of (A K)) :=
  fullLevelIsoHesse h3 ≪≫ productSpecTensor ≪≫
    Scheme.Spec.mapIso (splitCoefficientRing h3 ha).symm.toCommRingCatIso.op ≪≫
    (asIso <| coprodSpec (A K) (A K)).symm


set_option backward.isDefEq.respectTransparency false in
private theorem leftLine_over (h3 : (3 : K) ≠ 0) {a : K} (ha : a ^ 2 + a + 1 = 0) :
    (coprod.inl : Spec (.of (A K)) ⟶ _) ≫ (fullLevelIsoParameterLines h3 ha).inv ≫
      fullLevelStructure h3 = (parameterLineOver K).hom := by
  unfold fullLevelIsoParameterLines
  simp only [Iso.trans_inv, Iso.symm_inv, asIso_hom, Category.assoc, fullLevelIsoHesse_inv_over,
    productSpecTensor_inv_fst, coprodSpec_inl_assoc, Functor.mapIso_inv]
  change Spec.map (CommRingCat.ofHom (RingHom.fst _ _)) ≫
    Spec.map (CommRingCat.ofHom (splitCoefficientRing h3 ha).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (coeff K)) = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (evalBranch K h3 ha).commutes

set_option backward.isDefEq.respectTransparency false in
private theorem rightLine_over (h3 : (3 : K) ≠ 0) {a : K} (ha : a ^ 2 + a + 1 = 0) :
    (coprod.inr : Spec (.of (A K)) ⟶ _) ≫ (fullLevelIsoParameterLines h3 ha).inv ≫
      fullLevelStructure h3 = (parameterLineOver K).hom := by
  unfold fullLevelIsoParameterLines
  simp only [Iso.trans_inv, Iso.symm_inv, asIso_hom, Category.assoc, fullLevelIsoHesse_inv_over,
    productSpecTensor_inv_fst, coprodSpec_inr_assoc, Functor.mapIso_inv]
  change Spec.map (CommRingCat.ofHom (RingHom.snd _ _)) ≫
    Spec.map (CommRingCat.ofHom (splitCoefficientRing h3 ha).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (coeff K)) = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (evalBranch K h3 (otherRoot ha)).commutes

/-- Each punctured Hesse parameter line is integral. -/
instance parameterRing_isDomain : IsDomain (ParameterRing K) :=
  IsLocalization.Away.isDomain _ (by
    simpa only [C_1] using X_pow_sub_C_ne_zero (R := K) (n := 3) (by decide) 1)

/-- The cyclotomic polynomial of a primitive third root has a root over an algebraically
closed field. -/
theorem existsHesseRoot [IsAlgClosed K] : ∃ a : K, a ^ 2 + a + 1 = 0 := by
  have hn : (X ^ 2 + X + 1 : K[X]).degree ≠ 0 := by
    have hh : (X ^ 2 + X + (1 : K[X])).natDegree = 2 := by
      compute_degree
      norm_num
    rw [degree_eq_natDegree (by
      intro h
      rw [h, natDegree_zero] at hh
      omega), hh]
    decide
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (X ^ 2 + X + 1 : K[X]) hn
  exact ⟨a, by simpa [Polynomial.IsRoot] using ha⟩

/-- The full level-three moduli scheme over an algebraically closed field is the disjoint union of the two parameter lines. -/
def fullLevelIsoParameterLines_algClosed [IsAlgClosed K] (h3 : (3 : K) ≠ 0) :
    fullLevelScheme K 3 ≅ Spec (.of (A K)) ⨿ Spec (.of (A K)) :=
  fullLevelIsoParameterLines h3 (existsHesseRoot (K := K)).choose_spec


private theorem coprod_inl_clopen (X Y : Scheme) :
    IsClopen (Set.range (coprod.inl : X ⟶ X ⨿ Y)) := by
  have H := isClopen_range_inl (X := X) (Y := Y).preimage (coprodMk X Y).symm.continuous
  convert H using 1
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, ((coprodMk X Y).symm_apply_eq.mpr (coprodMk_inl X Y y).symm).symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (coprodMk_inl X Y y).symm.trans ((coprodMk X Y).toEquiv.eq_symm_apply.mp hy)⟩

private theorem coprod_inr_clopen (X Y : Scheme) :
    IsClopen (Set.range (coprod.inr : Y ⟶ X ⨿ Y)) := by
  have H := isClopen_range_inr (X := X) (Y := Y).preimage (coprodMk X Y).symm.continuous
  convert H using 1
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, ((coprodMk X Y).symm_apply_eq.mpr (coprodMk_inr X Y y).symm).symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (coprodMk_inr X Y y).symm.trans ((coprodMk X Y).toEquiv.eq_symm_apply.mp hy)⟩

/-- Each connected component of the smooth full level-three moduli scheme is isomorphic
to the complement of the three cube roots of unity in the affine line. -/
def componentOverIsoParameterLine [IsAlgClosed K] (h3 : (3 : K) ≠ 0)
    (x : fullLevelScheme K 3) :
    Over.mk (componentInclusion K 3 h3 (le_refl 3) x ≫
      (fullLevelSchemeOver K 3 h3 (le_refl 3)).hom) ≅ parameterLineOver K := by
  let S := Spec (.of (A K))
  let m := fullLevelStructure h3
  let ha := (existsHesseRoot (K := K)).choose_spec
  let e := fullLevelIsoParameterLines h3 ha
  have : IsIntegral S := inferInstanceAs (IsIntegral (Spec (.of (A K))))
  have h (f : S ⟶ S ⨿ S) [IsOpenImmersion f] (hf : IsClopen (Set.range f))
      (hx : e.hom x ∈ Set.range f) (hOver : f ≫ e.inv ≫ m = (parameterLineOver K).hom) :
      Over.mk (componentInclusion K 3 h3 (le_refl 3) x ≫ m) ≅ parameterLineOver K := by
    let j := f ≫ e.inv
    have hj : Set.range j = e.hom ⁻¹' Set.range f := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨w, ?_⟩
        change f w = e.hom (e.inv (f w))
        rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
        rfl
      · rintro ⟨w, hw⟩
        refine ⟨w, ?_⟩
        change e.inv (f w) = z
        rw [hw, ← Scheme.Hom.comp_apply, e.hom_inv_id]
        rfl
    have hmem : x ∈ Set.range j := by rw [hj]; exact hx
    have hclopen : IsClopen (Set.range j) := hj ▸ (hf.preimage e.hom.continuous)
    have hRange : Set.range j = connectedComponent x :=
      (isPreconnected_range j.continuous).subset_connectedComponent hmem |>.antisymm
        (hclopen.connectedComponent_subset hmem)
    let i := componentInclusion K 3 h3 (le_refl 3) x
    have hr : Set.range i = Set.range j := by
      change Set.range (componentOpen K 3 h3 (le_refl 3) x).ι = _
      rw [Scheme.Opens.range_ι, componentOpen_coe, hRange]
    refine Over.isoMk (IsOpenImmersion.isoOfRangeEq i j hr) ?_
    change (IsOpenImmersion.isoOfRangeEq i j hr).hom ≫ (parameterLineOver K).hom = i ≫ m
    have hh : j ≫ m = (parameterLineOver K).hom := (Category.assoc _ _ _).trans hOver
    rw [← hh, IsOpenImmersion.isoOfRangeEq_hom_fac_assoc]
  let y := (coprodMk S S).symm (e.hom x)
  have hy : coprodMk S S y = e.hom x := (coprodMk S S).apply_symm_apply _
  cases ht : y with
  | inl t =>
    rw [ht, coprodMk_inl S S] at hy
    exact h coprod.inl (coprod_inl_clopen S S) ⟨t, hy⟩ (leftLine_over h3 ha)
  | inr t =>
    rw [ht, coprodMk_inr S S] at hy
    exact h coprod.inr (coprod_inr_clopen S S) ⟨t, hy⟩ (rightLine_over h3 ha)


/-- The component isomorphism on underlying schemes. -/
def componentIsoParameterLine [IsAlgClosed K] (h3 : (3 : K) ≠ 0) (x : fullLevelScheme K 3) :
    component K 3 h3 (le_refl 3) x ≅ Spec (.of (ParameterRing K)) :=
  (Over.forget (Spec (.of K))).mapIso (componentOverIsoParameterLine h3 x)


section Conjugation

open WeierstrassCurve
open WeierstrassCurve.UniversalLevelThree (curveULift parameterULift rootOfUnityULift)
open TauCeti.AlgebraicGeometry.UniversalLevelThree (curveGeom)

private def conjugateRoot : Ring →+* Ring :=
  WeierstrassCurve.UniversalLevelThree.lift
    (μ := parameter) (ζ := -rootOfUnity - 1)
    (by
      rw [← WeierstrassCurve.UniversalLevelThree.curve_eq]
      exact WeierstrassCurve.UniversalLevelThree.curve.isUnit_Δ)
    (by
      linear_combination
        WeierstrassCurve.UniversalLevelThree.rootOfUnity_sq_add_rootOfUnity_add_one)

private def conjugateRootULift : R →+* R :=
  (ULift.ringEquiv.symm.toRingHom.comp conjugateRoot).comp ULift.ringEquiv.toRingHom

@[simp] private theorem conjugateRootULift_parameter :
    conjugateRootULift parameterULift = parameterULift := by
  apply ULift.down_injective
  change conjugateRoot parameter = parameter
  exact WeierstrassCurve.UniversalLevelThree.lift_parameter _ _

@[simp] private theorem conjugateRootULift_root :
    conjugateRootULift rootOfUnityULift = -rootOfUnityULift - 1 := by
  apply ULift.down_injective
  change conjugateRoot rootOfUnity = -rootOfUnity - 1
  exact WeierstrassCurve.UniversalLevelThree.lift_rootOfUnity _ _

private theorem curveULift_map_conjugate :
    curveULift.{0}.map conjugateRootULift = curveULift.{0} := by
  rw [WeierstrassCurve.UniversalLevelThree.map_curveULift,
    conjugateRootULift_parameter]
  rfl

private abbrev rootBaseSwap : Spec (.of R) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom conjugateRootULift)

private def rootTotalSwap : curveGeom.{0}.carrier ⟶ curveGeom.{0}.carrier :=
  (toEllipticCurveGeomIso curveULift.{0}).hom ≫
    eqToHom (congrArg projModel curveULift_map_conjugate.symm) ≫
    curveULift.{0}.projModelBaseChange conjugateRootULift ≫
    (toEllipticCurveGeomIso curveULift.{0}).inv

private theorem curveGeom_eqToHom_model_over {U V : WeierstrassCurve R} (h : U = V) :
    eqToHom (congrArg projModel h) ≫ V.projModelOver = U.projModelOver := by
  subst V
  simp

private theorem curveGeom_model_zero_eqToHom {U V : WeierstrassCurve R} (h : U = V) :
    U.projModelZero ≫ eqToHom (congrArg projModel h) = V.projModelZero := by
  subst V
  simp

private theorem isPullback_rootTotalSwap :
    IsPullback rootTotalSwap curveGeom.{0}.structureMap curveGeom.{0}.structureMap rootBaseSwap := by
  let W := curveULift.{0}
  let i := W.toEllipticCurveGeomIso
  have H₀ : IsPullback i.hom curveGeom.{0}.structureMap W.projModelOver (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [toEllipticCurveGeomIso_hom_projModelOver, Category.comp_id]⟩
  have H₁ : IsPullback (eqToHom (congrArg projModel curveULift_map_conjugate.symm))
      W.projModelOver (W.map conjugateRootULift).projModelOver (𝟙 _) :=
    .of_horiz_isIso ⟨by
      rw [Category.comp_id]
      exact curveGeom_eqToHom_model_over curveULift_map_conjugate.symm⟩
  have H₂ := W.isPullback_projModelBaseChange conjugateRootULift
  have H₃ : IsPullback i.inv W.projModelOver curveGeom.{0}.structureMap (𝟙 _) :=
    .of_horiz_isIso ⟨by
      rw [Category.comp_id]
      exact (Iso.inv_comp_eq i).mpr (toEllipticCurveGeomIso_hom_projModelOver W).symm⟩
  have H := ((H₀.paste_horiz H₁).paste_horiz H₂).paste_horiz H₃
  simpa only [Category.id_comp, Category.comp_id, Category.assoc, rootTotalSwap] using H

@[reassoc] private theorem zero_rootTotalSwap :
    curveGeom.{0}.zero ≫ rootTotalSwap = rootBaseSwap ≫ curveGeom.{0}.zero := by
  unfold rootTotalSwap
  rw [← Category.assoc, zero_toEllipticCurveGeomIso_hom,
    ← Category.assoc, curveGeom_model_zero_eqToHom curveULift_map_conjugate.symm,
    ← Category.assoc, projModelZero_projModelBaseChange, Category.assoc,
    ← zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable (K)

private abbrev HesseFamily := EllObj.universalLevelThree (Spec (.of K))

private def conjugateFamily : HesseFamily K ⟶ HesseFamily K :=
  (EllObj.homProdCurveEquiv (HesseFamily K)).symm <|
    ⟨(prod.snd ≫ rootBaseSwap,
        EllObj.prodCurveProj (Spec (.of K)) curveGeom ≫ rootTotalSwap),
      (EllObj.isPullback_prodCurveProj (Spec (.of K)) curveGeom).paste_horiz
        isPullback_rootTotalSwap,
      by rw [EllObj.zero_prodCurveProj_assoc, zero_rootTotalSwap, Category.assoc]⟩

private theorem conjugateFamily_base_fst :
    (conjugateFamily K).base ≫ prod.fst = prod.fst :=
  prod.lift_fst _ _

private theorem conjugateFamily_base_snd :
    (conjugateFamily K).base ≫ prod.snd = prod.snd ≫ rootBaseSwap :=
  prod.lift_snd _ _


variable {K}

private theorem evalBranch_comp_includeRoot (h3 : (3 : K) ≠ 0) {a : K}
    (ha : a ^ 2 + a + 1 = 0) :
    (evalBranch K h3 ha).toRingHom.comp (includeRoot K) = evalRing K h3 ha := by
  apply RingHom.ext
  intro r
  change evalBranch K h3 ha (1 ⊗ₜ[ℤ] r) = _
  rw [evalBranch, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

private theorem evalRing_conjugate (h3 : (3 : K) ≠ 0) {a : K}
    (ha : a ^ 2 + a + 1 = 0) :
    (evalRing K h3 ha).comp conjugateRootULift = evalRing K h3 (otherRoot ha) := by
  let e : Ring ≃+* R := ULift.ringEquiv.symm
  have H : ((evalRing K h3 ha).comp conjugateRootULift).comp e.toRingHom =
      (evalRing K h3 (otherRoot ha)).comp e.toRingHom := by
    apply WeierstrassCurve.UniversalLevelThree.Ring.ringHom_ext
    · change evalRing K h3 ha (conjugateRootULift parameterULift) =
        evalRing K h3 (otherRoot ha) parameterULift
      simp only [conjugateRootULift_parameter, evalRing, RingHom.comp_apply]
      change WeierstrassCurve.UniversalLevelThree.lift _ _ parameter =
        WeierstrassCurve.UniversalLevelThree.lift _ _ parameter
      rw [WeierstrassCurve.UniversalLevelThree.lift_parameter,
        WeierstrassCurve.UniversalLevelThree.lift_parameter]
    · change evalRing K h3 ha (conjugateRootULift rootOfUnityULift) =
        evalRing K h3 (otherRoot ha) rootOfUnityULift
      rw [conjugateRootULift_root, map_sub, map_neg, map_one]
      simp only [evalRing, RingHom.comp_apply]
      change -WeierstrassCurve.UniversalLevelThree.lift _ _ rootOfUnity - 1 =
        WeierstrassCurve.UniversalLevelThree.lift _ _ rootOfUnity
      simp only [WeierstrassCurve.UniversalLevelThree.lift_rootOfUnity, map_sub, map_neg, map_one]
  ext r : 1
  obtain ⟨r, rfl⟩ := e.surjective r
  exact DFunLike.congr_fun H r

/-- The Hesse summand selected by the chosen cube root. -/
abbrev leftLine (h3 : (3 : K) ≠ 0) {a : K} (ha : a ^ 2 + a + 1 = 0) :
    Spec (.of (A K)) ⟶ fullLevelScheme K 3 :=
  coprod.inl ≫ (fullLevelIsoParameterLines h3 ha).inv

/-- The Hesse summand selected by the other cube root. -/
abbrev rightLine (h3 : (3 : K) ≠ 0) {a : K} (ha : a ^ 2 + a + 1 = 0) :
    Spec (.of (A K)) ⟶ fullLevelScheme K 3 :=
  coprod.inr ≫ (fullLevelIsoParameterLines h3 ha).inv

set_option backward.isDefEq.respectTransparency false in
@[reassoc] private theorem leftLine_hesse_snd (h3 : (3 : K) ≠ 0) {a : K}
    (ha : a ^ 2 + a + 1 = 0) :
    leftLine h3 ha ≫ (fullLevelIsoHesse h3).hom ≫ prod.snd =
      Spec.map (CommRingCat.ofHom (evalRing K h3 ha)) := by
  unfold leftLine fullLevelIsoParameterLines
  simp only [Iso.trans_inv, Iso.symm_inv, asIso_hom, Category.assoc, Iso.inv_hom_id_assoc,
    productSpecTensor_inv_snd, coprodSpec_inl_assoc, Functor.mapIso_inv]
  change Spec.map (CommRingCat.ofHom (RingHom.fst _ _)) ≫
    Spec.map (CommRingCat.ofHom (splitCoefficientRing h3 ha).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (includeRoot K)) = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (evalBranch_comp_includeRoot h3 ha)

set_option backward.isDefEq.respectTransparency false in
@[reassoc] private theorem rightLine_hesse_snd (h3 : (3 : K) ≠ 0) {a : K}
    (ha : a ^ 2 + a + 1 = 0) :
    rightLine h3 ha ≫ (fullLevelIsoHesse h3).hom ≫ prod.snd =
      Spec.map (CommRingCat.ofHom (evalRing K h3 (otherRoot ha))) := by
  unfold rightLine fullLevelIsoParameterLines
  simp only [Iso.trans_inv, Iso.symm_inv, asIso_hom, Category.assoc, Iso.inv_hom_id_assoc,
    productSpecTensor_inv_snd, coprodSpec_inr_assoc, Functor.mapIso_inv]
  change Spec.map (CommRingCat.ofHom (RingHom.snd _ _)) ≫
    Spec.map (CommRingCat.ofHom (splitCoefficientRing h3 ha).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (includeRoot K)) = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (evalBranch_comp_includeRoot h3 (otherRoot ha))

/-- Each component parameterization pulls the universal Hesse parameter back to
the coordinate of the punctured parameter line. -/
theorem exists_parameterLine_componentIso (h3 : (3 : K) ≠ 0) {a : K}
    (ha : a ^ 2 + a + 1 = 0) (x : fullLevelScheme K 3) :
    ∃ (e : Spec (.of (ParameterRing K)) ≅ component K 3 h3 (le_refl 3) x)
      (g : ULift.{0} Ring →+* ParameterRing K),
      e.hom ≫ componentInclusion K 3 h3 (le_refl 3) x ≫ fullLevelStructure h3 =
        (parameterLineOver K).hom ∧
      e.hom ≫ componentInclusion K 3 h3 (le_refl 3) x ≫ (fullLevelIsoHesse h3).hom ≫ prod.snd =
        Spec.map (CommRingCat.ofHom g) ∧
      g parameterULift = algebraMap K[X] (ParameterRing K) X := by
  let S := Spec (.of (ParameterRing K))
  let E := fullLevelIsoParameterLines h3 ha
  let i := componentInclusion K 3 h3 (le_refl 3) x
  have H (f : S ⟶ S ⨿ S) [IsOpenImmersion f] (hf : IsClopen (Set.range f))
      (hx : E.hom x ∈ Set.range f) (g : ULift.{0} Ring →+* ParameterRing K)
      (hℓ : f ≫ E.inv ≫ fullLevelStructure h3 = (parameterLineOver K).hom)
      (hμ : (f ≫ E.inv) ≫ (fullLevelIsoHesse h3).hom ≫ prod.snd =
        Spec.map (CommRingCat.ofHom g))
      (hg : g parameterULift = algebraMap K[X] (ParameterRing K) X) :
      ∃ (e : S ≅ component K 3 h3 (le_refl 3) x) (g : ULift.{0} Ring →+* ParameterRing K),
        e.hom ≫ i ≫ fullLevelStructure h3 = (parameterLineOver K).hom ∧
        e.hom ≫ i ≫ (fullLevelIsoHesse h3).hom ≫ prod.snd =
          Spec.map (CommRingCat.ofHom g) ∧
        g parameterULift = algebraMap K[X] (ParameterRing K) X := by
    let j := f ≫ E.inv
    have hr : Set.range j = E.hom ⁻¹' Set.range f := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨w, ?_⟩
        change f w = E.hom (E.inv (f w))
        rw [← Scheme.Hom.comp_apply, E.inv_hom_id]
        rfl
      · rintro ⟨w, hw⟩
        refine ⟨w, ?_⟩
        change E.inv (f w) = z
        rw [hw, ← Scheme.Hom.comp_apply, E.hom_inv_id]
        rfl
    have hmem : x ∈ Set.range j := by rw [hr]; exact hx
    have hc : IsClopen (Set.range j) := hr ▸ hf.preimage E.hom.continuous
    have hRange : Set.range j = connectedComponent x :=
      (isPreconnected_range j.continuous).subset_connectedComponent hmem |>.antisymm
        (hc.connectedComponent_subset hmem)
    have hi : Set.range j = Set.range i := by
      change _ = Set.range (componentOpen K 3 h3 (le_refl 3) x).ι
      rw [Scheme.Opens.range_ι, componentOpen_coe, hRange]
    let e := IsOpenImmersion.isoOfRangeEq j i hi
    have hj : e.hom ≫ i = j := IsOpenImmersion.isoOfRangeEq_hom_fac j i hi
    refine ⟨e, g, ?_, ?_, hg⟩
    · rw [← Category.assoc, hj]
      exact hℓ
    · rw [← Category.assoc, hj]
      exact hμ
  let y := (coprodMk S S).symm (E.hom x)
  have hy : coprodMk S S y = E.hom x := (coprodMk S S).apply_symm_apply _
  have hg (b : K) (hb : b ^ 2 + b + 1 = 0) :
      evalRing K h3 hb parameterULift = algebraMap K[X] (ParameterRing K) X := by
    unfold evalRing
    rw [RingHom.comp_apply]
    apply WeierstrassCurve.UniversalLevelThree.lift_parameter
  cases ht : y with
  | inl t =>
    rw [ht, coprodMk_inl S S] at hy
    exact H coprod.inl (coprod_inl_clopen S S) ⟨t, hy⟩ (evalRing K h3 ha)
      (leftLine_over h3 ha) (leftLine_hesse_snd h3 ha) (hg a ha)
  | inr t =>
    rw [ht, coprodMk_inr S S] at hy
    exact H coprod.inr (coprod_inr_clopen S S) ⟨t, hy⟩ (evalRing K h3 (otherRoot ha))
      (rightLine_over h3 ha) (rightLine_hesse_snd h3 ha) (hg _ (otherRoot ha))

/-- Root conjugation on the full level-three moduli scheme fixes the Hesse
parameter and conjugates the primitive root in the normal form. -/
def conjugateFullLevel (h3 : (3 : K) ≠ 0) :
    fullLevelScheme K 3 ⟶ fullLevelScheme K 3 :=
  (fullLevelIsoHesse h3).hom ≫ (conjugateFamily K).base ≫ (fullLevelIsoHesse h3).inv

private theorem fullLevelIsoHesse_hom_fst (h3 : (3 : K) ≠ 0) :
    (fullLevelIsoHesse h3).hom ≫ prod.fst = fullLevelStructure h3 :=
  (Iso.inv_comp_eq _).mp (fullLevelIsoHesse_inv_over h3) |>.symm

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem leftLine_conjugateFullLevel (h3 : (3 : K) ≠ 0) {a : K}
    (ha : a ^ 2 + a + 1 = 0) :
    leftLine h3 ha ≫ conjugateFullLevel h3 = rightLine h3 ha := by
  apply (cancel_mono (fullLevelIsoHesse h3).hom).mp
  apply prod.hom_ext
  · simp only [conjugateFullLevel, Category.assoc, Iso.inv_hom_id_assoc, conjugateFamily_base_fst]
    rw [fullLevelIsoHesse_hom_fst]
    exact (leftLine_over h3 ha).trans (rightLine_over h3 ha).symm
  · simp only [conjugateFullLevel, Category.assoc, Iso.inv_hom_id_assoc, conjugateFamily_base_snd,
      leftLine_hesse_snd_assoc]
    have hr := rightLine_hesse_snd h3 ha
    simp only [rightLine, Category.assoc] at hr
    rw [hr]
    rw [← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom ((evalRing K h3 ha).comp conjugateRootULift)) =
      Spec.map (CommRingCat.ofHom (evalRing K h3 (otherRoot ha)))
    rw [evalRing_conjugate h3 ha]


@[reassoc] theorem conjugateFullLevel_over (h3 : (3 : K) ≠ 0) :
    conjugateFullLevel h3 ≫ fullLevelStructure h3 = fullLevelStructure h3 := by
  simp only [conjugateFullLevel, Category.assoc, fullLevelIsoHesse_inv_over,
    conjugateFamily_base_fst, fullLevelIsoHesse_hom_fst]

private theorem conjugateRoot_involutive :
    conjugateRootULift.comp conjugateRootULift = RingHom.id R := by
  let e : Ring ≃+* R := ULift.ringEquiv.symm
  have H : (conjugateRootULift.comp conjugateRootULift).comp e.toRingHom =
      (RingHom.id R).comp e.toRingHom := by
    apply WeierstrassCurve.UniversalLevelThree.Ring.ringHom_ext
    · change conjugateRootULift (conjugateRootULift parameterULift) = parameterULift
      simp only [conjugateRootULift_parameter]
    · change conjugateRootULift (conjugateRootULift rootOfUnityULift) = rootOfUnityULift
      simp only [conjugateRootULift_root, map_sub, map_neg, map_one]
      ring
  ext r : 1
  obtain ⟨r, rfl⟩ := e.surjective r
  exact DFunLike.congr_fun H r

private theorem rootBaseSwap_involutive : rootBaseSwap ≫ rootBaseSwap = 𝟙 _ := by
  rw [← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (conjugateRootULift.comp conjugateRootULift)) = 𝟙 _
  rw [conjugateRoot_involutive]
  exact Spec.map_id _

private theorem conjugateFamily_base_involutive :
    (conjugateFamily K).base ≫ (conjugateFamily K).base = 𝟙 _ := by
  apply prod.hom_ext
  · simp only [Category.assoc, conjugateFamily_base_fst, Category.id_comp]
  · simp only [Category.assoc, conjugateFamily_base_snd, Category.id_comp]
    rw [← Category.assoc, conjugateFamily_base_snd, Category.assoc, rootBaseSwap_involutive,
      Category.comp_id]

@[reassoc] theorem conjugateFullLevel_involutive (h3 : (3 : K) ≠ 0) :
    conjugateFullLevel h3 ≫ conjugateFullLevel h3 = 𝟙 _ := by
  simp only [conjugateFullLevel, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((conjugateFamily K).base), conjugateFamily_base_involutive,
    Category.id_comp, Iso.hom_inv_id]

@[reassoc] theorem rightLine_conjugateFullLevel (h3 : (3 : K) ≠ 0) {a : K}
    (ha : a ^ 2 + a + 1 = 0) :
    rightLine h3 ha ≫ conjugateFullLevel h3 = leftLine h3 ha := by
  rw [← leftLine_conjugateFullLevel h3 ha, Category.assoc, conjugateFullLevel_involutive,
    Category.comp_id]

private abbrev fineFamily (h3 : (3 : K) ≠ 0) :=
  (fineFullLevel K 3 h3 (le_refl 3)).1

private abbrev fineRep (h3 : (3 : K) ≠ 0) :=
  (fineFullLevel K 3 h3 (le_refl 3)).2

open Opposite

set_option backward.isDefEq.respectTransparency false in
private theorem classify_fineArrow (h3 : (3 : K) ≠ 0) {X : EllObj (Spec (.of K))}
    (f : X ⟶ fineFamily h3) :
    classifyFullLevel ((fineRep h3).homEquiv f) = f.base ≫ (fullLevelIsoHesse h3).inv := by
  let e := fineBaseIso K 3 h3 (le_refl 3)
  let q := (fineFamily h3).baseChangeFunctorHom (Over.mk e.inv)
  have : IsIso q := (EllObj.isIso_iff_isIso_base _ _).mpr
    (inferInstanceAs (IsIso e.inv))
  let g := f ≫ inv q
  let P := ModuliProblem.gamma (Spec (.of K)) 3
  have hgq : g ≫ q = f := by simp [g]
  have hgqBase : g.base ≫ e.inv = f.base := congrArg EllObj.Hom.base hgq
  let gb : X.base ⟶ fullLevelScheme K 3 := g.base
  have hgBase : gb = f.base ≫ e.hom := (Iso.comp_inv_eq e).mp hgqBase
  have hg : P.map g.op (universalMark K 3 h3 (le_refl 3)) = (fineRep h3).homEquiv f := by
    change P.map g.op (P.map q.op ((fineRep h3).homEquiv (𝟙 _))) = _
    rw [← (fineRep h3).homEquiv_eq q, ← (fineRep h3).homEquiv_comp g q, hgq]
  rw [← hg, classifyFullLevel_map, classify_universalMark]
  change gb ≫ 𝟙 _ = f.base ≫ e.hom
  exact (Category.comp_id _).trans hgBase

set_option backward.isDefEq.respectTransparency false in
/-- Root conjugation carries a classified full basis to another basis on the same
source elliptic curve. -/
theorem classify_conjugateFullLevel (h3 : (3 : K) ≠ 0) {X : EllObj (Spec (.of K))}
    (α : (ModuliProblem.gamma (Spec (.of K)) 3).obj (op X)) :
    ∃ β : (ModuliProblem.gamma (Spec (.of K)) 3).obj (op X),
      classifyFullLevel β = classifyFullLevel α ≫ conjugateFullLevel h3 := by
  let f := (fineRep h3).homEquiv.symm α
  have hf : classifyFullLevel α = f.base ≫ (fullLevelIsoHesse h3).inv :=
    (congrArg classifyFullLevel ((fineRep h3).homEquiv.apply_symm_apply α)).symm.trans
      (classify_fineArrow h3 f)
  let g : X ⟶ fineFamily h3 := f ≫ conjugateFamily K
  refine ⟨(fineRep h3).homEquiv g, ?_⟩
  rw [classify_fineArrow h3 g, hf]
  change (f.base ≫ (conjugateFamily K).base) ≫ (fullLevelIsoHesse h3).inv = _
  simp only [conjugateFullLevel, Category.assoc, Iso.inv_hom_id_assoc]

end Conjugation

#print axioms fullLevelIsoParameterLines_algClosed
#print axioms componentOverIsoParameterLine
#print axioms componentIsoParameterLine
#print axioms classify_conjugateFullLevel
#print axioms leftLine_conjugateFullLevel
#print axioms rightLine_conjugateFullLevel

end
end IgusaHesseComponent
