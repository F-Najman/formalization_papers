import TateCuspWeierstrassRigidity
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.GroupLaw
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Neg
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass

/-!
# Automorphisms of ordinary pointed Weierstrass models at three
-/

open AlgebraicGeometry CategoryTheory IsLocalRing WeierstrassCurve

namespace NajmanSupersingular.YOneModel

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R] (W : WeierstrassCurve R)

private theorem b₂_isUnit_at_three (h3 : residue R (3 : R) = 0) (hc4 : IsUnit W.c₄) :
    IsUnit W.b₂ := by
  apply (residue_ne_zero_iff_isUnit _).mp
  intro h
  have h3' : (3 : ResidueField R) = 0 := by simpa only [map_ofNat] using h3
  apply (hc4.map (residue R)).ne_zero
  rw [c₄, map_sub, map_pow, map_mul, map_ofNat, h, zero_pow (by decide)]
  linear_combination -8 * residue R W.b₄ * h3'

private theorem variableChange_eq_one_of_u_eq_one
    (h2 : IsUnit (2 : R)) (hc4 : IsUnit W.c₄)
    {C : VariableChange R} (hu : C.u = 1) (hC : C • W = W) : C = 1 := by
  obtain ⟨e1, e2, e3, e4, -⟩ := WeierstrassCurve.ext_iff.mp hC
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄, hu,
    inv_one, Units.val_one, one_pow, one_mul] at e1 e2 e3 e4
  have hs : C.s = 0 := by
    apply h2.mul_left_cancel
    linear_combination e1
  have hr3 : 3 * C.r = 0 := by
    rw [hs] at e2
    linear_combination e2
  have hr : C.r = 0 := by
    by_cases h3 : IsUnit (3 : R)
    · exact h3.mul_left_cancel (hr3.trans (mul_zero _).symm)
    apply (b₂_isUnit_at_three W ((residue_eq_zero_iff _).2 h3) hc4).mul_left_cancel
    rw [b₂, mul_zero]
    rw [hs] at e4
    linear_combination 2 * e4 + W.a₁ * e3 - 2 * C.r * hr3
  have ht : C.t = 0 := by
    apply h2.mul_left_cancel
    rw [hr] at e3
    linear_combination e3
  exact VariableChange.ext hu hr hs ht

private theorem unit_scale_eq_one_or_neg (h2 : IsUnit (2 : R))
    (hc4 : IsUnit W.c₄) (hc6 : IsUnit W.c₆) {C : VariableChange R}
    (hC : C • W = W) : C.u = 1 ∨ C.u = -1 := by
  have h4 : (↑(C.u⁻¹) : R) ^ 4 = 1 := by
    apply hc4.mul_right_cancel
    simpa only [variableChange_c₄, one_mul] using congrArg WeierstrassCurve.c₄ hC
  have h6 : (↑(C.u⁻¹) : R) ^ 6 = 1 := by
    apply hc6.mul_right_cancel
    simpa only [variableChange_c₆, one_mul] using congrArg WeierstrassCurve.c₆ hC
  have hsq : (↑(C.u⁻¹) : R) ^ 2 = 1 := by
    linear_combination h6 - (↑(C.u⁻¹) : R) ^ 2 * h4
  have hz : ((↑(C.u⁻¹) : R) + 1) * (1 - (↑(C.u⁻¹) : R)) = 0 := by
    linear_combination -hsq
  have hu : IsUnit (((↑(C.u⁻¹) : R) + 1) + (1 - (↑(C.u⁻¹) : R))) := by
    convert h2 using 1
    ring
  rcases isUnit_or_isUnit_of_isUnit_add hu with hp | hm
  · have he : (↑(C.u⁻¹) : R) = 1 := by
      have h : 1 - (↑(C.u⁻¹) : R) = 0 :=
        hp.mul_left_cancel (hz.trans (mul_zero _).symm)
      exact (sub_eq_zero.mp h).symm
    exact .inl (inv_eq_one.mp (Units.val_eq_one.mp he))
  · have he : (↑(C.u⁻¹) : R) = -1 := by
      have h : (↑(C.u⁻¹) : R) + 1 = 0 :=
        hm.mul_right_cancel (hz.trans (zero_mul _).symm)
      exact eq_neg_of_add_eq_zero_left h
    have h : C.u⁻¹ = -1 := Units.val_eq_neg_one.mp he
    exact .inr (by simpa using congrArg Inv.inv h)

/-- Over a local ring with 2 and the ordinary invariants invertible, an automorphism of a
Weierstrass equation is the identity or negation. The statement allows nilpotents. -/
theorem variableChange_eq_one_or_neg_of_two_isUnit
    (h2 : IsUnit (2 : R))
    (hc4 : IsUnit W.c₄) (hc6 : IsUnit W.c₆) {C : VariableChange R} (hC : C • W = W) :
    C = 1 ∨ C = W.negVariableChange := by
  rcases unit_scale_eq_one_or_neg W h2 hc4 hc6 hC with hu | hu
  · exact .inl (variableChange_eq_one_of_u_eq_one W h2 hc4 hu hC)
  · have hdu : (C * W.negVariableChange).u = 1 := by simp [hu]
    have hd : (C * W.negVariableChange) • W = W := by simp [mul_smul, hC]
    have he := variableChange_eq_one_of_u_eq_one W h2 hc4 hdu hd
    right
    calc
      C = (C * W.negVariableChange) * W.negVariableChange := by simp [mul_assoc]
      _ = W.negVariableChange := by rw [he, one_mul]

/-- A pointed automorphism of the actual projective Weierstrass scheme is identity or negation. -/
theorem pointedProjModel_aut_eq_id_or_neg_of_two_isUnit
    (h2 : IsUnit (2 : R))
    (hc4 : IsUnit W.c₄) (hc6 : IsUnit W.c₆) (e : W.projModel ≅ W.projModel)
    (hover : e.hom ≫ W.projModelOver = W.projModelOver)
    (hzero : W.projModelZero ≫ e.hom = W.projModelZero) :
    e.hom = 𝟙 _ ∨ e.hom = W.projModelNeg := by
  obtain ⟨C, ⟨hC, he⟩, -⟩ :=
    WeierstrassCurve.existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom e hover hzero
  rcases variableChange_eq_one_or_neg_of_two_isUnit W h2 hc4 hc6 hC with rfl | rfl
  · exact .inl (he.trans ((W.eqToHom_comp_projModelVariableChangeIso_hom_eq_id_iff hC).2 rfl))
  · exact .inr (he.trans (by rfl))

theorem variableChange_eq_one_or_neg_at_three
    (h2 : IsUnit (2 : R)) (_h3 : residue R (3 : R) = 0)
    (hc4 : IsUnit W.c₄) (hc6 : IsUnit W.c₆) {C : VariableChange R} (hC : C • W = W) :
    C = 1 ∨ C = W.negVariableChange :=
  variableChange_eq_one_or_neg_of_two_isUnit W h2 hc4 hc6 hC

theorem pointedProjModel_aut_eq_id_or_neg_at_three
    (h2 : IsUnit (2 : R)) (_h3 : residue R (3 : R) = 0)
    (hc4 : IsUnit W.c₄) (hc6 : IsUnit W.c₆) (e : W.projModel ≅ W.projModel)
    (hover : e.hom ≫ W.projModelOver = W.projModelOver)
    (hzero : W.projModelZero ≫ e.hom = W.projModelZero) :
    e.hom = 𝟙 _ ∨ e.hom = W.projModelNeg :=
  pointedProjModel_aut_eq_id_or_neg_of_two_isUnit W h2 hc4 hc6 e hover hzero

end NajmanSupersingular.YOneModel

namespace NajmanSupersingular.YOneModel

open TauCeti TauCeti.AlgebraicGeometry EllipticCurveGeom

universe u

variable {R : Type u} [CommRing R]

private theorem c₄_isUnit_of_j {W : WeierstrassCurve R} [W.IsElliptic] (h : IsUnit W.j) :
    IsUnit W.c₄ := by
  rw [WeierstrassCurve.j] at h
  apply (isUnit_pow_iff (by decide : 3 ≠ 0)).mp
  exact (W.Δ'⁻¹.isUnit_units_mul _).mp h

private theorem c₆_isUnit_of_j_sub {W : WeierstrassCurve R} [W.IsElliptic]
    (h : IsUnit (W.j - 1728)) : IsUnit W.c₆ := by
  have hmul : W.c₆ ^ 2 = (W.j - 1728) * W.Δ := by
    have h' : W.c₄ ^ 3 = W.j * W.Δ := by
      rw [WeierstrassCurve.j, ← W.coe_Δ', mul_right_comm, Units.inv_mul, one_mul]
    linear_combination h' + W.c_relation
  exact (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (by rw [hmul]; exact h.mul W.isUnit_Δ)

private noncomputable abbrev testJ (E : EllipticCurveGeom (Spec (.of R))) : R :=
  (Scheme.ΓSpecIso (.of R)).hom E.j

private theorem chart_testJ {E : EllipticCurveGeom (Spec (.of R))}
    (W : WeierstrassCurve R) [W.IsElliptic]
    (e : W.toEllipticCurveGeom.carrier ≅ E.carrier)
    (ho : e.hom ≫ E.structureMap = W.toEllipticCurveGeom.structureMap)
    (hz : W.toEllipticCurveGeom.zero ≫ e.hom = E.zero) :
    testJ E = W.j := by
  have he : IsPullback e.hom W.toEllipticCurveGeom.structureMap E.structureMap (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa using ho⟩
  have hj := appTop_j_of_isPullback he (by simpa using hz)
  rw [Scheme.Hom.id_appTop, CommRingCat.id_apply, W.j_toEllipticCurveGeom] at hj
  exact (congrArg (Scheme.ΓSpecIso (.of R)).hom hj).trans (by simp)

private theorem inv_over {X Y S : Scheme.{u}} (e : X ≅ Y)
    {f : X ⟶ S} {g : Y ⟶ S} (h : e.hom ≫ g = f) : e.inv ≫ f = g :=
  (Iso.inv_comp_eq e).2 h.symm

private theorem zero_inv {X Y S : Scheme.{u}} (e : X ≅ Y)
    {a : S ⟶ X} {b : S ⟶ Y} (h : a ≫ e.hom = b) : b ≫ e.inv = a :=
  (Iso.comp_inv_eq e).2 h.symm

/-- A pointed Weierstrass comparison for the same nonexceptional j induces a pointed
comparison for elliptic schemes over a strictly henselian local base. -/
theorem exists_pointedEllipticIso_of_weierstrass_comparison [IsStrictlyHenselianLocalRing R]
    (E F : EllipticCurveGeom (Spec (.of R)))
    (hCompare : ∀ (W V : WeierstrassCurve R) [W.IsElliptic] [V.IsElliptic],
      W.j = V.j → IsUnit W.j → IsUnit (W.j - 1728) →
      Nonempty {e : V.projModel ≅ W.projModel // e.hom ≫ W.projModelOver = V.projModelOver ∧
        V.projModelZero ≫ e.hom = W.projModelZero})
    (hj : E.j = F.j)
    (hj0 : IsUnit (testJ E)) (hj1728 : IsUnit (testJ E - 1728)) :
    ∃ e : F.carrier ≅ E.carrier,
      e.hom ≫ E.structureMap = F.structureMap ∧ F.zero ≫ e.hom = E.zero := by
  obtain ⟨W, hW, eW, eWo, eWz⟩ := E.exists_iso_toEllipticCurveGeom
  obtain ⟨V, hV, eV, eVo, eVz⟩ := F.exists_iso_toEllipticCurveGeom
  have ew := chart_testJ W eW eWo eWz
  have ev := chart_testJ V eV eVo eVz
  have heq : testJ E = testJ F := congrArg (Scheme.ΓSpecIso (.of R)).hom hj
  rw [ew] at hj0 hj1728
  obtain ⟨⟨q, qo, qz⟩⟩ := hCompare W V
    (ew.symm.trans (heq.trans ev)) hj0 hj1728
  let x := W.toEllipticCurveGeomIso
  let y := V.toEllipticCurveGeomIso
  refine ⟨eV.symm ≪≫ y ≪≫ q ≪≫ x.symm ≪≫ eW, ?_, ?_⟩
  · change (eV.inv ≫ y.hom ≫ q.hom ≫ x.inv ≫ eW.hom) ≫ E.structureMap = F.structureMap
    have hy : y.hom ≫ V.projModelOver = V.toEllipticCurveGeom.structureMap :=
      V.toEllipticCurveGeomIso_hom_projModelOver
    simp only [Category.assoc, eWo, inv_over x W.toEllipticCurveGeomIso_hom_projModelOver,
      qo, hy, inv_over eV eVo]
  · change F.zero ≫ eV.inv ≫ y.hom ≫ q.hom ≫ x.inv ≫ eW.hom = E.zero
    rw [reassoc_of% zero_inv eV eVz, V.zero_toEllipticCurveGeomIso_hom_assoc,
      reassoc_of% qz, reassoc_of% zero_inv x W.zero_toEllipticCurveGeomIso_hom, eWz]

theorem exists_pointedEllipticIso_of_j_eq_of_two_isUnit [IsStrictlyHenselianLocalRing R]
    (E F : EllipticCurveGeom (Spec (.of R))) (h2 : IsUnit (2 : R))
    (hj : E.j = F.j)
    (hj0 : IsUnit (testJ E)) (hj1728 : IsUnit (testJ E - 1728)) :
    ∃ e : F.carrier ≅ E.carrier,
      e.hom ≫ E.structureMap = F.structureMap ∧ F.zero ≫ e.hom = E.zero := by
  exact exists_pointedEllipticIso_of_weierstrass_comparison E F
    (fun W V _ _ h hu hv ↦ exists_pointedProjModelIso_of_j_eq_of_two_isUnit W V h2 h hu hv)
    hj hj0 hj1728

/-- The pointed Weierstrass automorphism classification carries over to elliptic schemes
with nonexceptional j over a local base. -/
theorem pointedElliptic_aut_eq_id_or_neg_of_weierstrass_classification [IsLocalRing R]
    (E : EllipticCurveGeom (Spec (.of R)))
    (hClassify : ∀ (W : WeierstrassCurve R) [W.IsElliptic],
      IsUnit W.j → IsUnit (W.j - 1728) →
      ∀ e : W.projModel ≅ W.projModel, e.hom ≫ W.projModelOver = W.projModelOver →
        W.projModelZero ≫ e.hom = W.projModelZero → e.hom = 𝟙 _ ∨ e.hom = W.projModelNeg)
    (hj0 : IsUnit (testJ E))
    (hj1728 : IsUnit (testJ E - 1728)) (e : E.carrier ≅ E.carrier)
    (ho : e.hom ≫ E.structureMap = E.structureMap) (hz : E.zero ≫ e.hom = E.zero) :
    e.hom = 𝟙 _ ∨ e.hom = E.neg := by
  obtain ⟨W, hW, a, ao, az⟩ := E.exists_iso_toEllipticCurveGeom
  have hw := chart_testJ W a ao az
  rw [hw] at hj0 hj1728
  let x := W.toEllipticCurveGeomIso
  let d := x.symm ≪≫ a
  have hdO : d.hom ≫ E.structureMap = W.projModelOver := by
    change (x.inv ≫ a.hom) ≫ E.structureMap = _
    rw [Category.assoc, ao]
    exact inv_over x W.toEllipticCurveGeomIso_hom_projModelOver
  have hdZ : W.projModelZero ≫ d.hom = E.zero := by
    change W.projModelZero ≫ x.inv ≫ a.hom = _
    rw [reassoc_of% zero_inv x W.zero_toEllipticCurveGeomIso_hom, az]
  let b := d ≪≫ e ≪≫ d.symm
  have hbo : b.hom ≫ W.projModelOver = W.projModelOver := by
    change (d.hom ≫ e.hom ≫ d.inv) ≫ W.projModelOver = _
    rw [Category.assoc, Category.assoc, inv_over d hdO, ho, hdO]
  have hbz : W.projModelZero ≫ b.hom = W.projModelZero := by
    change W.projModelZero ≫ d.hom ≫ e.hom ≫ d.inv = _
    rw [reassoc_of% hdZ, reassoc_of% hz, zero_inv d hdZ]
  have hn : W.projModelNeg ≫ d.hom = d.hom ≫ E.neg := by
    have hp : IsPullback a.hom W.toEllipticCurveGeom.structureMap E.structureMap (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simpa using ao⟩
    have ha := EllipticCurveGeom.neg_comp_of_isPullback hp (by simpa using az)
    have hx : W.projModelNeg ≫ x.inv = x.inv ≫ W.toEllipticCurveGeom.neg := by
      apply (cancel_mono x.hom).mp
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
        W.neg_toEllipticCurveGeomIso_hom, Iso.inv_hom_id_assoc]
    change W.projModelNeg ≫ x.inv ≫ a.hom = (x.inv ≫ a.hom) ≫ E.neg
    rw [← Category.assoc, hx, Category.assoc, ha, Category.assoc]
  rcases hClassify W hj0 hj1728 b hbo hbz with h | h
  · left
    apply (cancel_epi d.hom).mp
    have h' := congrArg (· ≫ d.hom) h
    change (d.hom ≫ e.hom ≫ d.inv) ≫ d.hom = 𝟙 _ ≫ d.hom at h'
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp] using h'
  · right
    apply (cancel_epi d.hom).mp
    have h' := congrArg (· ≫ d.hom) h
    change (d.hom ≫ e.hom ≫ d.inv) ≫ d.hom = W.projModelNeg ≫ d.hom at h'
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hn] using h'

theorem pointedElliptic_aut_eq_id_or_neg_of_two_isUnit [IsLocalRing R]
    (E : EllipticCurveGeom (Spec (.of R))) (h2 : IsUnit (2 : R))
    (hj0 : IsUnit (testJ E))
    (hj1728 : IsUnit (testJ E - 1728)) (e : E.carrier ≅ E.carrier)
    (ho : e.hom ≫ E.structureMap = E.structureMap) (hz : E.zero ≫ e.hom = E.zero) :
    e.hom = 𝟙 _ ∨ e.hom = E.neg := by
  exact pointedElliptic_aut_eq_id_or_neg_of_weierstrass_classification E
    (fun W _ h0 h1728 ↦ pointedProjModel_aut_eq_id_or_neg_of_two_isUnit W h2
      (c₄_isUnit_of_j h0) (c₆_isUnit_of_j_sub h1728)) hj0 hj1728 e ho hz

theorem exists_pointedEllipticIso_of_j_eq_at_three [IsStrictlyHenselianLocalRing R]
    (E F : EllipticCurveGeom (Spec (.of R))) (h2 : IsUnit (2 : R))
    (_h3 : residue R (3 : R) = 0) (hj : E.j = F.j)
    (hj0 : IsUnit (testJ E)) (hj1728 : IsUnit (testJ E - 1728)) :
    ∃ e : F.carrier ≅ E.carrier,
      e.hom ≫ E.structureMap = F.structureMap ∧ F.zero ≫ e.hom = E.zero :=
  exists_pointedEllipticIso_of_j_eq_of_two_isUnit E F h2 hj hj0 hj1728

theorem pointedElliptic_aut_eq_id_or_neg_at_three [IsLocalRing R]
    (E : EllipticCurveGeom (Spec (.of R))) (h2 : IsUnit (2 : R))
    (_h3 : residue R (3 : R) = 0) (hj0 : IsUnit (testJ E))
    (hj1728 : IsUnit (testJ E - 1728)) (e : E.carrier ≅ E.carrier)
    (ho : e.hom ≫ E.structureMap = E.structureMap) (hz : E.zero ≫ e.hom = E.zero) :
    e.hom = 𝟙 _ ∨ e.hom = E.neg :=
  pointedElliptic_aut_eq_id_or_neg_of_two_isUnit E h2 hj0 hj1728 e ho hz

#print axioms exists_pointedEllipticIso_of_j_eq_of_two_isUnit
#print axioms pointedElliptic_aut_eq_id_or_neg_of_two_isUnit
#print axioms exists_pointedEllipticIso_of_j_eq_at_three
#print axioms pointedElliptic_aut_eq_id_or_neg_at_three
#print axioms variableChange_eq_one_or_neg_at_three
#print axioms pointedProjModel_aut_eq_id_or_neg_at_three

end NajmanSupersingular.YOneModel
