import Remark35DiamondQuotient
import TauCeti.AlgebraicGeometry.Scheme.Place.Hom
import TauCeti.RingTheory.PowerSeries.Ideal

/-! A rational cusp of the level-25 diamond quotient. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open NajmanSupersingular NajmanSupersingular.YOneModel RationalYOneCompactification SectionFive SporadicIsogenyDescent
open WeierstrassCurve WeierstrassCurve.UniversalTate
open scoped PowerSeries LaurentSeries WithZero

namespace Remark35DiamondCusp

noncomputable section

private abbrev B := Spec (.of ℚ)
private abbrev R := ℚ⟦X⟧
private abbrev K := ℚ⸨X⸩
private abbrev h25 : 4 ≤ (25 : ℕ) := by decide
private abbrev C := SectionFive.curve 25 h25
private abbrev Y := rationalYOne 25
private abbrev i := SectionFive.inclusion 25 h25
private abbrev law : C ⟶ B := C ↘ B
attribute [local instance] NajmanSupersingular.YOneModel.tateLaurentRankOne
private local instance : NormedField K := tateLaurentNormedField ℚ
private local instance : IsIntegral Y := SectionFive.rationalOpenIntegral 25 h25
local instance : NeZero (25 : ℕ) := ⟨by decide⟩

private abbrev t := tateLaurentUniformizer ℚ
private abbrev q := t ^ (25 : ℕ)
private abbrev hq := norm_tateLaurentUniformizer_pow_lt_one ℚ 25 (by decide)
private abbrev W := tateCurveAt q hq

private theorem tate_mark_order :
    orderOf (t : Kˣ ⧸ Subgroup.zpowers q) = 25 := by
  have ht : ‖(t : K)‖ = (2 : ℝ)⁻¹ := norm_tateLaurent_X
  apply (orderOf_eq_iff (by decide : 0 < (25 : ℕ))).2
  constructor
  · rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
  · intro m hm hm₀ h
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
    obtain ⟨z, hz⟩ := h
    have hpow : t ^ ((25 : ℤ) * z) = t ^ (m : ℤ) := by
      rw [zpow_mul, show (25 : ℤ) = ((25 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
      exact hz
    have hnorm : ‖(t : K)‖ ^ ((25 : ℤ) * z) = ‖(t : K)‖ ^ (m : ℤ) := by
      simpa only [Units.val_zpow_eq_zpow_val, norm_zpow] using
        congrArg (fun x : Kˣ ↦ ‖(x : K)‖) hpow
    have hi : ((25 : ℤ) * z) = (m : ℤ) := zpow_right_injective₀
      (show 0 < ‖(t : K)‖ by rw [ht]; norm_num)
      (show ‖(t : K)‖ ≠ 1 by rw [ht]; norm_num) hnorm
    have hd : (25 : ℕ) ∣ m := Int.natCast_dvd_natCast.mp ⟨z, hi.symm⟩
    exact (not_le_of_gt hm) (Nat.le_of_dvd hm₀ hd)

private abbrev base : Spec (.of R) ⟶ B := Spec.algebraMap ℚ R
private abbrev genericInclusion : Spec (.of K) ⟶ Spec (.of R) := Spec.algebraMap R K
private abbrev zeroSection : B ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : R →+* ℚ))

private theorem exists_tate_marking :
    ∃ f : Spec (.of K) ⟶ Y,
      f ≫ rationalStructureMap 25 = genericInclusion ≫ base ∧ rationalYOneJValue f = W.j := by
  classical
  let u : Additive (Kˣ ⧸ Subgroup.zpowers q) := .ofMul t
  let P := tateUniformizationEquiv q hq u
  have hP : addOrderOf P = 25 :=
    (addOrderOf_injective (tateUniformizationHom q hq)
      (tateUniformizationHom_injective q hq) (x := u)).trans tate_mark_order
  let Q := W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd P)
  have hQ : orderOf Q = 25 := (W.toEllipticCurveGeomPointsMulEquiv.symm.orderOf_eq _).trans hP
  have hnaive := (EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq (P := Q)).mpr hQ
  rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt] at hnaive
  simp only [EllipticCurveGeom.isEmpty_equalizer_one_iff] at hnaive
  obtain ⟨⟨f, g⟩, ⟨hg, hzero, _⟩, _⟩ :=
    EllipticCurveGeom.existsUnique_yOne h25 hnaive.1 hnaive.2
  let F : Spec (.of K) ⟶ Y := prod.lift (genericInclusion ≫ base) f
  have hf : F ≫ prod.snd = f := prod.lift_snd _ _
  refine ⟨F, prod.lift_fst _ _, rationalYOneJValue_eq_of_classifying W F g ?_ ?_⟩
  · rwa [← Category.assoc, hf]
  · rwa [← Category.assoc F, hf]

private theorem zeroSection_over : zeroSection ≫ base = 𝟙 B := by
  change Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : R →+* ℚ)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℚ R)) = 𝟙 _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hε : (PowerSeries.constantCoeff : R →+* ℚ).comp (algebraMap ℚ R) = RingHom.id ℚ :=
    RingHom.ext PowerSeries.constantCoeff_C
  rw [hε]
  exact Spec.map_id _

private theorem exists_tate_extension {f : Spec (.of K) ⟶ Y}
    (hf : f ≫ rationalStructureMap 25 = genericInclusion ≫ base) :
    ∃ g : Spec (.of R) ⟶ C, genericInclusion ≫ g = f ≫ i ∧ g ≫ law = base := by
  have hf' : (f ≫ i) ≫ law = genericInclusion ≫ base := by
    rw [Category.assoc, openToNormalizedCurve_comp, hf]
  let b := pullback.lift genericInclusion (f ≫ i) hf'.symm
  have hb : b ≫ pullback.fst base law = genericInclusion := pullback.lift_fst _ _ _
  obtain ⟨g, ⟨hη, hg⟩, _⟩ := GonalityDensity.existsUnique_section_extension_over_dvr
    (pullback.fst base law) b hb
  refine ⟨g ≫ pullback.snd base law, ?_, ?_⟩
  · rw [← Category.assoc, hη]
    exact pullback.lift_snd _ _ _
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hg, Category.id_comp]

private theorem norm_algebraMap_powerSeries_le_one (r : R) : ‖algebraMap R K r‖ ≤ 1 := by
  apply Valued.toNormedField.norm_le_one_iff.mpr
  exact (LaurentSeries.val_le_one_iff_eq_coe ℚ _).mpr ⟨r, rfl⟩

private theorem tate_j_not_in_range : W.j ∉ Set.range (algebraMap R K) := by
  rintro ⟨r, hr⟩
  have he := norm_algebraMap_powerSeries_le_one r
  exact (one_lt_norm_tateCurveAt_j q hq).not_ge (hr ▸ he)

private theorem j_value_of_extended {f : Spec (.of K) ⟶ Y} {a : Spec (.of R) ⟶ Y}
    (h : genericInclusion ≫ a = f) : rationalYOneJValue f ∈ Set.range (algebraMap R K) := by
  refine ⟨(Scheme.ΓSpecIso (.of R)).hom (a.appTop (rationalYOneJ 25)), ?_⟩
  rw [← h, rationalYOneJValue, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have e := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R K))
  exact congrArg (fun m : Γ(Spec (.of R), ⊤) ⟶ CommRingCat.of K ↦
    m (a.appTop (rationalYOneJ 25))) e.symm

private theorem specialization_outside_open {f : Spec (.of K) ⟶ Y}
    (hf : rationalYOneJValue f = W.j) {g : Spec (.of R) ⟶ C}
    (hg : genericInclusion ≫ g = f ≫ i) :
    g (IsLocalRing.closedPoint R) ∉ Set.range i := by
  intro h
  have hh : Set.range g ⊆ Set.range i := by
    rintro _ ⟨z, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint z).map g.continuous).mem_open
      i.isOpenEmbedding.isOpen_range h
  let a := IsOpenImmersion.lift i g hh
  have ha : a ≫ i = g := IsOpenImmersion.lift_fac i g hh
  have he : genericInclusion ≫ a = f := by
    apply (cancel_mono i).mp
    rw [Category.assoc, ha, hg]
  exact tate_j_not_in_range (hf ▸ j_value_of_extended he)

/-- The extension of the modular j-coordinate to the rational function field of X₁(25). -/
def modularJ : Remark35DiamondQuotient.F :=
  i.functionFieldEquiv.symm (Y.germToFunctionField ⊤ (rationalYOneJ 25))

@[simp] private theorem inclusion_modularJ :
    i.functionFieldMap modularJ = Y.germToFunctionField ⊤ (rationalYOneJ 25) :=
  i.functionFieldEquiv.apply_symm_apply _

private theorem tate_generic {f : Spec (.of K) ⟶ Y} {g : Spec (.of R) ⟶ C}
    (hj : rationalYOneJValue f = W.j) (hg : genericInclusion ≫ g = f ≫ i) :
    IsDominant (f ≫ i) := by
  apply isDominant_iff_genericPoint_eq.mpr
  let z := genericPoint (Spec (.of K))
  by_contra h
  have hc : IsClosed ({(f ≫ i) z} : Set C) :=
    TauCeti.AlgebraicGeometry.Scheme.isClosed_singleton_of_ne_genericPoint (by
      exact (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) ℚ).le) h
  have hs : (f ≫ i) z ⤳ g (IsLocalRing.closedPoint R) := by
    rw [← hg, Scheme.Hom.comp_apply]
    exact (IsLocalRing.specializes_closedPoint (genericInclusion z)).map g.continuous
  have he : g (IsLocalRing.closedPoint R) = (f ≫ i) z := hs.mem_closed hc rfl
  exact specialization_outside_open hj hg ⟨f z, he.symm⟩

private theorem generic_tate_open {f : Spec (.of K) ⟶ Y} [IsDominant (f ≫ i)] :
    IsDominant f := by
  apply isDominant_iff_genericPoint_eq.mpr
  apply i.isOpenEmbedding.injective
  change (f ≫ i) (genericPoint (Spec (.of K))) = i (genericPoint Y)
  rw [(f ≫ i).genericPoint_eq_of_isDominant, i.genericPoint_eq_of_isDominant]

private theorem appLE_top_top {X Z : Scheme.{0}} (f : X ⟶ Z)
    (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) : f.appLE ⊤ ⊤ e = f.appTop := by
  let V := Opposite.op (⊤ : X.Opens)
  let m : V ⟶ V := (homOfLE e).op
  change f.appTop ≫ X.presheaf.map m = _
  calc
    _ = f.appTop ≫ X.presheaf.map (𝟙 V) :=
      congrArg (fun h : V ⟶ V ↦ f.appTop ≫ X.presheaf.map h) (Subsingleton.elim _ _)
    _ = f.appTop ≫ 𝟙 _ := congrArg (f.appTop ≫ ·) (X.presheaf.map_id V)
    _ = _ := Category.comp_id _

private theorem pull_appLE_germ {X Z : Scheme.{0}} [IsIntegral X] [IsIntegral Z]
    (m : X ⟶ Z) [IsDominant m] (U : Z.Opens) (V : X.Opens)
    [Nonempty U] [Nonempty V] (e : V ≤ m ⁻¹ᵁ U) (s : Γ(Z, U)) :
    X.germToFunctionField V (m.appLE U V e s) =
      m.functionFieldMap (Z.germToFunctionField U s) := by
  have h : m.appLE U V e ≫ X.germToFunctionField V =
      Z.germToFunctionField U ≫ m.functionFieldMap := by
    simp [Scheme.germToFunctionField, Scheme.Hom.appLE]
  exact ConcreteCategory.congr_hom h s

private theorem tate_pole {f : Spec (.of K) ⟶ Y} {g : Spec (.of R) ⟶ C}
    (hj : rationalYOneJValue f = W.j) (hg : genericInclusion ≫ g = f ≫ i)
    [IsDiscreteValuationRing (C.presheaf.stalk (g (IsLocalRing.closedPoint R)))] :
    modularJ ∉ (C.toPlace (k := ℚ) (g (IsLocalRing.closedPoint R))).integers := by
  let : IsDominant (f ≫ i) := tate_generic hj hg
  let : IsDominant f := generic_tate_open
  intro hi
  obtain ⟨a, ha⟩ := (C.mem_toPlace_integers_iff_exists_stalk (k := ℚ) _ _).mp hi
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq C.presheaf a
  let : Nonempty U := ⟨⟨_, hU⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField] at ha
  have hu : (⊤ : (Spec (.of R)).Opens) ≤ g ⁻¹ᵁ U := by
    intro z _
    exact (IsLocalRing.specializes_closedPoint z).mem_open (g ⁻¹ᵁ U).isOpen hU
  let sR := g.appLE U ⊤ hu s
  have hgeneric : (⊤ : (Spec (.of K)).Opens) ≤ genericInclusion ⁻¹ᵁ ⊤ := by
    rw [Scheme.Hom.preimage_top]
  have hpre : (⊤ : (Spec (.of K)).Opens) ≤ (genericInclusion ≫ g) ⁻¹ᵁ U := by
    intro z _
    exact hu (show genericInclusion z ∈ (⊤ : (Spec (.of R)).Opens) from trivial)
  have hb : (genericInclusion ≫ g).appLE U ⊤ hpre s = genericInclusion.appTop sR := by
    have hh := Scheme.Hom.appLE_comp_appLE genericInclusion g U ⊤ ⊤ hu hgeneric
    rw [appLE_top_top] at hh
    exact (ConcreteCategory.congr_hom hh s).symm
  have hv : (Spec (.of K)).germToFunctionField ⊤ (f.appTop (rationalYOneJ 25)) =
      (Spec (.of K)).germToFunctionField ⊤ (genericInclusion.appTop sR) := by
    classical
    rw [← hb]
    have hc : (⊤ : (Spec (.of K)).Opens) ≤ (f ≫ i) ⁻¹ᵁ U := by
      intro z _
      change (f ≫ i) z ∈ U
      rw [← hg, Scheme.Hom.comp_apply]
      exact hu (show genericInclusion z ∈ (⊤ : (Spec (.of R)).Opens) from trivial)
    have hcomp (m : Spec (.of K) ⟶ C) (hm : m = f ≫ i)
        (hp : (⊤ : (Spec (.of K)).Opens) ≤ m ⁻¹ᵁ U) :
        m.appLE U ⊤ hp s = (f ≫ i).appLE U ⊤ hc s := by
      subst m
      rfl
    rw [hcomp _ hg hpre, pull_appLE_germ, ha, Scheme.Hom.functionFieldMap_comp,
      CommRingCat.comp_apply, inclusion_modularJ]
    symm
    exact ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap ⊤) (rationalYOneJ 25)
  have he := (Spec (.of K)).germToFunctionField_injective ⊤ hv
  have hspec := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R K))) sR
  apply tate_j_not_in_range
  refine ⟨(Scheme.ΓSpecIso (.of R)).hom sR, ?_⟩
  rw [← hj, rationalYOneJValue, he]
  exact hspec.symm

/-- X₁(25) has a rational section which is a pole of its actual modular j-function. -/
theorem exists_rational_cusp :
    ∃ a : Spec (.of ℚ) ⟶ C, a ≫ law = 𝟙 B ∧
      let x := a (IsLocalRing.closedPoint ℚ)
      ∃ (h : IsDiscreteValuationRing (C.presheaf.stalk x)),
        let := h
        modularJ ∉ (C.toPlace (k := ℚ) x).integers := by
  obtain ⟨f, hf, hj⟩ := exists_tate_marking
  obtain ⟨g, hg, hbase⟩ := exists_tate_extension hf
  let a := zeroSection ≫ g
  have ha : a ≫ law = 𝟙 B := by rw [Category.assoc, hbase, zeroSection_over]
  let x := a (IsLocalRing.closedPoint ℚ)
  have hdim : Order.coheight x = 1 := Scheme.IsCurveOver.coheight_section_eq_one ℚ ha
  let : IsDiscreteValuationRing (C.presheaf.stalk x) :=
    isDiscreteValuationRing_stalk_of_smooth ℚ ⟨x, hdim⟩
  have he : x = g (IsLocalRing.closedPoint R) := by
    change g (zeroSection (IsLocalRing.closedPoint ℚ)) = _
    rw [show zeroSection (IsLocalRing.closedPoint ℚ) = IsLocalRing.closedPoint R from
      IsLocalRing.comap_closedPoint (PowerSeries.constantCoeff : R →+* ℚ)]
  have hTransport (y : C) (hy : y = g (IsLocalRing.closedPoint R))
      [IsDiscreteValuationRing (C.presheaf.stalk y)] :
      modularJ ∉ (C.toPlace (k := ℚ) y).integers := by
    subst y
    exact tate_pole hj hg
  exact ⟨a, ha, inferInstance, hTransport x he⟩

private abbrev A := EllObj.yOne B 25
private abbrev diamondFamily : A ≅ A := diamondFamilyIso B h25 6 (by decide)
private abbrev prodIso := productIso 25 B
private abbrev d := Remark35DiamondQuotient.openDiamond6.hom

private theorem productIso_j :
    prodIso.hom.appTop (rationalYOneJ 25) = A.curve.j := by
  let j := EllObj.yOneι B 25
  have hb : prodIso.hom ≫ (prod.snd ≫ TauCeti.AlgebraicGeometry.UniversalTate.yOneι 25) = j.base ≫ prod.snd := by
    rw [← Category.assoc]
    change (prod.lift _ _ ≫ prod.snd) ≫ TauCeti.AlgebraicGeometry.UniversalTate.yOneι 25 = _
    rw [prod.lift_snd, forgetBase_comp]
  rw [rationalYOneJ, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hb]
  exact EllipticCurveGeom.appTop_j_of_isPullback (j.isPullback.paste_horiz
    (EllObj.isPullback_prodCurveProj B TauCeti.AlgebraicGeometry.UniversalTate.curveGeom))
    (by rw [EllObj.Hom.zero_total_assoc, EllObj.zero_prodCurveProj, Category.assoc])

private theorem diamond_open_j : d.appTop (rationalYOneJ 25) = rationalYOneJ 25 := by
  have hh : prodIso.hom.appTop ≫ prodIso.inv.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id]
    rfl
  have hi : Function.Injective prodIso.hom.appTop := by
    intro x y he
    have hx := ConcreteCategory.congr_hom hh x
    have hy := ConcreteCategory.congr_hom hh y
    simp only [CommRingCat.comp_apply, CommRingCat.id_apply] at hx hy
    rw [← hx, ← hy, he]
  apply hi
  have hcomp : prodIso.hom ≫ d = diamondFamily.hom.base ≫ prodIso.hom := by
    change prodIso.hom ≫ prodIso.inv ≫ diamondFamily.hom.base ≫ prodIso.hom = _
    rw [Iso.hom_inv_id_assoc]
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hcomp,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, productIso_j]
  exact EllipticCurveGeom.appTop_j_of_isPullback diamondFamily.hom.isPullback
    diamondFamily.hom.zero_total

private local instance : Y.Over B := ⟨rationalStructureMap 25⟩

/-- Diamond multiplication by six preserves the modular j-function. -/
theorem diamond6_modularJ : Remark35DiamondQuotient.diamond6 modularJ = modularJ := by
  let : i.IsOver B := ⟨openToNormalizedCurve_comp 25 h25⟩
  let : d.IsOver B := ⟨Remark35DiamondQuotient.openDiamond6_over⟩
  let φ : Remark35DiamondQuotient.F →ₐ[ℚ] Y.functionField :=
    (AlgEquiv.ofRingEquiv (f := i.functionFieldEquiv) (i.functionFieldMap_algebraMap ℚ)).toAlgHom
  let σ : Y.functionField ≃ₐ[ℚ] Y.functionField :=
    AlgEquiv.ofRingEquiv (f := d.functionFieldEquiv) (d.functionFieldMap_algebraMap ℚ)
  let f := Y.fromSpecStalk (genericPoint Y)
  have h := Remark35DiamondQuotient.intertwines_of_generic_classifyingPoint φ σ f
    i.SpecMap_functionFieldMap_fromSpecStalk d.SpecMap_functionFieldMap_fromSpecStalk
  apply φ.injective
  change (φ.comp Remark35DiamondQuotient.diamond6.toAlgHom) modularJ = _
  rw [← h]
  change d.functionFieldMap (i.functionFieldMap modularJ) = i.functionFieldMap modularJ
  rw [inclusion_modularJ]
  have hj := ConcreteCategory.congr_hom (d.germToFunctionField_functionFieldMap ⊤) (rationalYOneJ 25)
  exact hj.trans (congrArg (Y.germToFunctionField ⊤) diamond_open_j)

/-- The modular j-function in the fixed field of the named diamonds. -/
def quotientJ : Remark35DiamondQuotient.DiamondField :=
  ⟨modularJ, (IntermediateField.mem_fixedField_zpowers_iff _ _).mpr diamond6_modularJ⟩

open Remark35DiamondQuotient in
/-- The Laurent Tate cusp on X₁(25) restricts to a rational pole of j in the actual
diamond fixed field. -/
theorem exists_degree_one_cusp :
    ∃ P : Place ℚ F, P.degree = 1 ∧ P.ord modularJ < 0 ∧
      ∃ Q : Place ℚ DiamondField, Q = P.restrict ℚ DiamondField ∧
        Q.degree = 1 ∧ Q.ord quotientJ < 0 := by
  obtain ⟨a, ha, hDVR, hj⟩ := exists_rational_cusp
  let x := a (IsLocalRing.closedPoint ℚ)
  let : IsDiscreteValuationRing (C.presheaf.stalk x) := hDVR
  let P : Place ℚ F := C.toPlace x
  have hP : P.degree = 1 :=
    (Scheme.toPlace_degree_eq_residueDegree C x).trans (residueDegree_eq_one_of_section ha _)
  have hpos : 0 < Module.finrank DiamondField F := by
    by_contra! h
    have e : Module.finrank DiamondField F = 0 := Nat.eq_zero_of_le_zero h
    have hd := degree_dvd_five
    rw [e] at hd
    exact (by decide : ¬ (0 : ℕ) ∣ 5) hd
  let : FiniteDimensional DiamondField F := Module.finite_of_finrank_pos hpos
  have hF : IsFunctionField ℚ DiamondField :=
    (Scheme.IsCurveOver.isFunctionField (k := ℚ) (X := C)).of_isAlgebraic_top
  let Q : Place ℚ DiamondField := P.restrict ℚ DiamondField
  have hQ : Q.degree = 1 :=
    le_antisymm ((P.degree_restrict_le ℚ DiamondField).trans_eq hP)
      (Q.one_le_degree_of_isFunctionField hF)
  have hQj : quotientJ ∉ Q.integers := by
    rw [Place.mem_integers_restrict_iff]
    exact hj
  exact ⟨P, hP, lt_of_not_ge (P.mem_integers_iff_ord_nonneg.not.mp hj),
    Q, rfl, hQ, lt_of_not_ge (Q.mem_integers_iff_ord_nonneg.not.mp hQj)⟩

#print axioms exists_rational_cusp
#print axioms diamond6_modularJ
#print axioms exists_degree_one_cusp

end

end Remark35DiamondCusp
