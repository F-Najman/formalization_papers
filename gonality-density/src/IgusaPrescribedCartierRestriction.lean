import IgusaPrescribedGlobal
import IgusaTameGenusModuliRatio
import IgusaPrescribedSplitPrincipal
import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.PointsDivisor
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Place
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.DivisorPullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes

/-! # Restriction of a principal Cartier divisor to an integral fibre -/

open AlgebraicGeometry CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme

namespace IgusaPrescribedPairing

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- At the generic point of an integral fibre, the reduction of a normalized
principal function is the quotient of the reduced local equations, multiplied
by a unit in the local ring of the fibre. The map on the generic stalk is the
actual pullback to the function field of the fibre. -/
theorem fibre_stalk_residue_eq_unit_mul_quotient
    (i : Y ⟶ X) (z : Y) (g : (X.presheaf.stalk (i (genericPoint Y)))ˣ)
    {A B : CartierDivisor X}
    (hdiv : principalCartierDivisor X
      (Units.map (algebraMap (X.presheaf.stalk (i (genericPoint Y)))
        X.functionField).toMonoidHom g) = A - B)
    {a b : X.presheaf.stalk (i z)} {fa fb : X.functionFieldˣ}
    (hfa : A.IsLocalEquationAt (i z) fa) (hfb : B.IsLocalEquationAt (i z) fb)
    (ha : algebraMap (X.presheaf.stalk (i z)) X.functionField a = fa)
    (hb : algebraMap (X.presheaf.stalk (i z)) X.functionField b = fb)
    (hb₀ : i.stalkMap z b ≠ 0) :
    ∃ v : (Y.presheaf.stalk z)ˣ,
      i.stalkMap (genericPoint Y) (g : X.presheaf.stalk (i (genericPoint Y))) =
        algebraMap (Y.presheaf.stalk z) Y.functionField (v : Y.presheaf.stalk z) *
          (algebraMap (Y.presheaf.stalk z) Y.functionField (i.stalkMap z a) /
            algebraMap (Y.presheaf.stalk z) Y.functionField (i.stalkMap z b)) := by
  let w := Units.map (algebraMap (X.presheaf.stalk (i (genericPoint Y)))
    X.functionField).toMonoidHom g
  have hw : (A - B).IsLocalEquationAt (i z) w :=
    hdiv ▸ CartierDivisor.isLocalEquationAt_principalCartierDivisor (i z) w
  have hquot : (A - B).IsLocalEquationAt (i z) (fa * fb⁻¹) := by
    simpa only [sub_eq_add_neg] using hfa.mul hfb.inv
  obtain ⟨v, hv⟩ := hw.exists_unit_mul_eq hquot
  let hη : genericPoint Y ⤳ z := (genericPoint_spec Y).specializes trivial
  let j := (X.presheaf.stalkSpecializes (i.base.hom.map_specializes hη)).hom
  let e := algebraMap (X.presheaf.stalk (i (genericPoint Y))) X.functionField
  let r := (i.stalkMap (genericPoint Y)).hom
  have heq : (g : X.presheaf.stalk (i (genericPoint Y))) * j b = j ((v : _) * a) := by
    apply IsFractionRing.injective _ X.functionField
    change e (_ * _) = e _
    rw [map_mul, algebraMap_stalkSpecializes, algebraMap_stalkSpecializes, map_mul, ha, hb]
    change (w : X.functionField) * fb =
      algebraMap (X.presheaf.stalk (i z)) X.functionField (v : _) * fa
    rw [← hv, Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc, mul_assoc,
      inv_mul_cancel₀ fb.ne_zero, mul_one]
  have hnat (c : X.presheaf.stalk (i z)) :
      r (j c) = algebraMap (Y.presheaf.stalk z) Y.functionField (i.stalkMap z c) :=
    i.stalkSpecializes_stalkMap_apply _ _ hη c
  have hred := congrArg r heq
  rw [map_mul, hnat, hnat, i.stalkMap z |>.hom.map_mul, map_mul] at hred
  refine ⟨Units.map (i.stalkMap z).hom.toMonoidHom v, ?_⟩
  rw [Units.coe_map, ← mul_div_assoc]
  exact (eq_div_iff ((map_ne_zero_iff _
    (IsFractionRing.injective (Y.presheaf.stalk z) Y.functionField)).mpr hb₀)).mpr hred

private theorem exists_effectiveCartier_stalkEquation
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier) (z : X) :
    ∃ (a : X.presheaf.stalk z) (f : X.functionFieldˣ),
      I.stalkIdeal z = Ideal.span {a} ∧
        hI.toCartierDivisor.IsLocalEquationAt z f ∧
        algebraMap (X.presheaf.stalk z) X.functionField a = f := by
  obtain ⟨U, hz, r, hr, hspan⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI z
  have : Nonempty U.val := ⟨⟨z, hz⟩⟩
  let f := Units.mk0 (X.germToFunctionField U.val r)
    ((map_ne_zero_iff _ (X.germToFunctionField_injective U.val)).mpr hr.isLeftRegular.ne_zero)
  refine ⟨X.presheaf.germ U.val z hz r, f, ?_, ?_, ?_⟩
  · rw [I.stalkIdeal_eq_map U z hz, hspan, Ideal.map_span, Set.image_singleton]
  · exact CartierDivisor.isLocalEquationAt_of_rationalUnitClass_eq
      (hI.toCartierDivisor_restrict U hr.isLeftRegular.ne_zero hspan).symm hz
  · exact X.algebraMap_germ_eq_germToFunctionField hz r

omit [IsIntegral X] [IsIntegral Y] in
/-- A generator remains nonzero in the pulled-back stalk when the ideal
remains effective Cartier. -/
theorem stalkGenerator_image_ne_zero (i : Y ⟶ X) (z : Y)
    {I : X.IdealSheafData} (hI : (I.comap i).IsEffectiveCartier)
    {a : X.presheaf.stalk (i z)} (ha : I.stalkIdeal (i z) = Ideal.span {a}) :
    i.stalkMap z a ≠ 0 := by
  obtain ⟨b, hb, hspan⟩ := hI.exists_stalkIdeal_eq_span_singleton z
  intro h
  rw [Scheme.IdealSheafData.stalkIdeal_comap, ha, Ideal.map_span, Set.image_singleton, h,
    Ideal.span_singleton_zero] at hspan
  exact hb.isLeftRegular.ne_zero (Ideal.span_singleton_eq_bot.mp hspan.symm)

section NoetherianFibre

variable [IsNoetherian Y]

private theorem orderAt_eq_ord_of_stalkEquation
    {D : CartierDivisor Y} (z : CodimensionOnePoint Y) {f : Y.functionFieldˣ}
    (hf : D.IsLocalEquationAt z f) : D.orderAt z = Y.ord (f : Y.functionField) z := by
  obtain ⟨V, hz, hV⟩ := hf
  let : Nonempty V := ⟨⟨z, hz⟩⟩
  rw [← CartierDivisor.coeff_toWeilDivisor]
  exact CartierDivisor.coeff_toWeilDivisor_eq_ord D z hz f hV

/-- The local Cartier order is the order of the image of any generator of its stalk ideal. -/
theorem orderAt_toCartierDivisor_of_stalkGenerator
    (I : Y.IdealSheafData) (hI : I.IsEffectiveCartier) (z : CodimensionOnePoint Y)
    {a : Y.presheaf.stalk z} (ha : I.stalkIdeal z = Ideal.span {a}) :
    hI.toCartierDivisor.orderAt z =
      Y.ord (algebraMap (Y.presheaf.stalk z) Y.functionField a) z := by
  obtain ⟨c, f, hc, hf, he⟩ := exists_effectiveCartier_stalkEquation I hI z
  rw [orderAt_eq_ord_of_stalkEquation z hf, ← he, ord_algebraMap_stalk z.property,
    ord_algebraMap_stalk z.property]
  exact congrArg (fun J : Ideal (Y.presheaf.stalk z) ↦
    ((Module.length (Y.presheaf.stalk z) ((Y.presheaf.stalk z) ⧸ J)).toNat : ℤ))
    (hc.symm.trans ha)

private theorem ord_eq_sub_of_localUnit_quotient (z : CodimensionOnePoint Y)
    (v : (Y.presheaf.stalk z)ˣ) (a b : Y.presheaf.stalk z) (ha : a ≠ 0) (hb : b ≠ 0) :
    Y.ord (algebraMap (Y.presheaf.stalk z) Y.functionField (v : Y.presheaf.stalk z) *
        (algebraMap (Y.presheaf.stalk z) Y.functionField a /
          algebraMap (Y.presheaf.stalk z) Y.functionField b)) z =
      Y.ord (algebraMap (Y.presheaf.stalk z) Y.functionField a) z -
        Y.ord (algebraMap (Y.presheaf.stalk z) Y.functionField b) z := by
  let e := algebraMap (Y.presheaf.stalk z) Y.functionField
  have hne {a : Y.presheaf.stalk z} (ha : a ≠ 0) : e a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ Y.functionField)).mpr ha
  have hv : Y.ord (e v) z = 0 := by
    rw [ord_algebraMap_stalk z.property, Ring.ord_of_isUnit v.isUnit]
    rfl
  change Y.ord (e v * (e a / e b)) z = _
  rw [Y.ord_mul (hne v.ne_zero) (div_ne_zero (hne ha) (hne hb)), hv, zero_add,
    div_eq_mul_inv, Y.ord_mul (hne ha) (inv_ne_zero (hne hb)), Y.ord_inv, sub_eq_add_neg]

/-- If the two effective Cartier ideals remain effective on an integral normal
Noetherian fibre, the residue of the normalized rational function has
principal Cartier divisor equal to the difference of the two pulled-back
divisors. Only the equality of Cartier divisors on the total space and
effectivity after pullback are needed. -/
theorem principalCartierDivisor_fibre_restriction
    [IsNormalScheme Y] (i : Y ⟶ X) (I J : X.IdealSheafData)
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hIy : (I.comap i).IsEffectiveCartier) (hJy : (J.comap i).IsEffectiveCartier)
    (g : (X.presheaf.stalk (i (genericPoint Y)))ˣ)
    (hdiv : principalCartierDivisor X
      (Units.map (algebraMap (X.presheaf.stalk (i (genericPoint Y)))
        X.functionField).toMonoidHom g) = hI.toCartierDivisor - hJ.toCartierDivisor) :
    principalCartierDivisor Y (Units.map (i.stalkMap (genericPoint Y)).hom.toMonoidHom g) =
      hIy.toCartierDivisor - hJy.toCartierDivisor := by
  let gY := Units.map (i.stalkMap (genericPoint Y)).hom.toMonoidHom g
  apply CartierDivisor.toWeilDivisor_injective
  apply WeilDivisor.ext
  intro z
  obtain ⟨a, fa, hagen, hfa, ha⟩ := exists_effectiveCartier_stalkEquation I hI (i z)
  obtain ⟨b, fb, hbgen, hfb, hb⟩ := exists_effectiveCartier_stalkEquation J hJ (i z)
  have har := stalkGenerator_image_ne_zero i z hIy hagen
  have hbr := stalkGenerator_image_ne_zero i z hJy hbgen
  obtain ⟨v, hv⟩ := fibre_stalk_residue_eq_unit_mul_quotient i z g hdiv hfa hfb ha hb hbr
  have haY : (I.comap i).stalkIdeal z = Ideal.span {i.stalkMap z a} := by
    rw [Scheme.IdealSheafData.stalkIdeal_comap, hagen, Ideal.map_span, Set.image_singleton]
  have hbY : (J.comap i).stalkIdeal z = Ideal.span {i.stalkMap z b} := by
    rw [Scheme.IdealSheafData.stalkIdeal_comap, hbgen, Ideal.map_span, Set.image_singleton]
  simp only [CartierDivisor.coeff_toWeilDivisor, CartierDivisor.orderAt_sub]
  rw [orderAt_eq_ord_of_stalkEquation z
      (CartierDivisor.isLocalEquationAt_principalCartierDivisor z gY),
    orderAt_toCartierDivisor_of_stalkGenerator (I.comap i) hIy z haY,
    orderAt_toCartierDivisor_of_stalkGenerator (J.comap i) hJy z hbY]
  change Y.ord (i.stalkMap (genericPoint Y) (g : _)) z = _
  rw [hv]
  exact ord_eq_sub_of_localUnit_quotient z v _ _ har hbr

end NoetherianFibre

section SectionDivisors

open MonoidalCategory MonObj

variable {S S' : Scheme.{u}} {E : EllipticCurveGeom S} {E' : EllipticCurveGeom S'}
    [IsIntegral E.carrier] [IsIntegral E'.carrier] [IsNoetherian E'.carrier]
    [IsNormalScheme E'.carrier]

/-- The normalized rational function specializes to the expected difference
of the reduced divisors of two finite families of elliptic-curve sections. -/
theorem principalCartierDivisor_pointsDivisor_fibre_restriction
    {i : E'.carrier ⟶ E.carrier} {f : S' ⟶ S}
    (hi : IsPullback i E'.structureMap E.structureMap f)
    (hzero : E'.zero ≫ i = f ≫ E.zero)
    {A B : Type*} [Fintype A] [Fintype B]
    (x : A → (𝟙_ (Over S) ⟶ Over.mk E.structureMap))
    (y : B → (𝟙_ (Over S) ⟶ Over.mk E.structureMap))
    (g : (E.carrier.presheaf.stalk (i (genericPoint E'.carrier)))ˣ)
    (hdiv : principalCartierDivisor E.carrier
      (Units.map (algebraMap (E.carrier.presheaf.stalk (i (genericPoint E'.carrier)))
        E.carrier.functionField).toMonoidHom g) =
      (E.isRelativeEffectiveCartier_pointsDivisor x).isEffectiveCartier.toCartierDivisor -
        (E.isRelativeEffectiveCartier_pointsDivisor y).isEffectiveCartier.toCartierDivisor) :
    principalCartierDivisor E'.carrier
      (Units.map (i.stalkMap (genericPoint E'.carrier)).hom.toMonoidHom g) =
      (E'.isRelativeEffectiveCartier_pointsDivisor
        (EllipticCurveGeom.pointsPullback hi hzero ∘ x)).isEffectiveCartier.toCartierDivisor -
      (E'.isRelativeEffectiveCartier_pointsDivisor
        (EllipticCurveGeom.pointsPullback hi hzero ∘ y)).isEffectiveCartier.toCartierDivisor := by
  let hx := E.isRelativeEffectiveCartier_pointsDivisor x
  let hy := E.isRelativeEffectiveCartier_pointsDivisor y
  let hxi := (hx.comap_of_isPullback hi).isEffectiveCartier
  let hyi := (hy.comap_of_isPullback hi).isEffectiveCartier
  refine (principalCartierDivisor_fibre_restriction i _ _ hx.isEffectiveCartier hy.isEffectiveCartier
    hxi hyi g hdiv).trans (congrArg₂ (· - ·) ?_ ?_)
  · exact (hxi.toCartierDivisor_eq_iff _).mpr
      (EllipticCurveGeom.pointsDivisor_pointsPullback hi hzero x).symm
  · exact (hyi.toCartierDivisor_eq_iff _).mpr
      (EllipticCurveGeom.pointsDivisor_pointsPullback hi hzero y).symm

end SectionDivisors

section PointPlaces

open IsLocalRing WeierstrassCurve

attribute [local instance high] Scheme.functionFieldBaseAlgebra

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

set_option maxHeartbeats 1200000 in
/-- The projective point of a rational affine section and the point place
of its affine equation give the same valuation of the function field. -/
theorem projModel_affine_section_pointPlace {x y : K} (h : W.toAffine.Equation x y) :
    ∃ z : CodimensionOnePoint W.projModel,
      (z : W.projModel) = W.projModelAffinePoint h (closedPoint K) ∧
      W.projModelCodimensionOnePointEquivPlace z =
        Place.ofPrime K W.toAffine.FunctionField (Affine.CoordinateRing.pointPlace h) := by
  let c := W.projModelFunctionFieldEquiv
  let e := Place.equivOfRingEquiv (RingEquiv.refl K) c
    W.projModelFunctionFieldEquiv_algebraMap
  let P := Place.ofPrime K W.toAffine.FunctionField (Affine.CoordinateRing.pointPlace h)
  let Q := e.symm P
  let R := Q.integers
  let j := algebraMap R W.projModel.functionField
  let f := c.toRingHom.comp j
  have hf : Function.Injective f := c.injective.comp
    (show Function.Injective j from Subtype.val_injective)
  have hfc : f.comp (algebraMap K R) = algebraMap K W.toAffine.FunctionField := by
    ext a
    change c (algebraMap R W.projModel.functionField (algebraMap K R a)) = _
    rw [← IsScalarTower.algebraMap_apply]
    exact W.projModelFunctionFieldEquiv_algebraMap a
  let ax : R := ⟨c.symm (Affine.genericX W.toAffine), by
    rw [Place.mem_integers_iff]
    change (e.symm P).valuation _ ≤ 1
    rw [Place.valuation_equivOfRingEquiv_symm, RingEquiv.apply_symm_apply,
      Affine.genericX_def]
    exact P.mem_integers_iff.mp (Place.algebraMap_mem_integers_ofPrime _ _ _ _)⟩
  let ay : R := ⟨c.symm (Affine.genericY W.toAffine), by
    rw [Place.mem_integers_iff]
    change (e.symm P).valuation _ ≤ 1
    rw [Place.valuation_equivOfRingEquiv_symm, RingEquiv.apply_symm_apply,
      Affine.genericY_def]
    exact P.mem_integers_iff.mp (Place.algebraMap_mem_integers_ofPrime _ _ _ _)⟩
  have hfax : f ax = Affine.genericX W.toAffine := c.apply_symm_apply _
  have hfay : f ay = Affine.genericY W.toAffine := c.apply_symm_apply _
  have hcoords : f ∘ ![ax, ay, 1] = ![Affine.genericX W.toAffine, Affine.genericY W.toAffine, 1] := by
    ext i
    fin_cases i <;> simp [hfax, hfay]
  have hP : (W.toProjective.map (algebraMap K R)).Equation ![ax, ay, 1] := by
    apply ((W.toProjective.map (algebraMap K R)).map_equation (f := f) hf _).mp
    change ((W.map (algebraMap K R)).map f).toProjective.Equation (f ∘ ![ax, ay, 1])
    rw [WeierstrassCurve.map_map, hfc, hcoords]
    exact (Projective.equation_some _ _).mpr (W.toAffine.equation_genericX_genericY)
  let l := W.projModelPoint (algebraMap K R) hP (i := 2) (by simp)
  have hlK : Spec.map (CommRingCat.ofHom j) ≫ l =
      W.projModel.fromSpecStalk (genericPoint W.projModel) := by
    let d := Spec.map c.toCommRingCatIso.hom
    apply (cancel_epi d).mp
    change Spec.map (CommRingCat.ofHom c.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom j) ≫ l) =
      Spec.map (CommRingCat.ofHom c.toRingHom) ≫
        W.projModel.fromSpecStalk (genericPoint W.projModel)
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have heq : c.toRingHom =
        (W.projModelFunctionFieldEquiv : W.projModel.functionField →+*
          W.toAffine.FunctionField) := rfl
    rw [heq, W.SpecMap_projModelFunctionFieldEquiv_fromSpecStalk]
    change Spec.map (CommRingCat.ofHom f) ≫ l = _
    dsimp only [l]
    rw [W.SpecMap_projModelPoint]
    exact (projModelPoint_eq_projModelPoint_iff_of_apply_eq (W := W) (by simp)).mpr
      ⟨hfc, hcoords⟩
  obtain ⟨z, hz, hzQ⟩ := CodimensionOnePoint.exists_toPlace_eq_of_lift Fact.out Q l hlK
  refine ⟨z, hz.trans ?_, ?_⟩
  · let ρ := residue R
    have hrx : ρ ax = ρ (algebraMap K R x) := by
      rw [← sub_eq_zero, ← map_sub]
      apply Q.residue_eq_zero_iff_valuation_lt_one.mpr
      change (e.symm P).valuation _ < 1
      rw [Place.valuation_equivOfRingEquiv_symm]
      change P.valuation (f (ax - algebraMap K R x)) < 1
      rw [map_sub, hfax, ← RingHom.comp_apply, hfc]
      exact W.toAffine.valuation_pointPlace_genericX_sub_lt_one h
    have hry : ρ ay = ρ (algebraMap K R y) := by
      rw [← sub_eq_zero, ← map_sub]
      apply Q.residue_eq_zero_iff_valuation_lt_one.mpr
      change (e.symm P).valuation _ < 1
      rw [Place.valuation_equivOfRingEquiv_symm]
      change P.valuation (f (ay - algebraMap K R y)) < 1
      rw [map_sub, hfay, ← RingHom.comp_apply, hfc]
      exact W.toAffine.valuation_pointPlace_genericY_sub_lt_one h
    have hred : Spec.map (CommRingCat.ofHom ρ) ≫ l =
        Spec.map (CommRingCat.ofHom (ρ.comp (algebraMap K R))) ≫ W.projModelAffinePoint h := by
      dsimp only [l]
      rw [W.projModelAffinePoint_def, W.SpecMap_projModelPoint, W.SpecMap_projModelPoint]
      apply (projModelPoint_eq_projModelPoint_iff_of_apply_eq (W := W) (by simp)).mpr
      refine ⟨by simp, ?_⟩
      ext k
      fin_cases k <;> simp [hrx, hry]
    have hc := congrArg (fun m : Spec (.of Q.ResidueField) ⟶ W.projModel ↦
      m (closedPoint Q.ResidueField)) hred
    have hcR : Spec.map (CommRingCat.ofHom ρ) (closedPoint Q.ResidueField) = closedPoint R := by
      change PrimeSpectrum.comap ρ (closedPoint Q.ResidueField) = closedPoint R
      let : IsLocalHom ρ := inferInstanceAs (IsLocalHom (residue R))
      exact IsLocalRing.comap_closedPoint ρ
    have hcK : Spec.map (CommRingCat.ofHom (ρ.comp (algebraMap K R)))
        (closedPoint Q.ResidueField) = closedPoint K := Subsingleton.elim _ _
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hc
    exact (congrArg (fun z : Spec (.of R) ↦ l z) hcR).symm.trans
      (hc.trans (congrArg (fun z : Spec (.of K) ↦ W.projModelAffinePoint h z) hcK))
  · rw [W.projModelCodimensionOnePointEquivPlace_apply, hzQ]
    exact e.apply_symm_apply P

/-- Reindex the Weil divisor of a projective-model Cartier divisor along the
native equivalence with the places of the affine equation. -/
def projModelCartierToAffineDivisor : CartierDivisor W.projModel →+ Divisor K W.toAffine.FunctionField :=
  (Finsupp.domCongr W.projModelCodimensionOnePointEquivPlace).toAddMonoidHom.comp
    CartierDivisor.toWeilDivisorHom

/-- The affine place divisor determines a Cartier divisor of the smooth
projective Weierstrass model uniquely. -/
theorem projModelCartierToAffineDivisor_injective :
    Function.Injective (projModelCartierToAffineDivisor W) := by
  have : Smooth (W.projModel ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have (x : W.projModel) : IsRegularLocalRing (W.projModel.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth (W.projModel ↘ Spec (.of K)) x
  have (x : W.projModel) : UniqueFactorizationMonoid (W.projModel.presheaf.stalk x) :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (by
      rw [ringKrullDim_stalk_eq_coheight]
      exact WithBot.coe_le_coe.mpr ((Fact.out : ∀ x : W.projModel, Order.coheight x ≤ 1) x |>.trans
        (by decide)))
  let : IsNormalScheme W.projModel := IsNormalScheme.of_uniqueFactorizationMonoid_stalk
  exact (Finsupp.domCongr W.projModelCodimensionOnePointEquivPlace).injective.comp
    CartierDivisor.toWeilDivisor_injective

/-- Principal Cartier divisors transport to the actual principal divisors
of the affine function field. -/
theorem projModelCartierToAffineDivisor_principal (g : W.projModel.functionFieldˣ) :
    projModelCartierToAffineDivisor W (principalCartierDivisor W.projModel g) =
      Divisor.principal W.toAffine.isFunctionField
        (Units.map W.projModelFunctionFieldEquiv.toRingHom.toMonoidHom g) := by
  let e := Place.equivOfRingEquiv (RingEquiv.refl K) W.projModelFunctionFieldEquiv
    W.projModelFunctionFieldEquiv_algebraMap
  have he : Finsupp.domCongr W.projModelCodimensionOnePointEquivPlace =
      (SchemeWeilDivisor.equivFunctionFieldDivisor (valuativeCriterionExistence_projModel W)
        Fact.out).trans (Finsupp.domCongr e) := (Finsupp.domCongr_trans _ _).symm
  change Finsupp.domCongr W.projModelCodimensionOnePointEquivPlace
    (principalCartierDivisor W.projModel g).toWeilDivisor = _
  have hdiv := CartierDivisor.toWeilDivisor_principalCartierDivisor (Additive.ofMul g)
  simp only [toMul_ofMul] at hdiv
  rw [hdiv, he, AddEquiv.trans_apply, SchemeWeilDivisor.equivFunctionFieldDivisor_principalDivisor
      (hF := W.isFunctionField_functionField_projModel)]
  exact Divisor.domCongr_equivOfRingEquiv_principal (RingEquiv.refl K)
    W.projModelFunctionFieldEquiv W.projModelFunctionFieldEquiv_algebraMap
    W.isFunctionField_functionField_projModel W.toAffine.isFunctionField g

private theorem projModel_pointPlace_of_section (P : W.toAffine.Point) :
    ∃ z : CodimensionOnePoint W.projModel,
      (z : W.projModel) = (W.projModelPointsEquiv.symm P).val (closedPoint K) ∧
      W.projModelCodimensionOnePointEquivPlace z = (Affine.pointEquivDegreeOnePlace W.toAffine P).val := by
  cases P with
  | zero =>
    have h : (W.projModelPointsEquiv.symm (0 : W.toAffine.Point)).val = W.projModelZero :=
      congrArg Subtype.val ((W.projModelPointsEquiv.symm_apply_eq).mpr
        (W.projModelPointsEquiv_projModelZero).symm)
    refine ⟨W.projModelZeroPoint, ?_, ?_⟩
    · exact congrArg (fun s : Spec (.of K) ⟶ W.projModel ↦ s (closedPoint K)) h.symm
    · rw [W.projModelCodimensionOnePointEquivPlace_projModelZeroPoint]
      exact (Affine.coe_pointEquivDegreeOnePlace_zero W.toAffine).symm
  | some x y h =>
    let s := W.projModelAffinePoint h.left
    have hs : s ≫ W.projModelOver = 𝟙 _ := W.projModelAffinePoint_projModelOver h.left
    have he : W.projModelPointsEquiv ⟨s, hs⟩ = .some x y h := by
      change W.projModelPointsEquiv
        ⟨W.projModelPoint (RingHom.id K) (P := ![x, y, 1])
          ((Projective.equation_some ..).mpr h.left) (i := 2) (by simp), by simp⟩ = _
      rw [W.projModelPointsEquiv_projModelPoint,
        Projective.Point.toAffine_some ((Projective.nonsingular_some ..).mpr h)]
    have hm : (W.projModelPointsEquiv.symm (.some x y h)).val = s :=
      congrArg Subtype.val ((W.projModelPointsEquiv.symm_apply_eq).mpr he.symm)
    obtain ⟨z, hz, hP⟩ := projModel_affine_section_pointPlace W h.left
    refine ⟨z, hz.trans (congrArg (fun v : Spec (.of K) ⟶ W.projModel ↦
      v (closedPoint K)) hm.symm), ?_⟩
    rw [hP, Affine.coe_pointEquivDegreeOnePlace_some]

/-- The Cartier divisor of the actual projective section associated with an affine
point maps to the divisor of the place used by the affine group law. -/
theorem projModelCartierToAffineDivisor_of_section (P : W.toAffine.Point)
    (hP : (W.projModelPointsEquiv.symm P).val.ker.IsEffectiveCartier) :
    projModelCartierToAffineDivisor W hP.toCartierDivisor =
      WeilDivisor.ofPoint (Affine.pointEquivDegreeOnePlace W.toAffine P).val := by
  obtain ⟨z, hz, hzp⟩ := projModel_pointPlace_of_section W P
  let s := (W.projModelPointsEquiv.symm P).val
  let Z : TopologicalSpace.Closeds W.projModel := ⟨closure {(z : W.projModel)}, isClosed_closure⟩
  have hrange : Set.range s = {(z : W.projModel)} := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      rw [Subsingleton.elim a (closedPoint K)]
      exact Set.mem_singleton_iff.mpr hz.symm
    · rintro (rfl : x = (z : W.projModel))
      exact ⟨closedPoint K, hz.symm⟩
  have hsupp : s.ker.support = Z := by
    apply SetLike.coe_injective
    rw [Scheme.Hom.support_ker, hrange]
    rfl
  have hker : s.ker = Scheme.IdealSheafData.vanishingIdeal Z := by
    refine le_antisymm ?_ (Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset s ?_)
    · rw [← hsupp, Scheme.IdealSheafData.vanishingIdeal_support]
      exact s.ker.le_radical
    · rw [hrange]
      exact subset_closure
  let : Smooth (W.projModel ↘ Spec (.of K)) :=
    SmoothOfRelativeDimension.smooth 1 _
  let (x : W.projModel) : IsRegularLocalRing (W.projModel.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth (W.projModel ↘ Spec (.of K)) x
  let (x : W.projModel) : UniqueFactorizationMonoid (W.projModel.presheaf.stalk x) :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (by
      rw [ringKrullDim_stalk_eq_coheight]
      exact WithBot.coe_le_coe.mpr ((Fact.out : ∀ x : W.projModel, Order.coheight x ≤ 1) x |>.trans
        (by decide)))
  let hzC := Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton z.property
  have hC : hP.toCartierDivisor = hzC.toCartierDivisor :=
    (hP.toCartierDivisor_eq_iff hzC).mpr hker
  change Finsupp.domCongr W.projModelCodimensionOnePointEquivPlace hP.toCartierDivisor.toWeilDivisor = _
  rw [hC, toWeilDivisor_toCartierDivisor_vanishingIdeal_closure_singleton,
    WeilDivisor.ofPoint, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.mapDomain_single, hzp, ← WeilDivisor.ofPoint]

/-- Each rational point of the smooth projective Weierstrass curve cuts out
an effective Cartier divisor. -/
theorem projModelPointSection_isEffectiveCartier (P : W.toAffine.Point) :
    (W.projModelPointsEquiv.symm P).val.ker.IsEffectiveCartier := by
  let s := W.projModelPointsEquiv.symm P
  exact (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (f := W.projModel ↘ Spec (.of K)) s.val (by
      rw [over_projModel]
      exact s.property)).isEffectiveCartier

/-- The projective Cartier divisor of a finite product of section ideals gives
the sum of the corresponding affine function-field point divisors. -/
theorem projModelCartierToAffineDivisor_of_sectionProduct
    {ι : Type*} (T : Finset ι) (P : ι → W.toAffine.Point)
    (hP : ∀ i ∈ T, (W.projModelPointsEquiv.symm (P i)).val.ker.IsEffectiveCartier) :
    projModelCartierToAffineDivisor W (TauCeti.isEffectiveCartier_prod hP).toCartierDivisor =
      ∑ i ∈ T, WeilDivisor.ofPoint (Affine.pointEquivDegreeOnePlace W.toAffine (P i)).val := by
  rw [Scheme.IdealSheafData.IsEffectiveCartier.toCartierDivisor_prod T hP, map_sum]
  simp only [projModelCartierToAffineDivisor_of_section]
  exact T.sum_attach (fun i ↦ WeilDivisor.ofPoint (Affine.pointEquivDegreeOnePlace W.toAffine (P i)).val)

variable [IsSepClosed K] [DecidableEq K]

open Isogeny

/-- For split prime-to-characteristic torsion, the difference between the
translated section family and the kernel section family is the actual
function-field divisor defining the Weil pairing. -/
theorem projModelCartierToAffineDivisor_weilPairing_sections
    {n : ℤ} (hn : (n : K) ≠ 0) {Q R : W.toAffine.Point} (hR : n • R = Q)
    (T : Finset W.toAffine.Point)
    (hT : ∀ P : W.toAffine.Point, P ∈ T ↔ n • P = 0)
    (hA : ∀ P ∈ T, (W.projModelPointsEquiv.symm (R + P)).val.ker.IsEffectiveCartier)
    (hB : ∀ P ∈ T, (W.projModelPointsEquiv.symm P).val.ker.IsEffectiveCartier) :
    projModelCartierToAffineDivisor W
      ((TauCeti.isEffectiveCartier_prod hA).toCartierDivisor -
        (TauCeti.isEffectiveCartier_prod hB).toCartierDivisor) =
      weilPairingDivisor W (psiFunctionField_ne_zero W hn) Q := by
  classical
  rw [map_sub, projModelCartierToAffineDivisor_of_sectionProduct W T (R + ·) hA,
    projModelCartierToAffineDivisor_of_sectionProduct W T id hB, ← Finset.sum_sub_distrib,
    weilPairingDivisor_eq_sum W hn hR]
  congr 1
  ext P
  rw [hT, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

end PointPlaces

section MarkedDivisors

open Opposite MonoidalCategory MonObj ModuliProblem

/-- Kernel sections indexed by the standard coordinates of a genuine full marking. -/
abbrev markedWeilKernelSection
    {R K : Type} [CommRing R] [Field K] (W : WeierstrassCurve R) [W.IsElliptic]
    (b : Spec (.of R) ⟶ Spec (.of K)) {N : ℕ} [NeZero N]
    (α : (gamma (Spec (.of K)) N).obj (op (EllObj.mk _ b W.toEllipticCurveGeom)))
    (v : ZMod N × ZMod N) :
    𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap :=
  (gammaEquiv (EllObj.mk _ b W.toEllipticCurveGeom) α).val (.ofAdd v)

/-- Translate the marked kernel by a selected point of a genuine level-(N^2) marking. -/
abbrev markedWeilTranslateSection
    {R K : Type} [CommRing R] [Field K] (W : WeierstrassCurve R) [W.IsElliptic]
    (b : Spec (.of R) ⟶ Spec (.of K)) {N : ℕ} [NeZero N]
    (α : (gamma (Spec (.of K)) N).obj (op (EllObj.mk _ b W.toEllipticCurveGeom)))
    (β : (gamma (Spec (.of K)) (N * N)).obj (op (EllObj.mk _ b W.toEllipticCurveGeom)))
    (r : ZMod (N * N) × ZMod (N * N)) (v : ZMod N × ZMod N) :
    𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap :=
  markedWeilKernelSection W b β r * markedWeilKernelSection W b α v

variable {R K L : Type} [CommRing R] [Field K] [CommRing L]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (b : Spec (.of R) ⟶ Spec (.of K)) {N : ℕ} [NeZero N]
variable (α : (gamma (Spec (.of K)) N).obj (op (EllObj.mk _ b W.toEllipticCurveGeom)))
variable (β : (gamma (Spec (.of K)) (N * N)).obj (op (EllObj.mk _ b W.toEllipticCurveGeom)))
variable (r : ZMod (N * N) × ZMod (N * N))

/-- The scheme ideals of the marked kernel and translated families commute
with coefficient change, including the fraction and residue maps of a trait. -/
theorem markedWeilSectionIdeals_comap (φ : R →+* L) :
    let b' := Spec.map (CommRingCat.ofHom φ) ≫ b
    let α' := localMarkBaseChange W b α φ
    let β' := localMarkBaseChange W b β φ
    (W.toEllipticCurveGeom.pointsDivisor (markedWeilKernelSection W b α)).comap
        (W.projModelBaseChange φ) =
      (W.map φ).toEllipticCurveGeom.pointsDivisor (markedWeilKernelSection (W.map φ) b' α') ∧
    (W.toEllipticCurveGeom.pointsDivisor (markedWeilTranslateSection W b α β r)).comap
        (W.projModelBaseChange φ) =
      (W.map φ).toEllipticCurveGeom.pointsDivisor (markedWeilTranslateSection (W.map φ) b' α' β' r) := by
  dsimp only
  let f := localWeierstrassBaseChange W b φ
  have hf : f.total = W.projModelBaseChange φ := by
    simp [f, localWeierstrassBaseChange, WeierstrassCurve.toEllipticCurveGeomIso,
      WeierstrassCurve.toEllipticCurveGeom]
  have hp : ∀ (m : ℕ) [NeZero m]
      (mark : (gamma (Spec (.of K)) m).obj (op (EllObj.mk _ b W.toEllipticCurveGeom)))
      (v : ZMod m × ZMod m),
      EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
        (markedWeilKernelSection W b mark v) =
      markedWeilKernelSection (W.map φ) (Spec.map (CommRingCat.ofHom φ) ≫ b)
        (localMarkBaseChange W b mark φ) v := by
    intro m _ mark v
    symm
    change (gammaEquiv _ ((gamma (Spec (.of K)) m).map f.op mark)).val (.ofAdd v) = _
    rw [gammaEquiv_map, MonoidHom.comp_apply]
  constructor
  · rw [← hf, ← EllipticCurveGeom.pointsDivisor_pointsPullback f.isPullback f.zero_total]
    congr 1
  · rw [← hf, ← EllipticCurveGeom.pointsDivisor_pointsPullback f.isPullback f.zero_total]
    congr 1
    funext v
    change EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
      (markedWeilKernelSection W b β r * markedWeilKernelSection W b α v) = _
    rw [map_mul, hp (N * N) β, hp N α]

end MarkedDivisors

#print axioms markedWeilSectionIdeals_comap

section MarkedFieldDivisor

open Opposite MonoidalCategory MonObj ModuliProblem Isogeny WeierstrassCurve
open IgusaTameGenus IgusaTameCuspInertia

attribute [local instance] Classical.decEq

variable {F K : Type} [Field F] [Field K]
variable (V : WeierstrassCurve F) [V.IsElliptic]

/-- A sum of actual elliptic-curve sections over a field gives the sum of
the corresponding affine function-field point divisors. -/
theorem projModelCartierToAffineDivisor_pointsDivisor {A : Type*} [Fintype A]
    (x : A → (𝟙_ (Over (Spec (.of F))) ⟶ Over.mk V.toEllipticCurveGeom.structureMap)) :
    projModelCartierToAffineDivisor V
      (V.toEllipticCurveGeom.isRelativeEffectiveCartier_pointsDivisor x).isEffectiveCartier.toCartierDivisor =
      ∑ a, WeilDivisor.ofPoint (Affine.pointEquivDegreeOnePlace V.toAffine
        (V.toEllipticCurveGeomPointsMulEquiv (x a)).toAdd).val := by
  let P (a : A) := (V.toEllipticCurveGeomPointsMulEquiv (x a)).toAdd
  have hp (a : A) : (x a).left = (V.projModelPointsEquiv.symm (P a)).val := by
    have H := V.toEllipticCurveGeomPointsMulEquiv_symm_apply_left
      (V.toEllipticCurveGeomPointsMulEquiv (x a))
    rw [MulEquiv.symm_apply_apply] at H
    simpa [P, WeierstrassCurve.toEllipticCurveGeomIso, WeierstrassCurve.toEllipticCurveGeom] using H
  let hI := (V.toEllipticCurveGeom.isRelativeEffectiveCartier_pointsDivisor x).isEffectiveCartier
  let hJ := TauCeti.isEffectiveCartier_prod (s := (Finset.univ : Finset A))
    (fun a _ ↦ projModelPointSection_isEffectiveCartier V (P a))
  have hC : hI.toCartierDivisor = hJ.toCartierDivisor :=
    (hI.toCartierDivisor_eq_iff hJ).mpr <| by
      rw [EllipticCurveGeom.pointsDivisor_def]
      exact Finset.prod_congr rfl fun a _ ↦ congrArg Scheme.Hom.ker (hp a)
  change projModelCartierToAffineDivisor V hI.toCartierDivisor = _
  rw [hC]
  exact projModelCartierToAffineDivisor_of_sectionProduct V Finset.univ P
    (fun a _ ↦ projModelPointSection_isEffectiveCartier V (P a))

variable (b : Spec (.of F) ⟶ Spec (.of K)) {N : ℕ} [NeZero N]
variable (α : (gamma (Spec (.of K)) N).obj (op (fieldModel V b)))
variable (β : (gamma (Spec (.of K)) (N * N)).obj (op (fieldModel V b)))

/-- On either field fibre with invertible level, the marked section products
give the split affine divisor of the selected square-level point. -/
theorem projModelCartierToAffineDivisor_markedWeil_ideals
    (r : ZMod (N * N) × ZMod (N * N)) (hn : (N : F) ≠ 0) :
    projModelCartierToAffineDivisor V
      ((V.toEllipticCurveGeom.isRelativeEffectiveCartier_pointsDivisor
        (markedWeilTranslateSection V b α β r)).isEffectiveCartier.toCartierDivisor -
       (V.toEllipticCurveGeom.isRelativeEffectiveCartier_pointsDivisor
        (markedWeilKernelSection V b α)).isEffectiveCartier.toCartierDivisor) =
      splitWeilDivisor V (n := (N : ℤ)) (by exact_mod_cast hn) (basisPoint β r) := by
  let E := V.toEllipticCurveGeom
  let e := V.toEllipticCurveGeomPointsMulEquiv
  let a : ZMod N × ZMod N → V.toAffine.Point := basisPoint α
  let R := basisPoint β r
  let Φ := (gammaEquiv (fieldModel V b) α).val
  have hΦ := (gammaEquiv (fieldModel V b) α).property
  have hrange := hΦ.range_eq_ker
  have hker (P : 𝟙_ (Over (Spec (.of F))) ⟶ Over.mk E.structureMap) :
      P ∈ (IsMonHom.monoidHom (E.mulBy N) _).ker ↔ (N : ℤ) • (e P).toAdd = 0 := by
    rw [MonoidHom.mem_ker, IsMonHom.monoidHom_apply, E.comp_mulBy]
    calc
      P ^ (N : ℤ) = 1 ↔ e (P ^ (N : ℤ)) = e 1 := e.injective.eq_iff.symm
      _ ↔ _ := by
        rw [map_zpow, map_one]
        exact Multiplicative.ofAdd.injective.eq_iff
  have hT (P : V.toAffine.Point) : (∃ v, a v = P) ↔ (N : ℤ) • P = 0 := by
    let P' := e.symm (Multiplicative.ofAdd P)
    have hP' : (e P').toAdd = P := by
      change (e (e.symm (Multiplicative.ofAdd P))).toAdd = P
      rw [MulEquiv.apply_symm_apply]
      rfl
    have hiff (v : ZMod N × ZMod N) : a v = P ↔ Φ (Multiplicative.ofAdd v) = P' := by
      change (e (Φ (Multiplicative.ofAdd v))).toAdd = P ↔ _
      rw [← hP']
      exact (e.injective.eq_iff).symm.trans (Multiplicative.toAdd.injective.eq_iff).symm |>.symm
    have hex : (∃ v, a v = P) ↔ P' ∈ Φ.range := by
      rw [MonoidHom.mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨v, hv⟩
        exact ⟨.ofAdd v, (hiff v).mp hv⟩
      · rintro ⟨v, hv⟩
        exact ⟨v.toAdd, (hiff v.toAdd).mpr hv⟩
    exact hex.trans (by rw [hrange, hker, hP'])
  let t : ZMod N × ZMod N ↪ V.toAffine.Point := ⟨a, basisPoint_injective hn α⟩
  let T := Finset.univ.map t
  have htranslate (v : ZMod N × ZMod N) :
      (e (markedWeilTranslateSection V b α β r v)).toAdd = R + a v := by
    change (e (markedWeilKernelSection V b β r * markedWeilKernelSection V b α v)).toAdd = _
    rw [map_mul]
    rfl
  rw [map_sub, projModelCartierToAffineDivisor_pointsDivisor,
    projModelCartierToAffineDivisor_pointsDivisor]
  change ((∑ v, WeilDivisor.ofPoint (Affine.pointEquivDegreeOnePlace V.toAffine
    (e (markedWeilTranslateSection V b α β r v)).toAdd).val) -
    ∑ v, WeilDivisor.ofPoint (Affine.pointEquivDegreeOnePlace V.toAffine (a v)).val) = _
  simp only [htranslate]
  rw [← Finset.sum_sub_distrib, splitWeilDivisor, splitWeilDivisorOnPoints, map_sum]
  simp only [map_sub, WeilDivisor.pushforward_ofPoint]
  have hsets : splitTorsionPoints V (n := (N : ℤ)) (by exact_mod_cast hn) = T := by
    ext P
    rw [mem_splitTorsionPoints, Finset.mem_map]
    simpa only [Finset.mem_univ, true_and, t, Function.Embedding.coeFn_mk] using (hT P).symm
  rw [hsets, Finset.sum_map]
  rfl

end MarkedFieldDivisor

#print axioms projModelCartierToAffineDivisor_markedWeil_ideals

#print axioms projModelCartierToAffineDivisor_injective
#print axioms projModel_affine_section_pointPlace
#print axioms projModelCartierToAffineDivisor_principal
#print axioms projModelCartierToAffineDivisor_of_section
#print axioms projModelCartierToAffineDivisor_weilPairing_sections

#print axioms principalCartierDivisor_pointsDivisor_fibre_restriction

#print axioms principalCartierDivisor_fibre_restriction

#print axioms fibre_stalk_residue_eq_unit_mul_quotient

end
end IgusaPrescribedPairing
