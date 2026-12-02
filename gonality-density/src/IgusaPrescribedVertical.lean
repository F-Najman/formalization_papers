import IgusaPrescribedCartierRestriction
import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.SpecialFiber.Components
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-! # Recovering a normalized Cartier divisor from the generic fibre -/
open AlgebraicGeometry CategoryTheory IsLocalRing Order TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
namespace IgusaPrescribedPairing
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u

variable {R : Type u} [CommRing R] [IsLocalRing R] [Ring.DimensionLEOne R]
    {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormalScheme X]
    (b : X ⟶ Spec (.of R)) [IrreducibleSpace (specialFiber R b).left]
    (hη : b (genericPoint X) ≠ closedPoint R)

include hη in
omit [IsNormalScheme X] in
/-- An integral special fibre of a dominant normal model over a DVR has a
single vertical codimension-one point, the image of its generic point. -/
theorem exists_unique_vertical_codimensionOne :
    ∃ v : CodimensionOnePoint X, (v : X) = specialFiberι R b (genericPoint (specialFiber R b).left) ∧
      ∀ w : CodimensionOnePoint X, b w = closedPoint R ↔ w = v := by
  let i := specialFiberι R b
  let y := i (genericPoint (specialFiber R b).left)
  have hy : b y = closedPoint R := by
    have H : y ∈ Set.range (specialFiberι R b) := ⟨_,rfl⟩
    rw [range_specialFiberι] at H
    exact H
  have hspecial (z : X) (hz : b z = closedPoint R) : y ⤳ z := by
    have hz' : z ∈ Set.range i := (range_specialFiberι R b).symm ▸ hz
    obtain ⟨w,rfl⟩ := hz'
    exact (genericPoint_specializes w).map i.continuous
  have hm : Maximal (fun z => b z = closedPoint R) y := ⟨hy,fun z hz _ => hspecial z hz⟩
  have hbase := b.maximalIdeal_ne_bot_of_base_ne_closedPoint hη
  let v : CodimensionOnePoint X :=
    ⟨y, ((b.maximal_base_eq_closedPoint_iff hbase hη).mp hm).2⟩
  refine ⟨v,rfl,fun w => ⟨fun hw => ?_, fun h => h ▸ hy⟩⟩
  have hm' := (b.maximal_base_eq_closedPoint_iff hbase hη).mpr ⟨hw,w.property⟩
  exact Subtype.ext (Specializes.antisymm (hm'.2 hy (hspecial w hw)) (hspecial w hw)).eq

/-- The generic open is the complement of the special fibre. -/
def genericOpenOfLocalBase {S : Type u} [CommRing S] [IsLocalRing S]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of S)) : Z.Opens :=
  ⟨(f ⁻¹' {closedPoint S})ᶜ, ((isClosed_singleton_closedPoint S).preimage f.continuous).isOpen_compl⟩

include hη in
/-- Equality of Cartier divisors on the generic fibre extends to the normal
total space when their orders agree at the generic point of the integral
special fibre. -/
theorem cartier_eq_of_generic_and_vertical (D E : CartierDivisor X)
    (hgeneric : D |_ (genericOpenOfLocalBase b) = E |_ (genericOpenOfLocalBase b))
    (hvertical : ∀ v : CodimensionOnePoint X,
      (v : X) = specialFiberι R b (genericPoint (specialFiber R b).left) → D.orderAt v = E.orderAt v) :
    D = E := by
  obtain ⟨v,hv,he⟩ := exists_unique_vertical_codimensionOne b hη
  apply CartierDivisor.toWeilDivisorHom_injective
  apply WeilDivisor.ext
  intro w
  simp only [CartierDivisor.toWeilDivisorHom_apply,CartierDivisor.coeff_toWeilDivisor]
  by_cases hw : b w = closedPoint R
  · exact hvertical w ((congrArg Subtype.val ((he w).mp hw)).trans hv)
  · have H := CartierDivisor.orderAt_eq_zero_of_restrict_eq_zero (D-E) w
      (genericOpenOfLocalBase b) (show (w : X) ∈ genericOpenOfLocalBase b from hw)
      (by simpa only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, map_sub,sub_eq_zero] using hgeneric)
    exact sub_eq_zero.mp ((D.orderAt_sub E w).symm.trans H)

omit [IsNormalScheme X] in
private theorem ord_stalkUnit_of_eq {y : X} (v : CodimensionOnePoint X) (hv : (v : X) = y)
    (u : (X.presheaf.stalk y)ˣ) :
    X.ord (algebraMap (X.presheaf.stalk y) X.functionField (u : X.presheaf.stalk y)) v = 0 := by
  subst y
  rw [ord_algebraMap_stalk v.property, Ring.ord_of_isUnit u.isUnit]
  rfl

omit [IsNormalScheme X] in
/-- A horizontal effective Cartier divisor has order zero at the vertical
point if its restriction is still effective Cartier on the special fibre. -/
theorem orderAt_vertical_of_effective_comap
    {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ X)
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier) (hY : (I.comap i).IsEffectiveCartier)
    (v : CodimensionOnePoint X) (hv : (v : X) = i (genericPoint Y)) :
    hI.toCartierDivisor.orderAt v = 0 := by
  obtain ⟨a, _, ha⟩ := hI.exists_stalkIdeal_eq_span_singleton (i (genericPoint Y))
  have hn := stalkGenerator_image_ne_zero i (genericPoint Y) hY ha
  have hu : IsUnit a := isUnit_of_map_unit (i.stalkMap (genericPoint Y)).hom a
    (show IsUnit (i.stalkMap (genericPoint Y) a : Y.functionField) from isUnit_iff_ne_zero.mpr hn)
  have ht : I.stalkIdeal (v : X) = ⊤ := by rw [hv, ha, Ideal.span_singleton_eq_top.mpr hu]
  have h1 : I.stalkIdeal (v : X) = Ideal.span {(1 : X.presheaf.stalk v)} := by simp [ht]
  rw [orderAt_toCartierDivisor_of_stalkGenerator I hI v h1]
  exact ord_stalkUnit_of_eq v rfl 1

include hη in
/-- A normalized principal divisor which agrees with a difference of horizontal
effective Cartier divisors over the generic open specializes to their
difference on the special fibre. -/
theorem principalCartierDivisor_specializes_of_genericOpen
    [IsIntegral (specialFiber R b).left] [IsNoetherian (specialFiber R b).left]
    [IsNormalScheme (specialFiber R b).left]
    (I J : X.IdealSheafData) (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hIs : (I.comap (specialFiberι R b)).IsEffectiveCartier)
    (hJs : (J.comap (specialFiberι R b)).IsEffectiveCartier)
    (g : (X.presheaf.stalk (specialFiberι R b (genericPoint (specialFiber R b).left)))ˣ)
    (hg : (principalCartierDivisor X (Units.map
        (algebraMap _ X.functionField).toMonoidHom g)) |_ (genericOpenOfLocalBase b) =
      (hI.toCartierDivisor - hJ.toCartierDivisor) |_ (genericOpenOfLocalBase b)) :
    principalCartierDivisor (specialFiber R b).left
      (Units.map ((specialFiberι R b).stalkMap _).hom.toMonoidHom g) =
      hIs.toCartierDivisor - hJs.toCartierDivisor := by
  apply principalCartierDivisor_fibre_restriction _ I J hI hJ hIs hJs g
  apply cartier_eq_of_generic_and_vertical b hη _ _ hg
  intro v hv
  rw [CartierDivisor.orderAt_sub, orderAt_vertical_of_effective_comap _ I hI hIs v hv,
    orderAt_vertical_of_effective_comap _ J hJ hJs v hv, sub_self]
  let u := Units.map (algebraMap _ X.functionField).toMonoidHom g
  obtain ⟨U,hm,he⟩ := CartierDivisor.isLocalEquationAt_principalCartierDivisor (v : X) u
  let : Nonempty U := ⟨⟨v,hm⟩⟩
  rw [← CartierDivisor.coeff_toWeilDivisor, CartierDivisor.coeff_toWeilDivisor_eq_ord _ v hm u he]
  exact ord_stalkUnit_of_eq v hv g

omit [IsNormalScheme X] in
private theorem principal_orderAt {Z : Scheme.{u}} [IsIntegral Z] [IsNoetherian Z]
    (v : CodimensionOnePoint Z) (f : Z.functionFieldˣ) :
    (principalCartierDivisor Z f).orderAt v = Z.ord (f : Z.functionField) v := by
  obtain ⟨U,hm,he⟩ := CartierDivisor.isLocalEquationAt_principalCartierDivisor (v : Z) f
  let : Nonempty U := ⟨⟨v,hm⟩⟩
  rw [← CartierDivisor.coeff_toWeilDivisor, CartierDivisor.coeff_toWeilDivisor_eq_ord _ v hm f he]

omit [IsNormalScheme X] in
private theorem horizontal_orderAt {U : Scheme.{u}} [IsIntegral U] [IsNoetherian U]
    (j : U ⟶ X) [IsOpenImmersion j] [IsDominant j] (v : CodimensionOnePoint U)
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier) (hU : (I.comap j).IsEffectiveCartier) :
    hU.toCartierDivisor.orderAt v = hI.toCartierDivisor.orderAt (CodimensionOnePoint.mapOfIsOpenImmersion j v) := by
  obtain ⟨a, _, ha⟩ := hI.exists_stalkIdeal_eq_span_singleton (j v)
  have he : (I.comap j).stalkIdeal v = Ideal.span {j.stalkMap v a} := by
    rw [Scheme.IdealSheafData.stalkIdeal_comap, ha, Ideal.map_span, Set.image_singleton]
  rw [orderAt_toCartierDivisor_of_stalkGenerator (I.comap j) hU v he,
    orderAt_toCartierDivisor_of_stalkGenerator I hI (CodimensionOnePoint.mapOfIsOpenImmersion j v) ha,
    ← j.functionFieldMap_algebraMap_stalk]
  exact ord_functionFieldMap j _ v

/-- Specialization from an actual open generic-fibre model. Equality is
tested on its own function field. The unit at the vertical generic point
accounts for the only prime divisor omitted by the generic immersion. -/
theorem principalCartierDivisor_specializes_between_models
    {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y] [IsNormalScheme Y]
    (i : Y ⟶ X)
    {U : Scheme.{u}} [IsIntegral U] [IsNoetherian U]
    (j : U ⟶ X) [IsOpenImmersion j] [IsDominant j]
    (hcover : ∀ w : CodimensionOnePoint X, (w : X) = i (genericPoint Y) ∨ (w : X) ∈ Set.range j)
    (I J : X.IdealSheafData) (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hIg : (I.comap j).IsEffectiveCartier) (hJg : (J.comap j).IsEffectiveCartier)
    (hIs : (I.comap i).IsEffectiveCartier)
    (hJs : (J.comap i).IsEffectiveCartier)
    (g : (X.presheaf.stalk (i (genericPoint Y)))ˣ)
    (hg : principalCartierDivisor U (Units.map
        (j.functionFieldMap.hom.comp (algebraMap _ X.functionField)).toMonoidHom g) =
      hIg.toCartierDivisor - hJg.toCartierDivisor) :
    principalCartierDivisor Y
      (Units.map (i.stalkMap _).hom.toMonoidHom g) =
      hIs.toCartierDivisor - hJs.toCartierDivisor := by
  apply principalCartierDivisor_fibre_restriction _ I J hI hJ hIs hJs g
  apply CartierDivisor.toWeilDivisorHom_injective
  apply WeilDivisor.ext
  intro w
  simp only [CartierDivisor.toWeilDivisorHom_apply, CartierDivisor.coeff_toWeilDivisor,
    CartierDivisor.orderAt_sub, principal_orderAt]
  rcases hcover w with H | h
  · rw [orderAt_vertical_of_effective_comap _ I hI hIs w H,
      orderAt_vertical_of_effective_comap _ J hJ hJs w H, sub_self]
    exact ord_stalkUnit_of_eq w H g
  · obtain ⟨y,hy⟩ := h
    let t : CodimensionOnePoint U := ⟨y,(coheight_eq_of_isOpenImmersion j).symm.trans (hy ▸ w.property)⟩
    have ht : CodimensionOnePoint.mapOfIsOpenImmersion j t = w := Subtype.ext hy
    have H := congrArg (fun D : CartierDivisor U => D.orderAt t) hg
    rw [principal_orderAt, CartierDivisor.orderAt_sub, horizontal_orderAt j t I hI hIg,
      horizontal_orderAt j t J hJ hJg, ht] at H
    rw [← H, ← ht]
    exact (ord_functionFieldMap j _ (t : U)).symm

include hη in
/-- Specialization from an actual open generic-fibre model. Equality is
tested on its own function field. The unit at the vertical generic point
accounts for the only prime divisor omitted by the generic immersion. -/
theorem principalCartierDivisor_specializes_of_genericFibre
    [IsIntegral (specialFiber R b).left] [IsNoetherian (specialFiber R b).left]
    [IsNormalScheme (specialFiber R b).left]
    {U : Scheme.{u}} [IsIntegral U] [IsNoetherian U]
    (j : U ⟶ X) [IsOpenImmersion j] [IsDominant j]
    (hcover : ∀ x : X, b x ≠ closedPoint R → x ∈ Set.range j)
    (I J : X.IdealSheafData) (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hIg : (I.comap j).IsEffectiveCartier) (hJg : (J.comap j).IsEffectiveCartier)
    (hIs : (I.comap (specialFiberι R b)).IsEffectiveCartier)
    (hJs : (J.comap (specialFiberι R b)).IsEffectiveCartier)
    (g : (X.presheaf.stalk (specialFiberι R b (genericPoint (specialFiber R b).left)))ˣ)
    (hg : principalCartierDivisor U (Units.map
        (j.functionFieldMap.hom.comp (algebraMap _ X.functionField)).toMonoidHom g) =
      hIg.toCartierDivisor - hJg.toCartierDivisor) :
    principalCartierDivisor (specialFiber R b).left
      (Units.map ((specialFiberι R b).stalkMap _).hom.toMonoidHom g) =
      hIs.toCartierDivisor - hJs.toCartierDivisor := by
  apply principalCartierDivisor_specializes_between_models _ j _ I J hI hJ hIg hJg hIs hJs g hg
  intro w
  by_cases hw : b w = closedPoint R
  · obtain ⟨v,hv,he⟩ := exists_unique_vertical_codimensionOne b hη
    exact Or.inl ((congrArg Subtype.val ((he w).mp hw)).trans hv)
  · exact Or.inr (hcover w hw)

#print axioms principalCartierDivisor_specializes_of_genericFibre
#print axioms principalCartierDivisor_specializes_of_genericOpen
#print axioms exists_unique_vertical_codimensionOne
#print axioms cartier_eq_of_generic_and_vertical
end
end IgusaPrescribedPairing
