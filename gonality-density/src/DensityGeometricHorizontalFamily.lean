import DensityHorizontalScheme
import DensityAbelFamily
import TauCeti.AlgebraicGeometry.CartierDivisor.Degree
import TauCeti.AlgebraicGeometry.CartierDivisor.Effectivity
import TauCeti.AlgebraicGeometry.CartierDivisor.IdealSheaf
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ZeroLocus
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Detecting horizontal divisors from geometric fibres

The bounded divisors used to detect a horizontal component may be taken over
an extension field. This matters for a family over a finite field, where there
are only finitely many divisors of bounded degree over the ground field.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

universe u

noncomputable section

section CartierFiniteness

variable {K : Type u} [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))]
  [C.IsCurveOver K] [IsNoetherian C] [IsNormalScheme C]
  [∀ x : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (x : C))]

local notation "c" => (C ↘ Spec (CommRingCat.of K))

omit [IsNormalScheme C] [∀ x : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (x : C))] in
set_option maxHeartbeats 900000 in
/-- A codimension-one point in the Weil support of a Cartier ideal belongs
to the support of the actual closed subscheme. -/
theorem mem_support_of_mem_cartier_weil_support {I : C.IdealSheafData}
    (hI : I.IsEffectiveCartier) {x : CodimensionOnePoint C}
    (hx : x ∈ hI.toCartierDivisor.toWeilDivisor.support) : x.val ∈ I.support := by
  obtain ⟨U, hxU, b, hb, hU⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI x.val
  let _ : Nonempty U.val := ⟨⟨x.val, hxU⟩⟩
  have hb₀ : b ≠ 0 := hb.isLeftRegular.ne_zero
  let e : C.functionFieldˣ := Units.mk0 (C.germToFunctionField U.val b)
    ((map_ne_zero_iff _ (C.germToFunctionField_injective U.val)).mpr hb₀)
  have hcoef : WeilDivisor.coeff hI.toCartierDivisor.toWeilDivisor x =
      C.ord (C.germToFunctionField U.val b) x.val :=
    hI.toCartierDivisor.coeff_toWeilDivisor_eq_ord x hxU e
      (hI.toCartierDivisor_restrict U hb₀ hU).symm
  have hpos : 0 < C.ord (C.germToFunctionField U.val b) x.val :=
    lt_of_le_of_ne (Scheme.ord_germToFunctionField_nonneg b hxU)
      (fun h ↦ (WeilDivisor.mem_support_iff.mp hx) (hcoef.trans h.symm))
  apply (Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) hxU).mpr
  rw [hU, Scheme.zeroLocus_span]
  exact (Scheme.ord_germToFunctionField_pos_iff hb₀ hxU x.property).mp hpos

/-- The Weil degree of an effective Cartier ideal on a smooth curve is the
degree of its finite closed subscheme. -/
theorem relativeDegree_cartier_weil_eq_finrank {I : C.IdealSheafData}
    (hI : I.IsEffectiveCartier) [IsFinite (I.subschemeι ≫ c)] (s : Spec (.of K)) :
    SchemeWeilDivisor.relativeDegree c hI.toCartierDivisor.toWeilDivisor =
      ((I.subschemeι ≫ c).finrank s : ℤ) := by
  have : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    finiteDimensional_cohomology_one_trivial_of_isCurveOver K C
  have : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    InvertibleSheaf.finiteDimensional_cohomology_zero K
      (Scheme.IsCurveOver.coheight_le_one (k := K) (X := C)) (InvertibleSheaf.trivial C)
  have h := Scheme.CartierDivisor.eulerDegree_toLineBundleClass (k := K)
    (Scheme.IsCurveOver.coheight_le_one (k := K) (X := C)) hI.toCartierDivisor
  rw [Scheme.CartierDivisor.relativeDegree_apply,
    Scheme.IdealSheafData.IsEffectiveCartier.toLineBundleClass_toCartierDivisor] at h
  exact h.symm.trans (hI.eulerDegree_inv_mk_toInvertibleSheaf K I s)

/-- Bounded effective Cartier ideals supported in a fixed finite set form a finite set.
The bound is on the rank of the actual closed subscheme over the field. -/
theorem finite_cartierIdeals_supported_of_finrank_le {B : Set C} (hB : B.Finite) (d : ℕ) :
    {I : C.IdealSheafData | I.IsEffectiveCartier ∧ IsFinite (I.subschemeι ≫ c) ∧
      (I.subschemeι ≫ c).finrank (IsLocalRing.closedPoint K) ≤ d ∧
      (I.support : Set C) ⊆ B}.Finite := by
  classical
  let J := {I : C.IdealSheafData | I.IsEffectiveCartier ∧ IsFinite (I.subschemeι ≫ c) ∧
    (I.subschemeι ≫ c).finrank (IsLocalRing.closedPoint K) ≤ d ∧ (I.support : Set C) ⊆ B}
  let w (x : CodimensionOnePoint C) := ((c).residueDegree x : ℤ)
  have hw (x : CodimensionOnePoint C) : 0 < w x := by
    apply Int.natCast_pos.mpr
    exact Nat.pos_of_ne_zero (Scheme.Hom.residueDegree_ne_zero_of_isClosed _
      (isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
        (Scheme.IsCurveOver.coheight_le_one (k := K)) x.property))
  let P : Set (CodimensionOnePoint C) := Subtype.val ⁻¹' B
  have hP : P.Finite := hB.preimage Subtype.val_injective.injOn
  let W := {D : SchemeWeilDivisor C | 0 ≤ D ∧ WeilDivisor.weightedDegree w D ≤ d ∧
    (D.support : Set (CodimensionOnePoint C)) ⊆ P}
  have : Finite W := (finite_effectiveDivisors_supported_of_degree_le w hw hP d).to_subtype
  let encode (I : J) : W := by
    let hI := I.property.1
    have := I.property.2.1
    refine ⟨hI.toCartierDivisor.toWeilDivisor, ?_, ?_, ?_⟩
    · exact (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_nonneg _).mp
        hI.isEffective_toCartierDivisor
    · change SchemeWeilDivisor.relativeDegree c hI.toCartierDivisor.toWeilDivisor ≤ (d : ℤ)
      rw [relativeDegree_cartier_weil_eq_finrank hI]
      exact_mod_cast I.property.2.2.1
    · exact fun x hx ↦ I.property.2.2.2 (mem_support_of_mem_cartier_weil_support (K := K) hI hx)
  have hEncode : Function.Injective encode := by
    intro I J h
    apply Subtype.ext
    apply (I.property.1.toCartierDivisor_eq_iff J.property.1).mp
    apply Scheme.CartierDivisor.toWeilDivisor_injective
    exact congrArg Subtype.val h
  have : Finite J := Finite.of_injective encode hEncode
  exact Set.toFinite _

end CartierFiniteness

section GeometricPoints

variable {k : Type u} [Field k] {A : Scheme.{u}} (a : A ⟶ Spec (.of k))
  [LocallyOfFiniteType a] [GeometricallyIntegral a] [Nontrivial A]

/-- A nontrivial geometrically integral scheme of finite type has infinitely
many points over an algebraic closure of its field of definition. -/
theorem infinite_geometric_parameter_points :
    Infinite (Over.mk (Spec.algebraMap k (AlgebraicClosure k)) ⟶ Over.mk a) := by
  let Ω := AlgebraicClosure k
  let s := Spec.algebraMap k Ω
  let Z := pullback a s
  let g := pullback.snd a s
  let j := pullback.fst a s
  have : Surjective s := ⟨Function.surjective_to_subsingleton _⟩
  have hj : Surjective j := inferInstanceAs (Surjective (pullback.fst a s))
  have : Nontrivial Z := hj.1.nontrivial
  have : LocallyOfFiniteType g := inferInstanceAs (LocallyOfFiniteType (pullback.snd a s))
  have : GeometricallyIntegral g := inferInstanceAs (GeometricallyIntegral (pullback.snd a s))
  have : IsIntegral Z := GeometricallyIntegral.isIntegral_of_subsingleton g
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace g
  have hden : Dense (closedPoints Z) := by
    rw [dense_iff_closure_eq]
    simpa only [Set.univ_inter, closure_univ] using
      (JacobsonSpace.closure_inter_closedPoints_eq_closure (X := Z)
        (S := Set.univ) isClosed_univ.isLocallyClosed)
  have hInf : (closedPoints Z).Infinite := by
    intro hf
    have hc : IsClosed (closedPoints Z) := by
      have he : closedPoints Z = ⋃ z ∈ closedPoints Z, ({z} : Set Z) := by
        ext w
        exact ⟨fun hw ↦ Set.mem_iUnion₂.mpr ⟨w, hw, rfl⟩, fun hw ↦ by
          obtain ⟨z, hz, rfl⟩ := Set.mem_iUnion₂.mp hw
          exact hz⟩
      rw [he]
      exact hf.isClosed_biUnion fun z hz ↦ hz
    have hAll := hc.closure_eq.symm.trans hden.closure_eq
    have hη : IsClosed ({genericPoint Z} : Set Z) := by
      change genericPoint Z ∈ closedPoints Z
      rw [hAll]
      trivial
    obtain ⟨x, y, hxy⟩ := exists_pair_ne Z
    have hx := (genericPoint_specializes x).mem_closed hη (Set.mem_singleton _)
    have hy := (genericPoint_specializes y).mem_closed hη (Set.mem_singleton _)
    exact hxy ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)
  let _ : Infinite (closedPoints Z) := hInf.to_subtype
  let e := pointEquivClosedPoint g
  let m (z : closedPoints Z) : Over.mk s ⟶ Over.mk a :=
    Over.homMk ((e.symm z).val ≫ j) (by
      change ((e.symm z).val ≫ j) ≫ a = s
      rw [Category.assoc, show j ≫ a = g ≫ s from pullback.condition,
        ← Category.assoc, (e.symm z).property, Category.id_comp])
  apply Infinite.of_injective m
  intro x y h
  apply e.symm.injective
  apply Subtype.ext
  apply pullback.hom_ext
  · exact congrArg Over.Hom.left h
  · exact (e.symm x).property.trans (e.symm y).property.symm

end GeometricPoints

section GeometricFamily

variable {k : Type u} [Field k] {C A : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [GeometricallyIntegral (C ↘ Spec (.of k))]
  (a : A ⟶ Spec (.of k)) [IsProper a]

local notation "c" => (C ↘ Spec (CommRingCat.of k))
local notation "Ω" => AlgebraicClosure k
local notation "s" => Spec.algebraMap k (AlgebraicClosure k)
local notation "Cbar" => pullback s c

local instance : (Cbar).Over (Spec (.of Ω)) := ⟨pullback.fst s c⟩

variable (I : (pullback a (C ↘ Spec (.of k))).IdealSheafData)
  (hI : I.IsRelativeEffectiveCartier (pullback.fst a (C ↘ Spec (.of k)))) (d : ℕ)
  (hd : ∀ x : A, (I.subschemeι ≫ pullback.fst a (C ↘ Spec (.of k))).finrank x = d)

/-- The Cartier ideal on the geometric curve cut out by the test point of the base. -/
def geometricCartierFibre (y : Over.mk s ⟶ Over.mk a) : (Cbar).IdealSheafData :=
  I.comap ((Over.pullback c).map y).left

set_option backward.isDefEq.respectTransparency false in
include hI hd in
/-- Variation of the geometric Cartier fibres forces the projection of the
original divisor to the curve to be surjective, even over a finite ground field. -/
theorem curve_projection_surjective_of_varying_geometric_cartier_fibres
    (hvary : (Set.range (geometricCartierFibre a I)).Infinite) :
    Function.Surjective (I.subschemeι ≫ pullback.snd a c) := by
  let Y : Scheme.{u} := Cbar
  let p := I.subschemeι ≫ pullback.snd a c
  let t : Y ⟶ C := pullback.snd s c
  let q : Y ⟶ Spec (.of Ω) := pullback.fst s c
  let _ : Y.Over (Spec (.of Ω)) := ⟨q⟩
  let π := pullback.snd p t
  have hq : IsPullback t q c s := (IsPullback.of_hasPullback s c).flip
  have : IsProper c := inferInstance
  have : IsProper (Y ↘ Spec (.of Ω)) :=
    MorphismProperty.of_isPullback (P := @IsProper) hq inferInstance
  have hSmooth : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of Ω)) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) hq inferInstance
  have : Smooth (Y ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 _
  have : GeometricallyIntegral q :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) hq inferInstance
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : Y.IsCurveOver Ω := Scheme.IsCurveOver.of_smooth Ω Y
  have : IsNoetherian Y := Scheme.IsCurveOver.isNoetherian Ω Y
  have : ∀ x : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (x : Y)) :=
    fun x ↦ isDiscreteValuationRing_stalk_of_smooth Ω (X := Y) x
  have : IsRegular Y := IsRegular.of_smooth (Y ↘ Spec (.of Ω))
  have : IsNormalScheme Y := inferInstance
  have : IsProper p := inferInstanceAs (IsProper (I.subschemeι ≫ pullback.snd a c))
  have : IsProper π := inferInstanceAs (IsProper (pullback.snd p t))
  have : IsFinite (I.subschemeι ≫ pullback.fst a c) := hI.isFinite
  have : Flat (I.subschemeι ≫ pullback.fst a c) := hI.flat
  have hinfinite : (Set.range π).Infinite := by
    intro h
    apply hvary ((finite_cartierIdeals_supported_of_finrank_le (K := Ω) h d).subset ?_)
    rintro _ ⟨y, rfl⟩
    let v := ((Over.pullback c).map y).left
    let J := geometricCartierFibre a I y
    have H : IsPullback v q (pullback.fst a c) y.left :=
      Over.isPullback_pullback_map_left c y
    have hJ : J.IsRelativeEffectiveCartier q := hI.comap_of_isPullback H
    have hr := I.finrank_comap_of_isPullback (pullback.fst a c) v q y.left H
      (IsLocalRing.closedPoint Ω)
    refine ⟨hJ.isEffectiveCartier, hJ.isFinite, (hr.trans (hd _)).le, ?_⟩
    let j := subschemeMap J I v (I.le_map_comap v)
    have hv : v ≫ pullback.snd a c = t := by simp [v, t]
    have hj : j ≫ p = J.subschemeι ≫ t := by
      change j ≫ I.subschemeι ≫ pullback.snd a c = _
      rw [← Category.assoc, subschemeMap_subschemeι, Category.assoc, hv]
    let b := pullback.lift j J.subschemeι hj
    intro x hx
    rw [← J.range_subschemeι] at hx
    obtain ⟨z, rfl⟩ := hx
    refine ⟨b z, ?_⟩
    change (b ≫ π) z = _
    rw [show b ≫ π = J.subschemeι from pullback.lift_snd _ _ _]
  have hc : IsClosed (Set.range π) := by
    rw [← Set.image_univ]
    exact π.isClosedMap _ isClosed_univ
  have hm : genericPoint Y ∈ Set.range π := by
    by_contra h
    exact hinfinite (Scheme.finite_of_isClosed_of_genericPoint_notMem
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := Y) Ω).le hc h)
  have hπ (x : Y) : x ∈ Set.range π := (genericPoint_specializes x).mem_closed hc hm
  have : Surjective s := ⟨Function.surjective_to_subsingleton _⟩
  have ht : Surjective t := inferInstanceAs (Surjective (pullback.snd s c))
  intro x
  obtain ⟨y, rfl⟩ := ht.1 x
  obtain ⟨z, rfl⟩ := hπ y
  refine ⟨pullback.fst p t z, ?_⟩
  change (pullback.fst p t ≫ p) z = (π ≫ t) z
  rw [pullback.condition]

omit [GeometricallyIntegral (C ↘ Spec (.of k))] [IsProper a] in
/-- A family whose Abel-class morphism is a monomorphism has pairwise distinct
geometric divisor fibres. -/
theorem geometricCartierFibre_injective_of_mono_abelClass
    [HasPicardScheme (C ↘ Spec (.of k))]
    (D : (relativeEffectiveCartierDegreeSubfunctor c d).toFunctor.obj (op (Over.mk a)))
    (b : Over.mk a ⟶ picardScheme c) [Mono b]
    (hb : effectiveDivisorPicardClass c D = (picardSchemeRepresentableBy c).homEquiv b) :
    Function.Injective (geometricCartierFibre a D.val.val) := by
  intro y z h
  have hD : (relativeEffectiveCartierDegreeSubfunctor c d).toFunctor.map y.op D =
      (relativeEffectiveCartierDegreeSubfunctor c d).toFunctor.map z.op D :=
    Subtype.ext (Subtype.ext h)
  have hClass := congrArg (effectiveDivisorPicardClass c) hD
  rw [← effectiveDivisorPicardClass_map c y D, ← effectiveDivisorPicardClass_map c z D, hb] at hClass
  apply (cancel_mono b).mp
  apply (picardSchemeRepresentableBy c).homEquiv.injective
  rw [(picardSchemeRepresentableBy c).homEquiv_comp, (picardSchemeRepresentableBy c).homEquiv_comp]
  exact hClass

/-- A monic Abel-class map on a positive-dimensional, geometrically
integral parameter forces the original degree-divisor family to dominate
the ground-field curve. -/
theorem curve_projection_surjective_of_mono_abelClass
    [Nontrivial A] [GeometricallyIntegral a] [HasPicardScheme (C ↘ Spec (.of k))]
    (D : (relativeEffectiveCartierDegreeSubfunctor c d).toFunctor.obj (op (Over.mk a)))
    (b : Over.mk a ⟶ picardScheme c) [Mono b]
    (hb : effectiveDivisorPicardClass c D = (picardSchemeRepresentableBy c).homEquiv b) :
    Function.Surjective (D.val.val.subschemeι ≫ pullback.snd a c) := by
  have := infinite_geometric_parameter_points a
  apply curve_projection_surjective_of_varying_geometric_cartier_fibres a D.val.val
    ((mem_relativeEffectiveCartierSubfunctor_obj_iff c).mp D.val.property) d
    (fun x ↦ congrFun D.property x)
  exact Set.infinite_range_of_injective (geometricCartierFibre_injective_of_mono_abelClass a d D b hb)

/-- The ground-field family contains an integral horizontal component
whose finite degree is positive and bounded by the original degree. Over the
algebraic closure it is reduced, its components are conjugate, and every
component dominates the geometric curve. -/
theorem exists_bounded_horizontal_subscheme_of_mono_abelClass
    [PerfectField k] [Nontrivial A] [GeometricallyIntegral a] [HasPicardScheme (C ↘ Spec (.of k))]
    (D : (relativeEffectiveCartierDegreeSubfunctor c d).toFunctor.obj (op (Over.mk a)))
    (b : Over.mk a ⟶ picardScheme c) [Mono b]
    (hb : effectiveDivisorPicardClass c D = (picardSchemeRepresentableBy c).homEquiv b) :
    let p := D.val.val.subschemeι ≫ pullback.snd a c
    let f := D.val.val.subschemeι ≫ pullback.fst a c
    ∃ (Z : Scheme.{u}) (i : Z ⟶ D.val.val.subscheme),
      let g := (i ≫ p) ≫ c
      let P := pullback g s
      let π : P ⟶ pullback c s :=
        pullback.map g s c s (i ≫ p) (𝟙 _) (𝟙 _) (by simp [g]) (by simp)
      IsIntegral Z ∧ IsClosedImmersion i ∧ Function.Surjective (i ≫ p) ∧
      IsFinite (i ≫ f) ∧ Function.Surjective (i ≫ f) ∧
      (∀ x : A, 0 < finiteFibreDegree (i ≫ f) x ∧ finiteFibreDegree (i ≫ f) x ≤ d) ∧
      IsReduced P ∧
      (∀ U V : irreducibleComponents ↥P, ∃ σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k,
        galoisOnBaseChange g σ '' U.val = V.val) ∧
      ∀ U : irreducibleComponents ↥P, π '' U.val = Set.univ := by
  dsimp only
  let I := D.val.val
  let p := I.subschemeι ≫ pullback.snd a c
  let f := I.subschemeι ≫ pullback.fst a c
  let hCartier := (mem_relativeEffectiveCartierSubfunctor_obj_iff c).mp D.val.property
  have : IsFinite f := hCartier.isFinite
  have : Flat f := hCartier.flat
  have : IsProper p := inferInstanceAs (IsProper (I.subschemeι ≫ pullback.snd a c))
  have : IsIntegral A := GeometricallyIntegral.isIntegral_of_subsingleton a
  have : IsProper (f ≫ a) := inferInstance
  have : LocallyOfFiniteType (f ≫ a) := inferInstance
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian (f ≫ a)
  have : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace (f ≫ a)
  have : IsNoetherian I.subscheme := ⟨⟩
  have : NoetherianSpace I.subscheme := inferInstance
  have hp := curve_projection_surjective_of_mono_abelClass a d D b hb
  obtain ⟨x, hx⟩ := hp (genericPoint C)
  have hmem : x ∈ ⋃₀ irreducibleComponents I.subscheme := by
    rw [sUnion_irreducibleComponents]
    trivial
  obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp hmem
  have hWim : p '' W = Set.univ := by
    have hClosed := p.isClosedMap W (isClosed_of_mem_irreducibleComponents W hW)
    have hgen : genericPoint C ∈ p '' W := ⟨x, hxW, hx⟩
    exact Set.eq_univ_of_forall fun y ↦ (genericPoint_specializes y).mem_closed hClosed hgen
  obtain ⟨Z, i, hZ, hi, -, hp', hf, hf', hdeg⟩ :=
    exists_reduced_horizontal_subscheme p f hW hWim
  let g := (i ≫ p) ≫ c
  have : IsGalois k (AlgebraicClosure k) := ⟨⟩
  have : IsProper g := inferInstanceAs (IsProper ((i ≫ p) ≫ c))
  have : IsIntegral (pullback c s : Scheme) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd c s)
  refine ⟨Z, i, hZ, hi, hp', hf, hf', ?_, inferInstance, ?_, ?_⟩
  · intro x
    exact ⟨finiteFibreDegree_pos_of_surjective (i ≫ f) hf' x,
      (hdeg x).trans_eq (congrFun D.property x)⟩
  · intro U V
    exact exists_geometric_component_conjugacy g U.property V.property
  · intro U
    exact image_geometric_component_eq_univ g c (i ≫ p) rfl hp' U.property

end GeometricFamily

end
end GonalityDensity

#print axioms GonalityDensity.mem_support_of_mem_cartier_weil_support
#print axioms GonalityDensity.relativeDegree_cartier_weil_eq_finrank
#print axioms GonalityDensity.finite_cartierIdeals_supported_of_finrank_le
#print axioms GonalityDensity.curve_projection_surjective_of_varying_geometric_cartier_fibres
#print axioms GonalityDensity.infinite_geometric_parameter_points
#print axioms GonalityDensity.geometricCartierFibre_injective_of_mono_abelClass
#print axioms GonalityDensity.curve_projection_surjective_of_mono_abelClass
#print axioms GonalityDensity.exists_bounded_horizontal_subscheme_of_mono_abelClass
