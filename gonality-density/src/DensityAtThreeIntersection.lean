import Lemma43Intersection
import SurfaceFrobeniusProjection
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Finiteness
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback
import SporadicLifts

/-!
# Intersection and density estimates at the auxiliary prime three

These results apply Section 4 of <https://hexagonmath.org/2611.01082v1> to
the numerical case q = 9. For an integral divisor on a product of smooth
projective curves, they give the complete agreement-fiber lower estimate,
the finite-flat degree calculation, and the surface intersection bound
under the stated Hodge index, self-intersection and polarization hypotheses.
The final density endpoint takes the intersection witness that would result
from a hypothetical infinite family of degree-d points.

Check after building `Lemma43Intersection`, `SurfaceFrobeniusProjection` and
`SporadicLifts` in Tau Ceti at commit
`0f7badd622bda95ada899548faae284fd15f0cde` with Lean 4.37.0-rc1.
-/
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

/-- An integral curve with finite flat dominant projections to both factors cannot
be stable under a product endomorphism that has degree one on one factor and
degree greater than one on the other. -/
theorem mapped_genericPoint_notMem_support_of_incompatible_degrees
    {X C A : Scheme.{u}} [IsIntegral C] [IsIntegral A]
    (I : X.IdealSheafData) [IsIntegral I.subscheme]
    (hdim : topologicalKrullDim I.subscheme ≤ 1) [Nontrivial I.subscheme]
    (c : X ⟶ C) (a : X ⟶ A) (u : X ⟶ X) (hu : Function.Injective u)
    (τ : C ⟶ C) [IsIso τ] (F : A ⟶ A) [IsFinite F] [Flat F] [IsDominant F]
    [IsFinite (I.subschemeι ≫ c)] [Flat (I.subschemeι ≫ c)] [IsDominant (I.subschemeι ≫ c)]
    [IsFinite (I.subschemeι ≫ a)] [Flat (I.subschemeι ≫ a)] [IsDominant (I.subschemeι ≫ a)]
    (hc : u ≫ c = c ≫ τ) (ha : u ≫ a = a ≫ F) (hF : 1 < F.finrank (genericPoint A)) :
    u (I.subschemeι (genericPoint I.subscheme)) ∉ I.support := by
  intro hmem
  let ι := I.subschemeι
  have hιker : ι.ker ≤ (ι ≫ u).ker := by
    rw [I.ker_subschemeι]
    have hvan : I ≤ vanishingIdeal I.support := le_support_iff_le_vanishingIdeal.mp le_rfl
    apply hvan.trans (vanishingIdeal_le_ker_of_range_subset (ι ≫ u) ?_)
    rintro _ ⟨z, rfl⟩
    exact ((genericPoint_specializes z).map (ι ≫ u).continuous).mem_closed I.support.isClosed hmem
  let w := IsClosedImmersion.lift ι (ι ≫ u) hιker
  have hw : w ≫ ι = ι ≫ u := IsClosedImmersion.lift_fac _ _ _
  have hwinj : Function.Injective w := by
    intro x y hxy
    have h := congrArg ι hxy
    have hwpt (x : I.subscheme) : ι (w x) = u (ι x) := by
      simpa only [Scheme.Hom.comp_apply] using congrArg (fun f : I.subscheme ⟶ X ↦ f x) hw
    rw [hwpt, hwpt] at h
    exact ι.isClosedEmbedding.injective (hu h)
  have : IsDominant w := by
    apply isDominant_iff_genericPoint_eq.mpr
    by_contra hne
    have hclosed := Scheme.isClosed_singleton_of_ne_genericPoint hdim hne
    have hz (z : I.subscheme) : w z = w (genericPoint I.subscheme) :=
      Set.mem_singleton_iff.mp (((genericPoint_specializes z).map w.continuous).mem_closed hclosed
        (Set.mem_singleton _))
    obtain ⟨x, y, hxy⟩ := exists_pair_ne I.subscheme
    exact hxy (hwinj ((hz x).trans (hz y).symm))
  have hcompC : w ≫ (ι ≫ c) = (ι ≫ c) ≫ τ := by
    rw [← Category.assoc, hw, Category.assoc, hc, ← Category.assoc]
  have hcompA : w ≫ (ι ≫ a) = (ι ≫ a) ≫ F := by
    rw [← Category.assoc, hw, Category.assoc, ha, ← Category.assoc]
  have hC : w.toRationalMap.topologicalDegree * (ι ≫ c).toRationalMap.topologicalDegree =
      (ι ≫ c).toRationalMap.topologicalDegree * τ.toRationalMap.topologicalDegree := by
    rw [← Scheme.Hom.topologicalDegree_comp, ← Scheme.Hom.topologicalDegree_comp]
    exact Scheme.RationalMap.topologicalDegree_congr (congrArg Scheme.Hom.toRationalMap hcompC)
  have hA : w.toRationalMap.topologicalDegree * (ι ≫ a).toRationalMap.topologicalDegree =
      (ι ≫ a).toRationalMap.topologicalDegree * F.toRationalMap.topologicalDegree := by
    rw [← Scheme.Hom.topologicalDegree_comp, ← Scheme.Hom.topologicalDegree_comp]
    exact Scheme.RationalMap.topologicalDegree_congr (congrArg Scheme.Hom.toRationalMap hcompA)
  have hτ : τ.toRationalMap.topologicalDegree = 1 := by
    rw [Scheme.Hom.topologicalDegree_toRationalMap_eq_finrank τ (genericPoint C),
      Scheme.Hom.finrank_eq_one_of_isIso]
    rfl
  have hCpos : 0 < (ι ≫ c).toRationalMap.topologicalDegree := by
    rw [Scheme.Hom.topologicalDegree_toRationalMap_eq_finrank _ ((ι ≫ c) (genericPoint I.subscheme))]
    exact (ι ≫ c).one_le_finrank_map _
  have hApos : 0 < (ι ≫ a).toRationalMap.topologicalDegree := by
    rw [Scheme.Hom.topologicalDegree_toRationalMap_eq_finrank _ ((ι ≫ a) (genericPoint I.subscheme))]
    exact (ι ≫ a).one_le_finrank_map _
  have hwdeg : w.toRationalMap.topologicalDegree = 1 := by
    apply Nat.mul_right_cancel hCpos
    simpa only [hτ, Nat.mul_one, Nat.one_mul] using hC
  have hcontra : 1 = F.toRationalMap.topologicalDegree :=
    Nat.mul_left_cancel hApos (by simpa only [hwdeg, Nat.one_mul, Nat.mul_one] using hA)
  rw [← Scheme.Hom.topologicalDegree_toRationalMap_eq_finrank F (genericPoint A), ← hcontra] at hF
  exact (lt_irrefl 1) hF

#print axioms mapped_genericPoint_notMem_support_of_incompatible_degrees

end GonalityDensity
end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u v

section BasicFiber

variable {S C A : Scheme.{u}} (c : C ⟶ S) (a : A ⟶ S)
  [IsSeparated c] [SmoothOfRelativeDimension 1 c]
  (x : S ⟶ C) (hx : x ≫ c = 𝟙 S)

omit [SmoothOfRelativeDimension 1 c] in
include hx in
/-- The ideal of a product fiber is the pullback of the ideal of its defining section. -/
theorem ker_productFiber_eq_comap :
    (productFiber c a x hx).ker = x.ker.comap (pullback.fst c a) := by
  let : IsClosedImmersion x := x.isClosedImmersion_of_comp_eq_id hx
  exact ker_eq_comap_of_isPullback x (isPullback_productFiber c a x hx)

include hx in
/-- Fibers of the first projection are Cartier divisors if the second factor is flat. -/
theorem isEffectiveCartier_ker_productFiber [Flat a] : (productFiber c a x hx).ker.IsEffectiveCartier := by
  rw [ker_productFiber_eq_comap c a x hx]
  exact (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension (f := c) (s := x) hx).isEffectiveCartier.comap _

include hx in
/-- A product fiber meets every integral subscheme dominating the first factor properly. -/
theorem isEffectiveCartier_ker_productFiber_restrict [IsIntegral C]
    (I : (pullback c a : Scheme.{u}).IdealSheafData) [IsIntegral I.subscheme]
    [IsDominant (I.subschemeι ≫ pullback.fst c a)] :
    ((productFiber c a x hx).ker.comap I.subschemeι).IsEffectiveCartier := by
  rw [ker_productFiber_eq_comap c a x hx, ← comap_comp]
  have hd := Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension (f := c) (s := x) hx
  apply hd.isEffectiveCartier.comap_of_isIntegral
  rw [Scheme.Hom.genericPoint_eq_of_isDominant]
  exact hd.isEffectiveCartier.genericPoint_notMem_support

include hx in
/-- The line-bundle class of a product fiber is the pullback of the point class. -/
theorem class_productFiber_eq_pullback [Flat a] :
    (LineBundleClass.mk (isEffectiveCartier_ker_productFiber c a x hx).toInvertibleSheaf)⁻¹ =
      LineBundleClass.pullback (pullback.fst c a)
        (LineBundleClass.mk
          (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension (f := c) (s := x) hx).isEffectiveCartier.toInvertibleSheaf)⁻¹ := by
  rw [LineBundleClass.pullback_inv]
  apply congrArg Inv.inv
  let J := (productFiber c a x hx).ker
  let hJ := isEffectiveCartier_ker_productFiber c a x hx
  let hxCartier := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension (f := c) (s := x) hx).isEffectiveCartier
  have hEq := ker_productFiber_eq_comap c a x hx
  have H : ∀ {K : (pullback c a : Scheme.{u}).IdealSheafData} (hK : K.IsEffectiveCartier),
      K = x.ker.comap (pullback.fst c a) →
        LineBundleClass.mk hK.toInvertibleSheaf =
          LineBundleClass.pullback (pullback.fst c a) (LineBundleClass.mk hxCartier.toInvertibleSheaf) := by
    intro K hK h
    subst K
    exact (hxCartier.pullback_mk_toInvertibleSheaf hK).symm
  exact H hJ hEq

end BasicFiber

section IntersectionDegree

variable {k : Type u} [Field k]

/-- Intersecting a divisor with a class pulled back from a curve is the curve degree
multiplied by the finite flat rank of the restricted projection. -/
theorem classIntersectionNumber_with_curve_pullback
    {X C : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    [C.Over (Spec (.of k))] [C.IsCurveOver k] [C.IsProjectiveOver k]
    (f : X ⟶ C) [f.IsOver (Spec (.of k))]
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) [IsIntegral I.subscheme]
    (hdim : topologicalKrullDim I.subscheme ≤ 1)
    [IsFinite (I.subschemeι ≫ f)] [Flat (I.subschemeι ≫ f)]
    (L : LineBundleClass C) (y : C) :
    Chow.classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
      (LineBundleClass.pullback f L) =
        ((I.subschemeι ≫ f).finrank y : ℤ) * LineBundleClass.eulerDegree k L := by
  have : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of k))
  have hconst (z : C) : (I.subschemeι ≫ f).finrank z = (I.subschemeι ≫ f).finrank y :=
    ((I.subschemeι ≫ f).isLocallyConstant_finrank).apply_eq_of_preconnectedSpace z y
  rw [Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI hdim,
    LineBundleClass.intersectionNumber_pullback, LineBundleClass.intersectionNumber_def,
    LineBundleClass.eulerDegree_pullback_of_finrank_eq k _ hconst]

/-- A field-rational point on a smooth projective curve has divisor degree one. -/
theorem eulerDegree_pointClass_eq_one {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [C.IsProjectiveOver k] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    (x : Spec (.of k) ⟶ C) (hx : x ≫ (C ↘ Spec (.of k)) = 𝟙 _) :
    LineBundleClass.eulerDegree k (LineBundleClass.mk
      (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
        (f := C ↘ Spec (.of k)) (s := x) hx).isEffectiveCartier.toInvertibleSheaf)⁻¹ = 1 := by
  let c := C ↘ Spec (.of k)
  have : IsClosedImmersion x := x.isClosedImmersion_of_comp_eq_id hx
  have : IsIso (x.ker.subschemeι ≫ c) := Scheme.Hom.isIso_ker_subschemeι_comp (s := x) (f := c) hx
  have hdim : RelativeDimensionLE 1 c :=
    inferInstanceAs (RelativeDimensionLE 1 (C ↘ Spec (.of k)))
  rw [Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf (k := k) (I := x.ker) _ default]
  change (((x.ker.subschemeι ≫ c).finrank default : ℕ) : ℤ) = 1
  rw [Scheme.Hom.finrank_eq_one_of_isIso]
  rfl

end IntersectionDegree

#print axioms isEffectiveCartier_ker_productFiber_restrict
#print axioms class_productFiber_eq_pullback
#print axioms classIntersectionNumber_with_curve_pullback
#print axioms eulerDegree_pointClass_eq_one

end GonalityDensity
end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti TauCeti.AlgebraicGeometry

set_option maxHeartbeats 800000

namespace GonalityDensity

universe u v

noncomputable section

section Model

open Scheme

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
variable {C₀ A₀ B : Scheme.{u}}
variable (c₀ : C₀ ⟶ Spec (CommRingCat.of k)) (a₀ : A₀ ⟶ Spec (CommRingCat.of k))
variable (g : B ⟶ Spec (CommRingCat.of k))
variable (e : ℕ) (he : Nat.card k = p ^ e)

/-- Base change of a product is the product of the base changes. -/
theorem isPullback_productDescent :
    IsPullback (pullback.fst (pullback.snd c₀ g) (pullback.snd a₀ g) ≫ pullback.snd c₀ g)
      (productDescent c₀ a₀ g) g (pullback.fst c₀ a₀ ≫ c₀) :=
  IsPullback.pullback_map (IsPullback.of_hasPullback c₀ g).flip (IsPullback.of_hasPullback a₀ g).flip

variable [IsSeparated c₀]

/-- The mixed divisor restricts to the q-th power of the divisor on an agreement fiber. -/
theorem comap_productAgreementFiber_eq_pow {I : (pullback c₀ a₀).IdealSheafData}
    (hI : I.IsEffectiveCartier)
    (τ : pullback c₀ g ⟶ pullback c₀ g) (hτ : τ ≫ pullback.snd c₀ g = pullback.snd c₀ g)
    (x : B ⟶ pullback c₀ g) (hx : x ≫ pullback.snd c₀ g = 𝟙 B)
    (h : x ≫ τ = x ≫ baseChangedFrobenius g e he c₀) :
    let J := (productFiber (pullback.snd c₀ g) (pullback.snd a₀ g) x hx).ker
    let Z := I.comap (productDescent c₀ a₀ g)
    let u := productEndomorphism (pullback.snd c₀ g) (pullback.snd a₀ g)
      τ (baseChangedFrobenius g e he a₀) hτ (baseChangedFrobenius_snd g e he a₀)
    (Z.comap u).comap J.subschemeι = (Z.comap J.subschemeι) ^ (p ^ e) := by
  let j := productFiber (pullback.snd c₀ g) (pullback.snd a₀ g) x hx
  have : IsClosedImmersion j := productFiber_isClosedImmersion _ _ _ _
  let F := productEndomorphism (pullback.snd c₀ g) (pullback.snd a₀ g)
    (baseChangedFrobenius g e he c₀) (baseChangedFrobenius g e he a₀)
    (baseChangedFrobenius_snd g e he c₀) (baseChangedFrobenius_snd g e he a₀)
  let u := productEndomorphism (pullback.snd c₀ g) (pullback.snd a₀ g)
    τ (baseChangedFrobenius g e he a₀) hτ (baseChangedFrobenius_snd g e he a₀)
  have hagrees : j ≫ u = j ≫ F := productEndomorphism_agrees_on_fiber _ _ _ _ _ _ _ _ _ _ h
  have hagrees' : j.ker.subschemeι ≫ u = j.ker.subschemeι ≫ F := by
    rw [← cancel_epi j.toImage, j.toImage_imageι_assoc, j.toImage_imageι_assoc]
    exact hagrees
  exact comap_fiber_agreement_eq_pow hI _ e _ u F
    (productDescent_frobenius c₀ a₀ g e he) j.ker.subschemeι hagrees'

end Model

section Surface

variable {Ω : Type u} [Field Ω] {C A : Scheme.{u}}
  [C.Over (Spec (.of Ω))] [A.Over (Spec (.of Ω))]

local notation "c" => C ↘ Spec (CommRingCat.of Ω)
local notation "a" => A ↘ Spec (CommRingCat.of Ω)
local notation "Surf" => (pullback c a : Scheme)
local notation "prC" => (pullback.fst c a : Surf ⟶ C)
local notation "prA" => (pullback.snd c a : Surf ⟶ A)

local instance : Scheme.Over Surf (Spec (.of Ω)) := ⟨prC ≫ c⟩

private theorem firstProjection_isOver : (prC).IsOver (Spec (.of Ω)) := ⟨rfl⟩

private theorem secondProjection_isOver : (prA).IsOver (Spec (.of Ω)) := ⟨pullback.condition.symm⟩

variable [C.IsCurveOver Ω] [A.IsCurveOver Ω] [C.IsProjectiveOver Ω] [A.IsProjectiveOver Ω]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))]
  [SmoothOfRelativeDimension 1 (A ↘ Spec (.of Ω))]
  [Scheme.IsProjectiveOver Ω (X := pullback (C ↘ Spec (.of Ω)) (A ↘ Spec (.of Ω)))]

omit [Scheme.IsCurveOver Ω (X := A)] [Scheme.IsProjectiveOver Ω (X := A)]
  [SmoothOfRelativeDimension 1 (A ↘ Spec (.of Ω))] in
/-- A geometric fiber contributes exactly the rank of the finite flat projection
of the divisor to the first curve. -/
theorem classIntersectionNumber_productFiber_eq_rank
    {I : Scheme.IdealSheafData Surf} (hI : I.IsEffectiveCartier) [I.subscheme.IsCurveOver Ω]
    [IsDominant (I.subschemeι ≫ prC)]
    (x : Spec (.of Ω) ⟶ C) (hx : x ≫ c = 𝟙 _) :
    Chow.classIntersectionNumber Ω Surf (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk (isEffectiveCartier_ker_productFiber c a x hx).toInvertibleSheaf)⁻¹ =
      ((I.subschemeι ≫ prC).finrank (genericPoint C) : ℤ) := by
  have : (prC).IsOver (Spec (.of Ω)) := firstProjection_isOver
  have : (I.subschemeι ≫ prC).IsOver (Spec (.of Ω)) := inferInstance
  have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian Ω C
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsFinite (I.subschemeι ≫ prC) := isFinite_dominant_curve (k := Ω) _
  have : Flat (I.subschemeι ≫ prC) := (I.subschemeι ≫ prC).flat_of_isDominant_of_smooth c
  have hdim : topologicalKrullDim I.subscheme ≤ 1 :=
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one Ω).le
  rw [class_productFiber_eq_pullback c a x hx,
    classIntersectionNumber_with_curve_pullback prC hI hdim _ (genericPoint C),
    eulerDegree_pointClass_eq_one x hx, mul_one]

omit [Scheme.IsProjectiveOver Ω (X := A)] in
/-- The full fiber contribution on a product surface for an integral divisor dominating
both factors. Frobenius supplies the indicated fiber-power identity and degree of the
second-factor map. -/
theorem agreement_fibers_mul_rank_le_mixed
    {I : Scheme.IdealSheafData Surf} (hI : I.IsEffectiveCartier) [I.subscheme.IsCurveOver Ω]
    [IsDominant (I.subschemeι ≫ prC)] [IsDominant (I.subschemeι ≫ prA)]
    (u : Surf ⟶ Surf) [Flat u] (hu : Function.Injective u)
    (τ : C ⟶ C) [IsIso τ] (F : A ⟶ A) [Flat F] [IsFinite F] [IsDominant F]
    (hC : u ≫ prC = prC ≫ τ) (hA : u ≫ prA = prA ≫ F)
    {q : ℕ} (hq : 1 < q) (hRank : F.finrank (genericPoint A) = q)
    {ι : Type v} (s : Finset ι) (x : ι → (Spec (.of Ω) ⟶ C))
    (hx : ∀ i, x i ≫ c = 𝟙 _)
    (hDistinct : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      x i (IsLocalRing.closedPoint Ω) ≠ x j (IsLocalRing.closedPoint Ω))
    (hcompat : ∀ i ∈ s, let J := (productFiber c a (x i) (hx i)).ker
      (I.comap u).comap J.subschemeι = (I.comap J.subschemeι) ^ q) :
    ∃ hU : (I.comap u).IsEffectiveCartier,
      (s.card : ℤ) * ((I.subschemeι ≫ prC).finrank (genericPoint C) : ℤ) ≤
        Chow.classIntersectionNumber Ω Surf (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
          (LineBundleClass.mk hU.toInvertibleSheaf)⁻¹ := by
  let fC := I.subschemeι ≫ prC
  let fA := I.subschemeι ≫ prA
  have : (prC).IsOver (Spec (.of Ω)) := firstProjection_isOver
  have : (prA).IsOver (Spec (.of Ω)) := secondProjection_isOver
  have : fC.IsOver (Spec (.of Ω)) := inferInstanceAs (Scheme.Hom.IsOver (I.subschemeι ≫ prC) (Spec (.of Ω)))
  have : fA.IsOver (Spec (.of Ω)) := inferInstanceAs (Scheme.Hom.IsOver (I.subschemeι ≫ prA) (Spec (.of Ω)))
  have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian Ω C
  have : IsNoetherian A := Scheme.IsCurveOver.isNoetherian Ω A
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : Smooth a := SmoothOfRelativeDimension.smooth 1 a
  have : IsFinite fC := isFinite_dominant_curve (k := Ω) fC
  have : IsFinite fA := isFinite_dominant_curve (k := Ω) fA
  have : Flat fC := fC.flat_of_isDominant_of_smooth c
  have : Flat fA := fA.flat_of_isDominant_of_smooth a
  have hdim : topologicalKrullDim I.subscheme ≤ 1 :=
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one Ω).le
  have : Nontrivial I.subscheme := Scheme.IsCurveOver.nontrivial Ω I.subscheme
  have hN := mapped_genericPoint_notMem_support_of_incompatible_degrees I hdim prC prA u hu
    τ F hC hA (hRank.symm ▸ hq)
  have hU : (I.comap u).IsEffectiveCartier := hI.comap _
  have hUZ : ((I.comap u).comap I.subschemeι).IsEffectiveCartier := by
    rw [← comap_comp]
    exact hI.comap_of_isIntegral (I.subschemeι ≫ u) hN
  let J i := (productFiber c a (x i) (hx i)).ker
  let hJ i : (J i).IsEffectiveCartier := isEffectiveCartier_ker_productFiber c a (x i) (hx i)
  have hJZ (i : ι) : ((J i).comap I.subschemeι).IsEffectiveCartier :=
    isEffectiveCartier_ker_productFiber_restrict c a (x i) (hx i) I
  have hJdisj (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hne : i ≠ j) :
      Disjoint ((J i).support : Set Surf) ((J j).support : Set Surf) :=
    disjoint_productFiber_support_of_point_ne c a (x i) (x j) (hx i) (hx j)
      (IsLocalRing.closedPoint Ω) (hDistinct i hi j hj hne)
  have hsum := sum_fiber_intersection_le_surface_mixed (k := Ω) (X := Surf) hI hdim hU hUZ s J hJ
    (fun i _ ↦ hJZ i) (zero_lt_one.trans hq) hcompat hJdisj
  have hsingle (i : ι) : Chow.classIntersectionNumber Ω Surf
      (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk (hJ i).toInvertibleSheaf)⁻¹ = (fC.finrank (genericPoint C) : ℤ) :=
    classIntersectionNumber_productFiber_eq_rank hI (x i) (hx i)
  refine ⟨hU, ?_⟩
  simpa only [hsingle, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using hsum

section SurfaceAtThree

variable [IsIntegral (pullback (C ↘ Spec (CommRingCat.of Ω)) (A ↘ Spec (CommRingCat.of Ω)) : Scheme.{u})] [∀ z : (pullback (C ↘ Spec (CommRingCat.of Ω)) (A ↘ Spec (CommRingCat.of Ω)) : Scheme.{u}), UniqueFactorizationMonoid (((pullback (C ↘ Spec (CommRingCat.of Ω)) (A ↘ Spec (CommRingCat.of Ω)) : Scheme.{u})).presheaf.stalk z)]
  (hdimSurf : topologicalKrullDim (pullback (C ↘ Spec (CommRingCat.of Ω)) (A ↘ Spec (CommRingCat.of Ω)) : Scheme.{u}) ≤ 2)
  {I : Scheme.IdealSheafData (pullback (C ↘ Spec (CommRingCat.of Ω)) (A ↘ Spec (CommRingCat.of Ω)) : Scheme.{u})} (hI : I.IsEffectiveCartier) [I.subscheme.IsCurveOver Ω]
  [IsDominant (I.subschemeι ≫ pullback.fst (C ↘ Spec (.of Ω)) (A ↘ Spec (.of Ω)))] [IsDominant (I.subschemeι ≫ pullback.snd (C ↘ Spec (.of Ω)) (A ↘ Spec (.of Ω)))]
  (V₀ : LineBundleClass C) (H₀ : LineBundleClass A)

local notation "Vcls" => LineBundleClass.pullback prC V₀
local notation "Hcls" => LineBundleClass.pullback prA H₀
local notation "Zcls" => (LineBundleClass.mk (Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf hI))⁻¹
local notation "Bℤ" => Chow.classIntersectionNumber Ω Surf

/-- The surface case of the agreement argument at q = 9. The finite-flat rank and
the relation on the polarization are the Frobenius inputs. The fiber-power identity
holds when the divisor descends and the sections are agreement points. -/
theorem agreement_count_le_surface_at_three
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c)
    (F : A ⟶ A) [IsFinite F] [Flat F] [IsUniversalHomeomorphism F]
    (hF : F ≫ a = a) (hRank : ∀ y, F.finrank y = 9)
    (hVDeg : LineBundleClass.eulerDegree Ω V₀ = 1) (hMDeg : 0 < LineBundleClass.eulerDegree Ω H₀)
    (hHpull : LineBundleClass.pullback F H₀ = H₀ ^ (9 : ℕ))
    (hVV : Bℤ Vcls Vcls = 0) (hHH : Bℤ Hcls Hcls = 0)
    (hVH : Bℤ Vcls Hcls = LineBundleClass.eulerDegree Ω H₀)
    (hZZ : 0 ≤ Bℤ Zcls Zcls)
    (hindex : ∀ D : RealPicard Surf,
      realSurfaceIntersectionForm (k := Ω) hdimSurf D (realPicardClass Vcls) = 0 →
      realSurfaceIntersectionForm (k := Ω) hdimSurf D (realPicardClass Hcls) = 0 →
      realSurfaceIntersectionForm (k := Ω) hdimSurf D D ≤ 0)
    {ι : Type v} (s : Finset ι) (x : ι → (Spec (.of Ω) ⟶ C))
    (hx : ∀ i, x i ≫ c = 𝟙 _)
    (hDistinct : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      x i (IsLocalRing.closedPoint Ω) ≠ x j (IsLocalRing.closedPoint Ω))
    (hcompat : ∀ i ∈ s, let J := (productFiber c a (x i) (hx i)).ker
      let u := productEndomorphism c a τ F hτ hF
      (I.comap u).comap J.subschemeι = (I.comap J.subschemeι) ^ (9 : ℕ)) :
    s.card ≤ 16 * (I.subschemeι ≫ prA).finrank (genericPoint A) := by
  let u := productEndomorphism c a τ F hτ hF
  let fC := I.subschemeι ≫ prC
  let fA := I.subschemeι ≫ prA
  have : (prC).IsOver (Spec (.of Ω)) := firstProjection_isOver
  have : (prA).IsOver (Spec (.of Ω)) := secondProjection_isOver
  have : fC.IsOver (Spec (.of Ω)) := inferInstanceAs (Scheme.Hom.IsOver (I.subschemeι ≫ prC) (Spec (.of Ω)))
  have : fA.IsOver (Spec (.of Ω)) := inferInstanceAs (Scheme.Hom.IsOver (I.subschemeι ≫ prA) (Spec (.of Ω)))
  have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian Ω C
  have : IsNoetherian A := Scheme.IsCurveOver.isNoetherian Ω A
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : Smooth a := SmoothOfRelativeDimension.smooth 1 a
  have : Smooth (Surf ↘ Spec (.of Ω)) := by
    change Smooth (prC ≫ c)
    infer_instance
  have : IsFinite fC := isFinite_dominant_curve (k := Ω) fC
  have : IsFinite fA := isFinite_dominant_curve (k := Ω) fA
  have : Flat fC := fC.flat_of_isDominant_of_smooth c
  have : Flat fA := fA.flat_of_isDominant_of_smooth a
  have hdim : topologicalKrullDim I.subscheme ≤ 1 :=
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one Ω).le
  have hcompC : u ≫ prC = prC ≫ τ := by simp [u, productEndomorphism]
  have hcompA : u ≫ prA = prA ≫ F := by simp [u, productEndomorphism]
  have : u.IsOver (Spec (.of Ω)) := ⟨by
    change u ≫ prC ≫ c = prC ≫ c
    rw [← Category.assoc, hcompC, Category.assoc, hτ]⟩
  have hU : IsFinite u ∧ Flat u ∧ ∀ y, u.finrank y = 9 :=
    twistedProductEndomorphism_finite_flat_rank c a τ F hτ hF hRank
  have : IsFinite u := hU.1
  have : Flat u := hU.2.1
  have hpb := isPullback_twistedProductEndomorphism c a τ F hτ hF
  have : IsUniversalHomeomorphism u :=
    MorphismProperty.of_isPullback (P := @IsUniversalHomeomorphism) hpb.flip inferInstance
  have : IsDominant F := inferInstance
  obtain ⟨hUcart, hlow⟩ := agreement_fibers_mul_rank_le_mixed hI u
    (IsUniversalHomeomorphism.isHomeomorph u).isInducing.injective τ F hcompC hcompA
    (by decide : 1 < 9) (hRank (genericPoint A)) s x hx hDistinct hcompat
  have huZ : LineBundleClass.pullback u Zcls = (LineBundleClass.mk hUcart.toInvertibleSheaf)⁻¹ := by
    rw [LineBundleClass.pullback_inv, hI.pullback_mk_toInvertibleSheaf hUcart]
  have hVnum : Chow.NumericallyEquivalent Ω Surf (LineBundleClass.pullback u Vcls) Vcls :=
    numericallyEquivalent_pullback_curve_class_of_comp prC hdimSurf u τ hτ hcompC V₀
  have hHpow : LineBundleClass.pullback u Hcls = Hcls ^ (9 : ℕ) := by
    rw [show LineBundleClass.pullback u Hcls =
      LineBundleClass.pullback prA (LineBundleClass.pullback F H₀) from
      productEndomorphism_pullback_second c a τ F hτ hF H₀, hHpull, LineBundleClass.pullback_pow]
  have hZV : Bℤ Zcls Vcls = (fC.finrank (genericPoint C) : ℤ) := by
    rw [classIntersectionNumber_with_curve_pullback prC hI hdim _ (genericPoint C), hVDeg, mul_one]
  have hZH : Bℤ Zcls Hcls = (fA.finrank (genericPoint A) : ℤ) * LineBundleClass.eulerDegree Ω H₀ :=
    classIntersectionNumber_with_curve_pullback prA hI hdim _ (genericPoint A)
  have hPosC : 0 < fC.finrank (genericPoint C) := by
    rw [← fC.genericPoint_eq_of_isDominant]
    exact fC.one_le_finrank_map _
  have hUpper := agreement_count_le_surface (k := Ω) hdimSurf u (q := 9) (S := s.card)
    (b := (fA.finrank (genericPoint A) : ℝ)) (h := (fC.finrank (genericPoint C) : ℝ))
    (M := (LineBundleClass.eulerDegree Ω H₀ : ℝ)) (by decide)
    (by exact_mod_cast hMDeg) (by exact_mod_cast hPosC) hVV hHH
    (by exact_mod_cast hVH) (by exact_mod_cast hZH) (by exact_mod_cast hZV)
    hZZ hindex hVnum hHpow
    (classIntersectionNumber_pullback_of_finrank_eq (k := Ω) u hU.2.2 hdimSurf hdimSurf)
    (by rw [huZ]; exact_mod_cast hlow)
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [show ((9 : ℕ) : ℝ) = 9 by norm_num, h9] at hUpper
  norm_num at hUpper
  exact_mod_cast hUpper

end SurfaceAtThree

end Surface

#print axioms isPullback_productDescent
#print axioms comap_productAgreementFiber_eq_pow
#print axioms classIntersectionNumber_productFiber_eq_rank
#print axioms agreement_fibers_mul_rank_le_mixed
#print axioms agreement_count_le_surface_at_three

end

end GonalityDensity
end

section

open AlgebraicGeometry CategoryTheory

namespace GonalityDensity

universe u v

/-- The intersection data at q = 9 extracted from a degree-d family in Section 4.
The data may come from a surface pairing or the pairing weighted by a power of an ample class. -/
structure DensityIntersectionAtThree (S d : ℕ) (E : Type v)
    [AddCommGroup E] [Module ℝ E] where
  intersection : LinearMap.BilinForm ℝ E
  symmetric : intersection.IsSymm
  frobeniusPullback : E →ₗ[ℝ] E
  vertical : E
  horizontal : E
  divisor : E
  degree : ℕ
  degree_le : degree ≤ d
  verticalDegree : ℝ
  polarizationDegree : ℝ
  verticalDegree_pos : 0 < verticalDegree
  polarizationDegree_pos : 0 < polarizationDegree
  vertical_square : intersection vertical vertical = 0
  horizontal_square : intersection horizontal horizontal = 0
  vertical_horizontal : intersection vertical horizontal = polarizationDegree
  divisor_horizontal : intersection divisor horizontal = (degree : ℝ) * polarizationDegree
  divisor_vertical : intersection divisor vertical = verticalDegree
  divisor_square_nonneg : 0 ≤ intersection divisor divisor
  hodge_index : ∀ a, intersection a vertical = 0 → intersection a horizontal = 0 →
    intersection a a ≤ 0
  pullback_vertical : ∀ a, intersection a (frobeniusPullback vertical) = intersection a vertical
  pullback_horizontal : ∀ a, intersection a (frobeniusPullback horizontal) =
    9 * intersection a horizontal
  pullback_pairing : ∀ a b, intersection (frobeniusPullback a) (frobeniusPullback b) =
    9 * intersection a b
  agreement_contribution : (S : ℝ) * verticalDegree ≤
    intersection divisor (frobeniusPullback divisor)

/-- The weighted intersection data in Section 4 for a finite field of cardinality q. -/
structure DensityIntersectionAtFiniteField (q S d : ℕ) (E : Type v)
    [AddCommGroup E] [Module ℝ E] where
  intersection : LinearMap.BilinForm ℝ E
  symmetric : intersection.IsSymm
  frobeniusPullback : E →ₗ[ℝ] E
  vertical : E
  horizontal : E
  divisor : E
  degree : ℕ
  degree_le : degree ≤ d
  verticalDegree : ℝ
  polarizationDegree : ℝ
  verticalDegree_pos : 0 < verticalDegree
  polarizationDegree_pos : 0 < polarizationDegree
  vertical_square : intersection vertical vertical = 0
  horizontal_square : intersection horizontal horizontal = 0
  vertical_horizontal : intersection vertical horizontal = polarizationDegree
  divisor_horizontal : intersection divisor horizontal = (degree : ℝ) * polarizationDegree
  divisor_vertical : intersection divisor vertical = verticalDegree
  divisor_square_nonneg : 0 ≤ intersection divisor divisor
  hodge_index : ∀ a, intersection a vertical = 0 → intersection a horizontal = 0 →
    intersection a a ≤ 0
  pullback_vertical : ∀ a, intersection a (frobeniusPullback vertical) = intersection a vertical
  pullback_horizontal : ∀ a, intersection a (frobeniusPullback horizontal) =
    (q : ℝ) * intersection a horizontal
  pullback_pairing : ∀ a b, intersection (frobeniusPullback a) (frobeniusPullback b) =
    (q : ℝ) * intersection a b
  agreement_contribution : (S : ℝ) * verticalDegree ≤
    intersection divisor (frobeniusPullback divisor)

/-- The degree-nine specialization of the weighted intersection data. -/
def DensityIntersectionAtFiniteField.atThree {S d : ℕ} {E : Type v}
    [AddCommGroup E] [Module ℝ E] (w : DensityIntersectionAtFiniteField 9 S d E) :
    DensityIntersectionAtThree S d E where
    intersection := w.intersection
    symmetric := w.symmetric
    frobeniusPullback := w.frobeniusPullback
    vertical := w.vertical
    horizontal := w.horizontal
    divisor := w.divisor
    degree := w.degree
    degree_le := w.degree_le
    verticalDegree := w.verticalDegree
    polarizationDegree := w.polarizationDegree
    verticalDegree_pos := w.verticalDegree_pos
    polarizationDegree_pos := w.polarizationDegree_pos
    vertical_square := w.vertical_square
    horizontal_square := w.horizontal_square
    vertical_horizontal := w.vertical_horizontal
    divisor_horizontal := w.divisor_horizontal
    divisor_vertical := w.divisor_vertical
    divisor_square_nonneg := w.divisor_square_nonneg
    hodge_index := w.hodge_index
    pullback_vertical := w.pullback_vertical
    pullback_horizontal := w.pullback_horizontal
    pullback_pairing := w.pullback_pairing
    agreement_contribution := w.agreement_contribution

/-- The weighted intersection inequality for a finite field. -/
theorem DensityIntersectionAtFiniteField.agreement_count_le {q S d : ℕ} {E : Type v}
    [AddCommGroup E] [Module ℝ E] (w : DensityIntersectionAtFiniteField q S d E) (hq : 0 < q) :
    (S : ℝ) ≤ (Real.sqrt q + 1)^2 * (d : ℝ) := by
  have h := agreement_count_le_of_numerical_pullback w.symmetric w.frobeniusPullback
    (by exact_mod_cast hq : (0 : ℝ) < q) w.polarizationDegree_pos w.verticalDegree_pos
    w.vertical_square w.horizontal_square w.vertical_horizontal w.divisor_horizontal
    w.divisor_vertical w.divisor_square_nonneg w.hodge_index w.pullback_vertical
    w.pullback_horizontal w.pullback_pairing w.agreement_contribution
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast w.degree_le) (sq_nonneg _))


/-- A Section 4 intersection witness at q = 9 forces at most sixteen agreement points
per unit of the degree of the family. -/
theorem DensityIntersectionAtThree.agreement_count_le {S d : ℕ} {E : Type v}
    [AddCommGroup E] [Module ℝ E] (w : DensityIntersectionAtThree S d E) :
    S ≤ 16 * d := by
  have h := agreement_count_le_of_numerical_pullback w.symmetric w.frobeniusPullback
    (by norm_num : (0 : ℝ) < 9) w.polarizationDegree_pos w.verticalDegree_pos
    w.vertical_square w.horizontal_square w.vertical_horizontal w.divisor_horizontal
    w.divisor_vertical w.divisor_square_nonneg w.hodge_index w.pullback_vertical
    w.pullback_horizontal w.pullback_pairing w.agreement_contribution
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h9] at h
  have h' : (S : ℝ) ≤ (16 : ℝ) * (w.degree : ℝ) := by norm_num at h ⊢; exact h
  exact (show S ≤ 16 * w.degree by exact_mod_cast h').trans (Nat.mul_le_mul_left _ w.degree_le)

/-- The arithmetic end of the density proof at three. An infinite family contradicts
the intersection estimate whenever the degree lies strictly below D/96. -/
theorem densityBound_at_three_of_agreement_count {X : Scheme.{0}}
    (f : X ⟶ Spec (.of ℚ)) (D S : ℕ) (hcount : D ≤ 6 * S)
    (hIntersection : ∀ d, ¬ (SporadicLifts.pointsOfDegree f d).Finite → S ≤ 16 * d) :
    SporadicLifts.DensityBound f D 96 := by
  intro d hd
  by_contra hInfinite
  have := hIntersection d hInfinite
  omega

/-- From a conditional Section 4 family construction to the precise density hypothesis
needed for Theorem 1.5. No finiteness assertion is assumed beyond the implication that
a hypothetical infinite family yields the listed intersection data. -/
theorem densityBound_at_three_of_intersection_data {X : Scheme.{0}}
    (f : X ⟶ Spec (.of ℚ)) (D S : ℕ) (hcount : D ≤ 6 * S)
    (hSection4 : ∀ d, 96 * d < D → ¬ (SporadicLifts.pointsOfDegree f d).Finite →
      ∃ (E : Type v) (_ : AddCommGroup E) (_ : Module ℝ E),
        Nonempty (DensityIntersectionAtThree S d E)) :
    SporadicLifts.DensityBound f D 96 := by
  intro d hd
  by_contra hInfinite
  obtain ⟨E, _, _, ⟨w⟩⟩ := hSection4 d hd hInfinite
  have := w.agreement_count_le
  omega

#print axioms DensityIntersectionAtThree.agreement_count_le
#print axioms densityBound_at_three_of_agreement_count
#print axioms densityBound_at_three_of_intersection_data

end GonalityDensity
end
