import DensityPicardDivisorLifting
import DensityPicardGeometricDivisorEffectivity
import DensityPicardRepresentability

/-!
# Picard classes and nonspecial charts over the closed point

Every degree-zero class over an algebraically closed residue field lifts:
first add a class of large degree, lift an actual effective representative,
and subtract the same large-degree class. A nonspecial chart of genus
degree has a residue-field point.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry Scheme Scheme.Modules IsLocalRing
open Module (finrank)

namespace GonalityDensity

noncomputable section

universe u

section Field

variable {k : Type u} [Field k] [IsSepClosed k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyIntegral (X ↘ Spec (.of k))]

local notation "S" => Spec (CommRingCat.of k)
local notation "f" => X ↘ Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- A smooth proper geometrically integral curve over a separably closed
field has a line bundle with exactly one section and vanishing `H¹`. -/
theorem exists_nonspecialRankOneOnField :
    ∃ L : InvertibleSheaf X, IsNonspecialRankOneOnField k L.obj := by
  let s := Spec.algebraMap k k
  let Y := pullback s f
  let : Y.Over S := ⟨pullback.fst s f⟩
  have : GeometricallyConnected f := inferInstance
  obtain ⟨M, h₀, h₁⟩ :=
    InvertibleSheaf.exists_groundField_nonspecial_twist (X := X) k (InvertibleSheaf.trivial Y)
  let M' := (InvertibleSheaf.pullback (pullback.snd s f)).obj M
  let e := (SheafOfModules.isInvertible Y).ι.mapIso (InvertibleSheaf.tensorTrivialLeftIso M')
  have hNS := (isNonspecialRankOneOnField_iff_of_iso (k := k) (X := Y) e).mp ⟨h₀, h₁⟩
  have : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace ↥X := quasiSeparatedSpace_of_quasiSeparated f
  have : ConnectedSpace ↥X := GeometricallyConnected.connectedSpace_of_subsingleton f
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : FiniteDimensional k (Cohomology M.obj 1) :=
    finiteDimensional_cohomology_of_smooth_of_connected k M.obj 1
  exact ⟨M, (isNonspecialRankOneOnField_iff_of_isPullback
    (IsPullback.of_hasPullback s f).flip M.obj).mp hNS⟩

end Field

section Relative

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [HenselianLocalRing R]
  [IsAlgClosed (ResidueField R)] {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "s₀" => CommRingCat.localClosedPoint (CommRingCat.of R)
local notation "B" => Over.mk (𝟙 S)
local notation "B₀" => Over.mk s₀
local notation "PicF" => (relativePicardFppfSheaf f)
local notation "Pic" d => (relativePicardDegreeFppfSubfunctor f d)

include π in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- Every degree-zero Picard class over the closed point lifts to a degree-zero
class over the Henselian base, given a base class in degree at least the genus. -/
theorem surjective_reduce_degreeZeroPicard {d : ℕ}
    (hd : residueFibreGenus f (IsLocalRing.closedPoint R) ≤ d)
    (θ : (Pic d).toFunctor.obj (op B)) :
    Function.Surjective
      ((Pic 0).toFunctor.map (Over.mkIdTerminal.from B₀).op) := by
  classical
  let c : B₀ ⟶ B := Over.mkIdTerminal.from B₀
  intro z
  let z₀ : (PicF).obj.obj (op B₀) := z.val
  let θB : (PicF).obj.obj (op B) := θ.val
  let θ₀ := (PicF).obj.map c.op θB
  have hθ₀ : θ₀ ∈ (Pic d).obj (op B₀) := (Pic d).map c.op θ.property
  have hzθ : z₀ + θ₀ ∈ (Pic d).obj (op B₀) := by
    have h := add_mem_relativePicardDegreeFppfSubfunctor_obj f z.property hθ₀
    simpa only [zero_add] using h
  have hgen : residueFibreGenus f (s₀ (default : Spec (.of (ResidueField R)))) ≤ d := by
    rw [CommRingCat.localClosedPoint_apply]
    exact hd
  obtain ⟨D, hD⟩ := exists_effectiveDivisor_of_geometric_picardDegree s₀ hgen (z₀ + θ₀) hzθ
  have hreps (n : ℕ) : ∃ H : Over S,
      Nonempty ((relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy H) := by
    obtain ⟨H, hH⟩ := degreeDivisor_isRepresentable_of_finite_to_projectiveLine π n
    exact ⟨H, hH⟩
  choose H hH using hreps
  let r (n : ℕ) := (hH n).some
  obtain ⟨E, hE⟩ := surjective_reduce_degreeDivisor (.of R) f H r d D
  have hc : (Over.homMk s₀ (Category.comp_id _) : B₀ ⟶ B) = c :=
    Over.mkIdTerminal.hom_ext _ _
  change (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map
    (Over.homMk s₀ (Category.comp_id _) : B₀ ⟶ B).op E = D at hE
  rw [hc] at hE
  let b := effectiveDivisorPicardClass f E
  have hb : b ∈ (Pic d).obj (op B) := effectiveDivisorPicardClass_mem_degree f E
  have hb₀ : b - θB ∈ (Pic 0).obj (op B) := by
    have h := sub_mem_relativePicardDegreeFppfSubfunctor_obj f hb θ.property
    simpa only [sub_self] using h
  refine ⟨⟨b - θB, hb₀⟩, Subtype.ext ?_⟩
  change (PicF).obj.map c.op (b - θB) = z₀
  rw [map_sub]
  change (PicF).obj.map c.op (effectiveDivisorPicardClass f E) - θ₀ = z₀
  rw [effectiveDivisorPicardClass_map, hE, hD, add_sub_cancel_right]

include π in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- The relative nonspecial chart in the genus degree has a rational point
over the algebraically closed residue field. -/
theorem nonempty_closedFibre_nonspecialDegreeDivisorOpen
    {d : ℕ} {H : Over S}
    (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)
    (hd : residueFibreGenus f (IsLocalRing.closedPoint R) = d) :
    Nonempty (B₀ ⟶ Over.mk ((nonspecialDegreeDivisorOpen π r).ι ≫ H.hom)) := by
  let K := ResidueField R
  let s := Spec.algebraMap R K
  let Y := pullback s f
  let : Y.Over (Spec (.of K)) := ⟨pullback.fst s f⟩
  let q := Y ↘ Spec (.of K)
  have hq : IsPullback (pullback.snd s f) q f s := (IsPullback.of_hasPullback s f).flip
  have : IsProper q := MorphismProperty.of_isPullback hq inferInstance
  have : SmoothOfRelativeDimension 1 q := MorphismProperty.of_isPullback hq inferInstance
  have : GeometricallyIntegral q := MorphismProperty.of_isPullback hq inferInstance
  have hgen : finrank K (Cohomology (InvertibleSheaf.trivial Y).obj 1) = d := by
    rw [← residueFibreGenus_eq_finrank_of_field (k := K) (C := Y) default,
      residueFibreGenus_eq_of_isPullback hq]
    change residueFibreGenus f (s₀ (default : Spec (.of K))) = d
    rw [CommRingCat.localClosedPoint_apply]
    exact hd
  obtain ⟨L, hL⟩ := exists_nonspecialRankOneOnField (k := K) (X := Y)
  obtain ⟨a, _⟩ := exists_nonspecialDegreeDivisorOpen_lift_of_fieldBase π r hgen L hL
  exact ⟨a⟩

end Relative

#print axioms exists_nonspecialRankOneOnField
#print axioms surjective_reduce_degreeZeroPicard
#print axioms nonempty_closedFibre_nonspecialDegreeDivisorOpen

end
end GonalityDensity
