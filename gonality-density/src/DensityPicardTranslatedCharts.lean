import DensityPicardChartGluing
import TauCeti.AlgebraicGeometry.PicardFunctor.NonspecialTranslate
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Picard

/-!
# Covering the relative Picard sheaf by translates of an open chart

The translated chart opens cover all test schemes if they cover the points
over algebraically closed fields. The covering uses the actual Picard fppf
sheaf and includes nonreduced test schemes.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Module (finrank)

namespace GonalityDensity

noncomputable section

universe u

variable {S X : Scheme.{u}} (f : X ⟶ S)

local notation "Pic" => relativePicardFppfSheaf f
private abbrev PicardAt (T : Over S) : Type (u + 1) := (relativePicardFppfSheaf f).obj.obj (op T)

local notation "PicAt" => PicardAt f

/-- Pull a section of the relative Picard fppf sheaf over the base back to a test scheme. -/
def picardBaseClass (b : PicAt (Over.mk (𝟙 S))) (T : Over S) : PicAt T :=
  (Pic).obj.map (Over.mkIdTerminal.from T).op b

theorem picardBaseClass_map (b : PicAt (Over.mk (𝟙 S))) {V T : Over S} (g : V ⟶ T) :
    (Pic).obj.map g.op (picardBaseClass f b T) = picardBaseClass f b V := by
  rw [picardBaseClass, ← Functor.map_comp_apply, ← op_comp]
  exact congrArg (fun g : V ⟶ Over.mk (𝟙 S) ↦ (Pic).obj.map g.op b)
    (Over.mkIdTerminal.hom_ext _ _)

/-- Covering over algebraically closed fields supplies the Zariski-covering hypothesis
for a family of actual relative Picard charts. -/
theorem hasPicardScheme_of_open_charts_geometric_cover {ι : Type u} {H : ι → Over S}
    (e : ∀ i, PicAt (H i))
    (hmono : ∀ i (T : Over S), Function.Injective (fun g : T ⟶ H i ↦ (Pic).obj.map g.op (e i)))
    (hopen : ∀ i (T : Over S) (z : PicAt T), ∃ U : T.left.Opens,
      ∀ {V : Over S} (g : V ⟶ T),
        (∃ h : V ⟶ H i, (Pic).obj.map h.op (e i) = (Pic).obj.map g.op z) ↔
          Set.range g.left ⊆ (U : Set T.left))
    (hcover : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
      (z : PicAt (Over.mk s)),
        ∃ (i : ι) (g : Over.mk s ⟶ H i), (Pic).obj.map g.op (e i) = z) :
    HasPicardScheme f := by
  apply hasPicardScheme_of_open_charts f e hmono hopen
  intro T z x
  let K := AlgebraicClosure (T.left.residueField x)
  let τ : Spec (.of K) ⟶ T.left :=
    Spec.algebraMap (T.left.residueField x) K ≫ T.left.fromSpecResidueField x
  let V := Over.mk (τ ≫ T.hom)
  let g : V ⟶ T := Over.homMk τ rfl
  obtain ⟨i, a, ha⟩ := hcover K V.hom ((Pic).obj.map g.op z)
  obtain ⟨U, hU⟩ := hopen i T z
  obtain ⟨η⟩ : Nonempty (Spec (.of K)) := inferInstance
  have hx : τ η = x :=
    (Scheme.Hom.comp_apply _ _ η).trans (T.left.fromSpecResidueField_apply x _)
  have hmem : x ∈ U := (hU g).mp ⟨a, ha⟩ ⟨η, hx⟩
  let j : Over.mk (U.ι ≫ T.hom) ⟶ T := Over.homMk U.ι rfl
  have hj : Set.range j.left ⊆ (U : Set T.left) := by
    change Set.range U.ι ⊆ (U : Set T.left)
    rw [U.range_ι]
  obtain ⟨b, hb⟩ := (hU j).mpr hj
  exact ⟨U, i, b, hmem, hb.symm⟩

/-- A single nonspecial chart, with a small family of twists from the base, yields
the Picard scheme if every geometric class has a twist in the chart. -/
theorem hasPicardScheme_of_translated_open_chart {ι : Type u} {H : Over S}
    (c : PicAt H) (b : ι → PicAt (Over.mk (𝟙 S)))
    (hmono : ∀ (T : Over S), Function.Injective (fun g : T ⟶ H ↦ (Pic).obj.map g.op c))
    (hopen : ∀ (T : Over S) (z : PicAt T), ∃ U : T.left.Opens,
      ∀ {V : Over S} (g : V ⟶ T), (∃ h : V ⟶ H, (Pic).obj.map h.op c = (Pic).obj.map g.op z) ↔
        Set.range g.left ⊆ (U : Set T.left))
    (hcover : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
      (z : PicAt (Over.mk s)),
      ∃ (i : ι) (g : Over.mk s ⟶ H),
        (Pic).obj.map g.op c = z + picardBaseClass f (b i) (Over.mk s)) :
    HasPicardScheme f := by
  let e (i : ι) : PicAt H := c - picardBaseClass f (b i) H
  have he (i : ι) {T : Over S} (g : T ⟶ H) :
      (Pic).obj.map g.op (e i) = (Pic).obj.map g.op c - picardBaseClass f (b i) T := by
    dsimp only [e]
    rw [map_sub, picardBaseClass_map]
  apply hasPicardScheme_of_open_charts_geometric_cover f e
  · intro i T g h hgh
    apply hmono T
    change (Pic).obj.map g.op _ = (Pic).obj.map h.op _
    change (Pic).obj.map g.op (e i) = (Pic).obj.map h.op (e i) at hgh
    rw [he, he] at hgh
    exact sub_left_injective hgh
  · intro i T z
    obtain ⟨U, hU⟩ := hopen T (z + picardBaseClass f (b i) T)
    refine ⟨U, fun {V} g ↦ ?_⟩
    rw [← hU g]
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨h, ?_⟩
      rw [he] at hh
      rw [map_add, picardBaseClass_map]
      exact sub_eq_iff_eq_add.mp hh
    · rintro ⟨h, hh⟩
      refine ⟨h, ?_⟩
      rw [he, hh, map_add, picardBaseClass_map, add_sub_cancel_right]
  · intro K _ _ s z
    obtain ⟨i, g, hg⟩ := hcover K s z
    exact ⟨i, g, by rw [he, hg, add_sub_cancel_right]⟩

#print axioms hasPicardScheme_of_open_charts_geometric_cover
#print axioms hasPicardScheme_of_translated_open_chart


section CurveOverField

variable {k : Type u} [Field k] [IsSepClosed k] {C : Scheme.{u}}
  [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))]

local notation "c" => C ↘ Spec (CommRingCat.of k)

variable (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]

local notation "s" => Spec.algebraMap k K
local notation "C_K" => pullback s c

local instance : (C_K).Over (Spec (.of K)) := ⟨pullback.fst s c⟩

/-- Every geometric point of the actual fppf Picard functor of a curve over a separably
closed field has a nonspecial rank-one translate by the class of a ground-field line bundle. -/
theorem exists_nonspecial_fppfPicard_translate
    (z : (relativePicardFppfSheaf c).obj.obj (op (Over.mk s))) :
    ∃ (M : InvertibleSheaf C) (N : InvertibleSheaf C_K),
      finrank K (Scheme.Modules.Cohomology N.obj 0) = 1 ∧
      Subsingleton (Scheme.Modules.Cohomology N.obj 1) ∧
      (relativePicardToFppfSheaf c).app (op (Over.mk s))
        (relativePicardAddPresheafMk c (op (Over.mk s)) (LineBundleClass.mk N)) =
        z + picardBaseClass c
          (picardSheafPoints.ofLineBundleClass c (Additive.ofMul (LineBundleClass.mk M)))
          (Over.mk s) := by
  obtain ⟨a, ha⟩ := exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed c s z
  obtain ⟨M, N, h₀, h₁, hN⟩ := exists_nonspecial_groundField_translate (X := C) K
    (QuotientGroup.mk a)
  refine ⟨M, N, h₀, h₁, ?_⟩
  let p : LineBundleClass C_K := LineBundleClass.pullback (pullback.snd s c) (LineBundleClass.mk M)
  change (QuotientGroup.mk (LineBundleClass.mk N) : (relativePicardPresheaf c).obj (op (Over.mk s))) =
    QuotientGroup.mk a * QuotientGroup.mk p at hN
  rw [← QuotientGroup.mk_mul] at hN
  have hh := congrArg
    (fun q : (relativePicardPresheaf c).obj (op (Over.mk s)) ↦
      (relativePicardToFppfSheaf c).app (op (Over.mk s)) (Additive.ofMul q)) hN
  change (relativePicardToFppfSheaf c).app (op (Over.mk s))
    (relativePicardAddPresheafMk c (op (Over.mk s)) (LineBundleClass.mk N)) =
    (relativePicardToFppfSheaf c).app (op (Over.mk s))
    (relativePicardAddPresheafMk c (op (Over.mk s)) (a * p)) at hh
  rw [relativePicardAddPresheafMk_mul, map_add, ha] at hh
  change _ = z + (relativePicardFppfSheaf c).obj.map
    (Over.mkIdTerminal.from (Over.mk s)).op
      (picardSheafPoints.ofLineBundleClass c (Additive.ofMul (LineBundleClass.mk M)))
  rw [picardSheafPoints.map_ofLineBundleClass, toMul_ofMul]
  exact hh

/-- For a smooth proper geometrically connected curve over a separably closed field, the
open nonspecial chart only needs to lift the nonspecial classes on geometric fibres. All
geometric classes are covered by a small family of ground-field twists of this chart. -/
theorem hasPicardScheme_of_nonspecial_open_chart {H : Over (Spec (.of k))}
    (e : (relativePicardFppfSheaf c).obj.obj (op H))
    (hmono : ∀ (T : Over (Spec (.of k))), Function.Injective
      (fun g : T ⟶ H ↦ (relativePicardFppfSheaf c).obj.map g.op e))
    (hopen : ∀ (T : Over (Spec (.of k))) (z : (relativePicardFppfSheaf c).obj.obj (op T)),
      ∃ U : T.left.Opens, ∀ {V : Over (Spec (.of k))} (g : V ⟶ T),
        (∃ h : V ⟶ H, (relativePicardFppfSheaf c).obj.map h.op e =
          (relativePicardFppfSheaf c).obj.map g.op z) ↔ Set.range g.left ⊆ (U : Set T.left))
    (hrank : ∀ (F : Type u) [Field F] [Algebra k F] [IsAlgClosed F],
      let t := Spec.algebraMap k F
      letI : (pullback t c).Over (Spec (.of F)) := ⟨pullback.fst t c⟩
      ∀ (L : InvertibleSheaf (pullback t c)),
        finrank F (Scheme.Modules.Cohomology L.obj 0) = 1 →
        Subsingleton (Scheme.Modules.Cohomology L.obj 1) →
          ∃ g : Over.mk t ⟶ H, (relativePicardFppfSheaf c).obj.map g.op e =
            (relativePicardToFppfSheaf c).app (op (Over.mk t))
              (relativePicardAddPresheafMk c (op (Over.mk t)) (LineBundleClass.mk L))) :
    HasPicardScheme c := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 _
  have : GeometricallyIntegral c := inferInstance
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  have : C.IsCurveOver k := Scheme.IsCurveOver.of_smooth k C
  have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian k C
  have : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    isDiscreteValuationRing_stalk_of_smooth k
  have : Small.{u} (LineBundleClass C) :=
    small_of_surjective (SchemeWeilDivisor.toLineBundleClass_surjective
      (Scheme.IsCurveOver.coheight_le_one (k := k) (X := C)))
  let b (i : Shrink (LineBundleClass C)) :=
    picardSheafPoints.ofLineBundleClass c (Additive.ofMul ((equivShrink (LineBundleClass C)).symm i))
  apply hasPicardScheme_of_translated_open_chart c e b hmono hopen
  intro K _ _ t z
  obtain ⟨a, rfl⟩ := Spec.map_surjective t
  let : Algebra k K := a.hom.toAlgebra
  obtain ⟨M, L, h₀, h₁, he⟩ := exists_nonspecial_fppfPicard_translate K z
  obtain ⟨g, hg⟩ := hrank K L h₀ h₁
  refine ⟨equivShrink (LineBundleClass C) (LineBundleClass.mk M), g, ?_⟩
  change (relativePicardFppfSheaf c).obj.map g.op e = z + picardBaseClass c
    (b (equivShrink (LineBundleClass C) (LineBundleClass.mk M))) (Over.mk (Spec.algebraMap k K))
  dsimp only [b]
  rw [Equiv.symm_apply_apply]
  exact hg.trans he

end CurveOverField

#print axioms exists_nonspecial_fppfPicard_translate
#print axioms hasPicardScheme_of_nonspecial_open_chart

end

end GonalityDensity
