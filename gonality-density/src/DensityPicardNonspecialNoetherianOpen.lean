import DensityPicardChartOpenDescent
import DensityPicardNonspecialResidueGenus

/-!
# Uniform chart lifts over Noetherian models

For an actual line bundle on a locally Noetherian test of a constant-genus
family, the entire nonspecial locus lifts to the Hilbert chart. Its open-lift
criterion holds for arbitrary maps into the test, without Noetherian
hypotheses on their sources.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open Scheme

namespace GonalityDensity

noncomputable section

universe u

/-- The actual fppf Picard class of a line bundle on a test curve. -/
def lineBundlePicardClass {X S : Scheme.{u}} (f : X ⟶ S) {T : Over S}
    (L : InvertibleSheaf (pullback T.hom f)) :
    (relativePicardFppfSheaf f).obj.obj (op T) :=
  (relativePicardToFppfSheaf f).app (op T)
    (relativePicardAddPresheafMk f (op T) (LineBundleClass.mk L))

theorem lineBundlePicardClass_map {X S : Scheme.{u}} (f : X ⟶ S) {T A : Over S}
    (g : A ⟶ T) (L : InvertibleSheaf (pullback T.hom f)) :
    (relativePicardFppfSheaf f).obj.map g.op (lineBundlePicardClass f L) =
      lineBundlePicardClass f ((InvertibleSheaf.pullback ((Over.pullback f).map g).left).obj L) := by
  simp only [lineBundlePicardClass, ← NatTrans.naturality_apply,
    relativePicardAddPresheaf_map_mk, Quiver.Hom.unop_op, LineBundleClass.pullback_mk]

section Chart

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]
  {d : ℕ} {H : Over (Spec (.of R))}
  (r : (relativeEffectiveCartierDegreeSubfunctor (C ↘ Spec (.of R)) d).toFunctor.RepresentableBy H)

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "W_D" => nonspecialDegreeDivisorOpen π r
local notation "H_W" => Over.mk (Scheme.Opens.ι W_D ≫ Over.hom H)
local notation "Pic" => relativePicardFppfSheaf f
local notation "e" => nonspecialDegreeDivisorOpen_class π r

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem exists_chart_lift_of_noetherian_affine {A : Type u} [CommRing A] [IsNoetherianRing A]
    (s : Spec (.of A) ⟶ S) (L : InvertibleSheaf (pullback s f))
    (hd : ∀ t : (Spec (.of A)), residueFibreGenus (pullback.fst s f) t = d)
    (hL : ∀ t : (Spec (.of A)), IsNonspecialRankOneAt (pullback.fst s f) L.obj t) :
    ∃ a : Over.mk s ⟶ H_W, (Pic).obj.map a.op e = lineBundlePicardClass f L := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective s
  let : Algebra R A := a.hom.toAlgebra
  let V : Over S := Over.mk (Spec.algebraMap R A)
  let p : V ⟶ V := 𝟙 V
  obtain ⟨b, hb, _⟩ :=
    existsUnique_nonspecialDegreeDivisorOpen_lift_of_affine_fppf_rep (A := A) (T := V) π r p
      (lineBundlePicardClass f L) L (by
        change (Pic).obj.map (𝟙 V).op _ = _
        rw [op_id]
        exact ConcreteCategory.congr_hom ((Pic).obj.map_id (op V)) (lineBundlePicardClass f L)) hL (fun t ↦ by
          have h := eulerDegree_residueFibre_eq_genus_of_nonspecialRankOne
            (pullback.fst (Spec.algebraMap R A) f) L t (hL t)
          exact h.trans (congrArg (fun n : ℕ ↦ (n : ℤ)) (hd t)))
  exact ⟨b, hb⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- For an actual line bundle on a locally Noetherian test of a constant-genus
family, its nonspecial locus is open and detects liftability of its Picard
class after every test change. -/
theorem exists_open_nonspecialDegreeDivisor_lift_of_noetherian_model
    {T : Over S} [IsLocallyNoetherian T.left]
    (hd : ∀ x : S, residueFibreGenus f x = d)
    (L : InvertibleSheaf (pullback T.hom f)) :
    ∃ U : T.left.Opens, ∀ {B : Over S} (g : B ⟶ T),
      (∃ a : B ⟶ H_W, (Pic).obj.map a.op e = (Pic).obj.map g.op (lineBundlePicardClass f L)) ↔
        Set.range g.left ⊆ (U : Set T.left) := by
  classical
  let q := pullback.fst T.hom f
  have : IsProper q := inferInstanceAs (IsProper (pullback.fst T.hom f))
  have : SmoothOfRelativeDimension 1 q := inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst T.hom f))
  have : GeometricallyIntegral q := inferInstanceAs (GeometricallyIntegral (pullback.fst T.hom f))
  let U : T.left.Opens := ⟨{t : T.left | IsNonspecialRankOneAt q L.obj t},
    isOpen_isNonspecialRankOneAt_of_finite_to_projectiveLine π
      (IsPullback.of_hasPullback T.hom f).flip L⟩
  let V : Over S := Over.mk (U.ι ≫ T.hom)
  let j : V ⟶ T := Over.homMk U.ι rfl
  have : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian U.ι
  have hCov (x : V.left) := exists_isAffineOpen_mem_and_subset (X := V.left)
    (U := ⊤) (x := x) (Opens.mem_top _)
  choose O hO hmem _ using hCov
  let A (x : V.left) := ↥Γ(V.left, O x)
  let a₀ (x : V.left) : Spec (.of (A x)) ⟶ V.left := (hO x).fromSpec
  let Q (x : V.left) : Over S := Over.mk (a₀ x ≫ V.hom)
  let p (x : V.left) : Q x ⟶ V := Over.homMk (a₀ x) rfl
  have hpNS (x : V.left) : ∃ a : Q x ⟶ H_W,
      (Pic).obj.map a.op e = (Pic).obj.map (p x).op ((Pic).obj.map j.op (lineBundlePicardClass f L)) := by
    have : IsNoetherianRing (A x) := IsLocallyNoetherian.component_noetherian ⟨O x, hO x⟩
    let b := p x ≫ j
    let LX := (InvertibleSheaf.pullback ((Over.pullback f).map b).left).obj L
    have H₀ : IsPullback ((Over.pullback f).map b).left
        (pullback.fst (Q x).hom f) q b.left := Over.isPullback_pullback_map_left f b
    have hbase (t : (Spec (.of (A x)))) :
        residueFibreGenus (pullback.fst (Q x).hom f) t = d :=
      (residueFibreGenus_eq_of_isPullback
        (IsPullback.of_hasPullback (Q x).hom f).flip t).trans (hd ((Q x).hom t))
    have hNS (t : (Spec (.of (A x)))) :
        IsNonspecialRankOneAt (pullback.fst (Q x).hom f) LX.obj t := by
      apply (isNonspecialRankOneAt_iff_of_isPullback H₀ L.obj t).mpr
      have hm : j.left ((p x).left t) ∈ U := ((p x).left t).2
      exact hm
    obtain ⟨a, ha⟩ := exists_chart_lift_of_noetherian_affine π r (Q x).hom LX hbase hNS
    refine ⟨a, ?_⟩
    rw [← Functor.map_comp_apply, ← op_comp, lineBundlePicardClass_map]
    exact ha
  have hCover : Sieve.ofArrows Q p ∈ (Scheme.fppfTopology.over S) V := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    refine (Scheme.ofArrows_mem_precoverage_iff (@Flat ⊓ @LocallyOfFinitePresentation)).mpr
      ⟨?_, fun x ↦ ?_⟩
    · intro x
      refine ⟨x, ?_⟩
      change x ∈ Set.range (hO x).fromSpec
      rw [(hO x).range_fromSpec]
      exact hmem x
    · have : IsOpenImmersion (p x).left := inferInstanceAs (IsOpenImmersion (hO x).fromSpec)
      exact ⟨inferInstance, inferInstance⟩
  obtain ⟨v, hv, _⟩ := existsUnique_nonspecialDegreeDivisorOpen_lift_of_fppf_sieve π r
    ((Pic).obj.map j.op (lineBundlePicardClass f L)) hCover (by
      intro B b hb
      obtain ⟨i, c, hc⟩ := Sieve.ofArrows.exists hb
      obtain ⟨a, ha⟩ := hpNS i
      refine ⟨c ≫ a, ?_⟩
      rw [hc, op_comp, Functor.map_comp_apply, op_comp, Functor.map_comp_apply, ha])
  refine ⟨U, fun {B} g ↦ ?_⟩
  constructor
  · rintro ⟨a, ha⟩ _ ⟨t, rfl⟩
    rw [nonspecialDegreeDivisorOpen_class_map, effectiveDivisorPicardClass_eq_associatedLineBundle,
      lineBundlePicardClass_map] at ha
    let b := a ≫ genusDivisorOpenInclusion W_D
    have hR : Set.range b.left ⊆ (W_D : Set H.left) := by
      rintro _ ⟨x, rfl⟩
      exact (a.left x).2
    let LB := (InvertibleSheaf.pullback ((Over.pullback f).map g).left).obj L
    have hB := (range_subset_nonspecialDegreeDivisorOpen_iff π r b).mp hR t
    have hNS := (isNonspecialRankOneAt_iff_of_fppfPicard_class f
      (effectiveDivisorAssociatedLineBundle f (r.homEquiv b)) LB ha t).mp hB
    have H₀ : IsPullback ((Over.pullback f).map g).left
        (pullback.fst B.hom f) q g.left := Over.isPullback_pullback_map_left f g
    exact (isNonspecialRankOneAt_iff_of_isPullback H₀ L.obj t).mp hNS
  · intro hg
    have hR : Set.range g.left ⊆ Set.range U.ι := by
      rw [U.range_ι]
      exact hg
    let b₀ := IsOpenImmersion.lift U.ι g.left hR
    have hb₀ : b₀ ≫ U.ι = g.left := IsOpenImmersion.lift_fac _ _ _
    let b : B ⟶ V := Over.homMk b₀ (by
      change b₀ ≫ U.ι ≫ T.hom = B.hom
      rw [← Category.assoc, hb₀]
      exact Over.w g)
    have hb : b ≫ j = g := Over.OverMorphism.ext hb₀
    refine ⟨b ≫ v, ?_⟩
    rw [op_comp, Functor.map_comp_apply, hv, ← Functor.map_comp_apply, ← op_comp, hb]

end Chart

#print axioms exists_open_nonspecialDegreeDivisor_lift_of_noetherian_model

end
end GonalityDensity
