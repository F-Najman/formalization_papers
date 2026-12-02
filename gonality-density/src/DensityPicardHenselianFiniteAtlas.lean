import DensityPicardTranslatedAtlasTransition
import DensityPicardSpecializationLifting

/-!
# A finite translated Abel atlas over the strict-Henselian base

On the geometric closed fibre, each divisor class moves into one fixed
nonspecial chart after translation by an effective divisor class. The
actual translating divisors lift by smoothness. Properness and
compactness give a finite family of such translations.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry Scheme Scheme.Modules IsLocalRing
open Module (finrank)

namespace GonalityDensity

noncomputable section

universe u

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
local notation "P" n => relativePicardDegreeFppfSubfunctor f n

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The nonspecial genus-degree chart has a point on each algebraically
closed field-valued fibre of the original curve. -/
theorem nonempty_nonspecialDegreeDivisorOpen_of_algebraicallyClosedPoint
    {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
    (hd : residueFibreGenus f (s default) = d) : Nonempty (Over.mk s ⟶ H_W) := by
  obtain ⟨g, rfl⟩ := Spec.map_surjective s
  let : Algebra R K := g.hom.toAlgebra
  let s := Spec.algebraMap R K
  let Y := pullback s f
  let q := pullback.fst s f
  let : Y.Over (Spec (.of K)) := ⟨q⟩
  have hb : IsPullback (pullback.snd s f) q f s := (IsPullback.of_hasPullback s f).flip
  have : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback hb inferInstance
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback hb inferInstance
  have : GeometricallyIntegral (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback hb inferInstance
  have hgen : finrank K (Cohomology (InvertibleSheaf.trivial Y).obj 1) = d := by
    rw [← residueFibreGenus_eq_finrank_of_field (k := K) (C := Y) default]
    change residueFibreGenus q default = d
    rw [residueFibreGenus_eq_of_isPullback hb]
    exact hd
  obtain ⟨L, hL⟩ := exists_nonspecialRankOneOnField (k := K) (X := Y)
  obtain ⟨a, _⟩ := exists_nonspecialDegreeDivisorOpen_lift_of_fieldBase π r hgen L hL
  exact ⟨a⟩

section Henselian

variable {A : Type u} [CommRing A] [HenselianLocalRing A]
  (b : Spec (.of A) ⟶ Spec (.of R))

local notation "S_A" => Spec (CommRingCat.of A)
local notation "B" => Over.mk b
local notation "c" => CommRingCat.localClosedPoint (CommRingCat.of A)
local notation "B₀" => Over.mk (c ≫ b)

private abbrev closedArrow : B₀ ⟶ B := Over.homMk c rfl

set_option backward.isDefEq.respectTransparency false in
omit [IsNoetherianRing R] in
private theorem exists_lift_atlasDivisor_of_smooth [Smooth H.hom] (a : B₀ ⟶ H) :
    ∃ t : B ⟶ H, closedArrow b ≫ t = a := by
  let q := pullback.fst b H.hom
  let y := pullback.lift c a.left (Over.w a).symm
  have hy : y ≫ q = c := pullback.lift_fst _ _ _
  have : Smooth q := inferInstanceAs (Smooth (pullback.fst b H.hom))
  obtain ⟨v, hv, hcv⟩ := exists_lift_localClosedPoint_of_smooth (.of A) q y hy
  have hw : (v ≫ pullback.snd b H.hom) ≫ H.hom = b := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hv, Category.id_comp]
  refine ⟨Over.homMk (v ≫ pullback.snd b H.hom) hw, Over.OverMorphism.ext ?_⟩
  change c ≫ v ≫ pullback.snd b H.hom = a.left
  rw [← Category.assoc, hcv, pullback.lift_snd]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Finitely many genuine relative degree-genus divisors suffice to
translate the nonspecial chart into a cover after strict Henselian base
change. The chosen sections are suitable for finite-stage descent. -/
theorem exists_finite_translatedNonspecial_cover_of_henselian
    [IsAlgClosed (ResidueField A)]
    (hd : ∀ x : S, residueFibreGenus f x = d) :
    ∃ (ι : Type u) (_ : Finite ι) (t : ∀ _ : Option ι, B ⟶ H),
      translatedAtlasCoverOpen π r hd B t = ⊤ := by
  classical
  have : IsProper H.hom := isProper_singleDegreeDivisorRepresentative f d r
  have : Smooth H.hom := smooth_singleDegreeDivisorRepresentative f
    (degreeDivisor_isRepresentable_of_finite_to_projectiveLine π) d r
  let q := pullback.fst b H.hom
  have : IsProper q := inferInstanceAs (IsProper (pullback.fst b H.hom))
  let W := atlasDivisorTest H B
  let j := atlasDivisorProjection H B
  let p := atlasBaseProjection H B
  let c' := closedArrow b
  obtain ⟨a₀⟩ := nonempty_nonspecialDegreeDivisorOpen_of_algebraicallyClosedPoint π r
    (c ≫ b) (hd _)
  let e := nonspecialDegreeDivisorOpen_class π r
  let x₀ : (Pic).obj.obj (op B₀) := (Pic).obj.map a₀.op e
  have hx₀ : x₀ ∈ (P d).obj (op B₀) :=
    (P d).map a₀.op (effectiveDivisorPicardClass_mem_degree f _)
  obtain ⟨D, _⟩ := exists_lift_atlasDivisor_of_smooth b
    (a₀ ≫ genusDivisorOpenInclusion W_D)
  let U (E : B ⟶ H) := nonspecialPicardClassOpen π r hd (translatedAtlasTestClass r B D E)
  have hU : (⨆ E, U E) = ⊤ := by
    apply opens_eq_top_of_covers_localClosedFibre_rational q
    intro a ha
    let a' : B₀ ⟶ W := Over.homMk a (by
      change a ≫ pullback.snd b H.hom ≫ H.hom = c ≫ b
      rw [← pullback.condition, ← Category.assoc, ha])
    have hap : a' ≫ p = c' := Over.OverMorphism.ext ha
    let y := atlasDivisorClass r (a' ≫ j)
    let z := atlasDivisorClass r (c' ≫ D)
    let v := x₀ - y + z
    have hy : y ∈ (P d).obj (op B₀) := effectiveDivisorPicardClass_mem_degree f _
    have hz : z ∈ (P d).obj (op B₀) := effectiveDivisorPicardClass_mem_degree f _
    have hv : v ∈ (P d).obj (op B₀) := by
      have h₀ : x₀ - y ∈ (P 0).obj (op B₀) := by
        simpa only [sub_self] using sub_mem_relativePicardDegreeFppfSubfunctor_obj f hx₀ hy
      simpa only [zero_add] using add_mem_relativePicardDegreeFppfSubfunctor_obj f h₀ hz
    obtain ⟨L, hL⟩ := exists_effectiveDivisor_of_geometric_picardDegree (c ≫ b) (hd _).le v hv
    let t := r.homEquiv.symm L
    obtain ⟨E, hE⟩ := exists_lift_atlasDivisor_of_smooth b t
    have hEc : atlasDivisorClass r (c' ≫ E) = v := by
      rw [hE, atlasDivisorClass, Equiv.apply_symm_apply]
      exact hL
    have hab : (Pic).obj.map a'.op (translatedAtlasTestClass r B D E) = x₀ := by
      rw [translatedAtlasTestClass, map_add, map_sub, atlasDivisorClass_map, atlasDivisorClass_map,
        atlasDivisorClass_map, ← Category.assoc, ← Category.assoc, hap, hEc]
      change y - z + (x₀ - y + z) = x₀
      abel
    exact Opens.mem_iSup.mpr ⟨E, (nonspecialPicardClassOpen_range_iff π r hd _ a').mp
      ⟨a₀, hab.symm⟩ ⟨(default : Spec (.of (ResidueField A))), rfl⟩⟩
  have : CompactSpace W.left := QuasiCompact.compactSpace_of_compactSpace q
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun E : B ⟶ H ↦ (U E : Set W.left)) (fun E ↦ (U E).isOpen)
    (by
      intro x _
      have hx : x ∈ (⨆ E, U E) := by rw [hU]; trivial
      obtain ⟨E, hE⟩ := Opens.mem_iSup.mp hx
      exact Set.mem_iUnion.mpr ⟨E, hE⟩)
  let ι := {E : B ⟶ H // E ∈ F}
  let t : Option ι → (B ⟶ H) := fun i ↦ i.elim D Subtype.val
  refine ⟨ι, inferInstance, t, top_unique ?_⟩
  intro x _
  have hx := hF (Set.mem_univ x)
  obtain ⟨E, hEF, hxE⟩ := Set.mem_iUnion₂.mp hx
  exact Opens.mem_iSup.mpr ⟨⟨E, hEF⟩, hxE⟩

end Henselian

#print axioms nonempty_nonspecialDegreeDivisorOpen_of_algebraicallyClosedPoint
#print axioms exists_finite_translatedNonspecial_cover_of_henselian

end
end GonalityDensity
