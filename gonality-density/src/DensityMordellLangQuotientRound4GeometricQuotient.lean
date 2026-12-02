import DensityMordellLangQuotientRound4SaturatedChart
import DensityMordellLangQuotientRound4RepresentedChart
import DensityMordellLangQuotientRound4QuotientGluing
import DensityMordellLangQuotientRound4TranslatedCover
import DensityMordellLangQuotientRound4ProjectionCharts

/-!
# The geometric quotient sheaf of an abelian subvariety
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u v

section Group

variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D] [BraidedCategory D]
  {C J T : D} [GrpObj J] [IsCommMonObj J]

set_option backward.isDefEq.respectTransparency false in
private theorem translate_coset_iff (i : C ⟶ J) (c : 𝟙_ D ⟶ J) (a b : T ⟶ J)
    (d : T ⟶ C) :
    b ≫ (leftTranslation c).hom = (d ≫ i) * (a ≫ (leftTranslation c).hom) ↔ b = (d ≫ i) * a := by
  rw [comp_leftTranslation_hom, comp_leftTranslation_hom, _root_.mul_left_comm (d ≫ i)]
  constructor
  · exact mul_left_cancel
  · exact congrArg ((toUnit T ≫ c) * ·)

end Group

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "E" => 𝟙_ (Over B)

set_option backward.isDefEq.respectTransparency false in
theorem abelianCosetRelation_iff {J C : AbelianVariety k} (i : C.toOver ⟶ J.toOver)
    {T : Over B} (a b : T ⟶ J.toOver) :
    Rel.ofPairHom (cosetSliceFst i (𝟙 J.toOver)) (cosetSliceSnd i (𝟙 J.toOver)) T a b ↔
      ∃ d : T ⟶ C.toOver, b = (d ≫ i) * a := by
  rw [cosetSliceRelation_iff i (𝟙 J.toOver)]
  simp only [Category.comp_id]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, by simpa only [div_mul_cancel] using congrArg (· * a) hd⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, by rw [hd, mul_div_cancel_right]⟩

set_option backward.isDefEq.respectTransparency false in
private theorem range_comp_subset_iff_of_injective {S T U V : Scheme.{u}}
    (a : S ⟶ U) (b : T ⟶ U) (g : U ⟶ V) (h : Function.Injective g) :
    Set.range (a ≫ g) ⊆ Set.range (b ≫ g) ↔ Set.range a ⊆ Set.range b := by
  constructor
  · rintro hs _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hs ⟨x, rfl⟩
    exact ⟨y, h hy⟩
  · rintro hs _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hs ⟨x, rfl⟩
    exact ⟨y, congrArg g hy⟩

set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The big fppf quotient by a closed abelian subvariety is represented over
an algebraically closed field of characteristic zero. -/
theorem exists_fppf_abelianCosetQuotient_of_isAlgClosed [CharZero k] [IsAlgClosed k]
    {J C : AbelianVariety k} (i : C.toOver ⟶ J.toOver) [IsMonHom i] [IsClosedImmersion i.left] :
    let p₁ := cosetSliceFst i (𝟙 J.toOver)
    let p₂ := cosetSliceSnd i (𝟙 J.toOver)
    ∃ (P : Over B) (r : (relationQuotientPresheaf p₁ p₂).RepresentableBy P),
      let q := relationQuotientProjection p₁ p₂ r
      Flat q.left ∧ Surjective q.left ∧ LocallyOfFinitePresentation q.left := by
  obtain ⟨U, Q, q, hU, _, hFlat, hSurj, hLFP, hStable, hClassifier⟩ := exists_affine_open_cosetClassifier i
  let Y := Over.mk (U.ι ≫ J.toOver.hom)
  let j : Y ⟶ J.toOver := Over.homMk U.ι rfl
  have : Nonempty Y.left := hU
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  let p₁ := cosetSliceFst i (𝟙 J.toOver)
  let p₂ := cosetSliceSnd i (𝟙 J.toOver)
  have : Mono i := Over.mono_of_mono_left i
  have hR := isEquivalenceRelation_cosetSlice i (𝟙 J.toOver)
  let u (c : E ⟶ J.toOver) := j ≫ (leftTranslation c).hom
  have huOpen (c : E ⟶ J.toOver) : IsOpenImmersion (u c).left := by
    have : IsIso (leftTranslation c).hom.left := by
      change IsIso ((Over.forget B).map (leftTranslation c).hom)
      infer_instance
    change IsOpenImmersion (j.left ≫ (leftTranslation c).hom.left)
    infer_instance
  have hClass (c : E ⟶ J.toOver) {T : Over B} (a b : T ⟶ Y) :
      a ≫ q = b ≫ q ↔ Rel.ofPairHom p₁ p₂ T (a ≫ u c) (b ≫ u c) := by
    rw [abelianCosetRelation_iff i, eq_comm, hClassifier b a]
    exact exists_congr fun d ↦ (translate_coset_iff i c (a ≫ j) (b ≫ j) d).symm
  have hSat (c : E ⟶ J.toOver) {T : Over B} (a b : T ⟶ J.toOver)
      (hAB : Rel.ofPairHom p₁ p₂ T a b) (ha : Set.range a.left ⊆ Set.range (u c).left) :
      Set.range b.left ⊆ Set.range (u c).left := by
    let L := leftTranslation c
    have hIso : IsIso L.hom.left := by change IsIso ((Over.forget B).map L.hom); infer_instance
    have hInj : Function.Injective L.hom.left := L.hom.left.isOpenEmbedding.injective
    have ha' : Set.range (a ≫ L.inv).left ⊆ Set.range j.left := by
      apply (range_comp_subset_iff_of_injective (a ≫ L.inv).left j.left L.hom.left hInj).mp
      have hEq : (a ≫ L.inv).left ≫ L.hom.left = a.left := by
        exact congrArg Over.Hom.left (by simp : (a ≫ L.inv) ≫ L.hom = a)
      rw [hEq]
      exact ha
    obtain ⟨d, hd⟩ := (abelianCosetRelation_iff i a b).mp hAB
    have hMove : b ≫ L.inv = (d ≫ i) * (a ≫ L.inv) :=
      (translate_coset_iff i c⁻¹ a b d).mpr hd
    have hb' := hStable (b ≫ L.inv) (a ≫ L.inv) d hMove (by rw [← U.range_ι]; exact ha')
    have hb'' := (range_comp_subset_iff_of_injective (b ≫ L.inv).left j.left L.hom.left hInj).mpr
      (by change Set.range (b ≫ L.inv).left ⊆ Set.range U.ι; rw [U.range_ι]; exact hb')
    have hEq : (b ≫ L.inv).left ≫ L.hom.left = b.left := by
      exact congrArg Over.Hom.left (by simp : (b ≫ L.inv) ≫ L.hom = b)
    rw [hEq] at hb''
    exact hb''
  let chart := fun (c : E ⟶ J.toOver) ↦
    letI := huOpen c
    exists_quotient_openChart_of_fppf_classifier p₁ p₂ hR (u c) q (hClass c) (hSat c)
  choose e hComp hMono hActual hOpen using chart
  have hCover := exists_translate_open_range_cover j
  obtain ⟨P, ⟨r⟩⟩ := isRepresentable_relationQuotient_of_covering_charts p₁ p₂ u e hMono hActual hOpen huOpen hCover
  have hOpenE (c : E ⟶ J.toOver) : IsOpenImmersion (r.homEquiv.symm (e c)).left :=
    isOpenImmersion_relationQuotient_chart p₁ p₂ r (e c) (hMono c) (hOpen c P (r.homEquiv (𝟙 P)))
  have hPB (c : E ⟶ J.toOver) :
      IsPullback (u c) q (relationQuotientProjection p₁ p₂ r) (r.homEquiv.symm (e c)) := by
    have := huOpen c
    exact isPullback_relationQuotient_chart p₁ p₂ r (u c) q (e c) (hComp c) (hMono c) (hActual c)
  refine ⟨P, r, ?_, surjective_relationQuotientProjection p₁ p₂ r, ?_⟩
  · exact property_relationQuotientProjection_of_covering_charts p₁ p₂ r @Flat
      u (fun _ ↦ q) e hOpenE hPB (fun _ ↦ hFlat) hCover
  · exact property_relationQuotientProjection_of_covering_charts p₁ p₂ r @LocallyOfFinitePresentation
      u (fun _ ↦ q) e hOpenE hPB (fun _ ↦ hLFP) hCover

/-- Representability of the geometric fppf coset quotient. -/
theorem isRepresentable_abelianCosetQuotient_of_isAlgClosed [CharZero k] [IsAlgClosed k]
    {J C : AbelianVariety k} (i : C.toOver ⟶ J.toOver) [IsMonHom i] [IsClosedImmersion i.left] :
    (relationQuotientPresheaf (cosetSliceFst i (𝟙 J.toOver))
      (cosetSliceSnd i (𝟙 J.toOver))).IsRepresentable := by
  obtain ⟨P, r, _⟩ := exists_fppf_abelianCosetQuotient_of_isAlgClosed i
  exact r.isRepresentable

#print axioms abelianCosetRelation_iff
#print axioms exists_fppf_abelianCosetQuotient_of_isAlgClosed
#print axioms isRepresentable_abelianCosetQuotient_of_isAlgClosed

end
end GonalityDensity
